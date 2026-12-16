module

import Lean.Meta
import Lean.Elab.ConfigEval
public import Lean.Elab.Tactic.Basic
public import Canonical.Monomorphize.Config
open Lean Expr Std Meta

namespace Monomorphize

public section

/-- A temporary symbol and the term it stands for. -/
structure MetaAbstraction where
  id: MVarId
  assignment: Expr

structure MonoState where
  /-- Specializations indexed by the original head symbol. -/
  mono: HashMap Expr (List MetaAbstraction) := .emptyWithCapacity 8
  /-- Types of instances observed in the goal and hypotheses. -/
  candidateInsts: HashSet Expr := .emptyWithCapacity 8
  /-- Type argument patterns used to specialize premise type parameters. -/
  candidateTypes: HashSet Expr := .emptyWithCapacity 8
  affix: Affix := .insts
  /-- Only variables from the original context may occur free in a specialization. -/
  globalFVars: HashSet FVarId := .emptyWithCapacity 0
  /-- Constants used to select simp lemmas. -/
  constNames: NameSet := .empty
  hasNewConst: Bool := true

instance : ToString MonoState where
  toString s := s!"{s.mono.toList.map fun x => x.1}\n{s.candidateInsts.toList}"

abbrev MonoM := StateRefT MonoState MetaM

/-- Backtrack assignments and postponed universe constraints, keeping `MonoState` shared. -/
instance : MonadBacktrack Meta.SavedState MonoM := ⟨Meta.saveState, fun s => s.restore⟩

def addConstant (name : Name) : MonoM Unit := do
  modify fun s => { s with
    constNames := s.constNames.insert name,
    hasNewConst := s.hasNewConst || !s.constNames.contains name
  }

def addConstants (names : NameSet) : MonoM Unit := do
  modify fun s => { s with
    constNames := s.constNames.insertMany names,
    hasNewConst := s.hasNewConst || !names.all s.constNames.contains
  }

def getConstants : MonoM NameSet := do
  return (← get).constNames

/-- Set `hasNewConst` to `false` and return the previous value. -/
def consumeNewConstFlag : MonoM Bool := do
  let s ← get
  modify fun s => { s with hasNewConst := false }
  return s.hasNewConst

def getAllBinderInfos (e : Expr) : MetaM (List BinderInfo) := do
  match e with
  | forallE _ _ b i => return i :: (← getAllBinderInfos b)
  | mdata _ b | lam _ _ b _ | app _ b | letE _ _ _ b _ => getAllBinderInfos b
  | _ => return []

/-- `updateForallBinderInfos` for lambda expressions. -/
def updateLambdaBinderInfos (e : Expr) (binderInfos? : List (Option BinderInfo)) : Expr :=
  match e, binderInfos? with
  | Expr.lam binderName binderType body binderInfo, newBi? :: binderInfos? =>
    let body := updateLambdaBinderInfos body binderInfos?
    let binderInfo := newBi?.getD binderInfo
    Expr.lam binderName binderType body binderInfo
  | e, _ => e

/-- The cache key, type and universe parameters of a head symbol. -/
def getHeadInfo : Expr → MetaM (Option (Expr × Expr × List Name))
| e@(fvar id) | e@(mvar id) => return some (e, ← id.getType, [])
| const name us => do
  let info ← getConstInfo name
  -- The cache key ignores universes. The patterns in each entry keep their levels.
  return some (.const name (us.map fun _ => Level.zero), info.type, info.levelParams)
| _ => return none

def toName : Expr → MetaM Name
| .fvar id => return id.name.updatePrefix (← id.getUserName).getRoot
| .mvar id => return id.name.updatePrefix ((← getMCtx).getDecl id).userName
| .const name _ => return name
| e => panic! s!"toName applied to non-head symbol: {e}"

def mkMonoName (name : Name) (idx : Nat) : Name :=
  .mkSimple ((name.num idx).toStringWithSep "_" true)

def onlyHasGlobalFVars (e : Expr) : MonoM Bool := do
  let globalFVars := (← get).globalFVars
  return !e.hasAnyFVar (fun x => !globalFVars.contains x)

/-- Record a type argument `e` when `isType` is set. For an instance, record its type. -/
def addAsCandidate (e : Expr) (isType := false) : MonoM Unit := do
  unless ← onlyHasGlobalFVars e do return
  let type ← if isType then pure e else inferType e
  let candidate := (← abstractMVars type (levels := false)).expr
  if isType then
    modify fun s => { s with candidateTypes := s.candidateTypes.insert candidate }
  else
    modify fun s => { s with candidateInsts := s.candidateInsts.insert candidate }

/-- Register the type of an instance-implicit local variable as a candidate. -/
def addFVarAsCandidate (id : FVarId) : MonoM Unit := do
  assert! (← id.getBinderInfo).isInstImplicit
  addAsCandidate (.fvar id)

/-- Unfold instance aliases, stopping at registered instances and projections. -/
partial def unfoldInstDefn (e : Expr) : MetaM Expr := do
  let .const name us := e.getAppFn | return e
  let some info := (← getEnv).find? name | return e
  if (← isInstance name) || (← isProjectionFn name) then return e
  let some value := info.value? | return e
  let body := value.instantiateLevelParams info.levelParams us
  unfoldInstDefn (← whnfR (mkAppN body e.getAppArgs))

/-- Apply `transform` to the type and local context of `goal`. -/
def transformMVar [Monad n] [MonadLiftT MetaM n] [MonadMCtx n] (goal : MVarId)
    (transform : Expr → n Expr) : n (Expr × LocalContext) := do
  let decl ← goal.getDecl
  let type ← transform (← instantiateMVars decl.type)

  let mut lctx := decl.lctx
  for ldecl in decl.lctx do
    if ldecl.isImplementationDetail then continue
    let mut newDecl := ldecl.setType (← transform (← instantiateMVars ldecl.type))
    if let some value := ldecl.value? then
      newDecl := newDecl.setValue (← transform value)
    lctx := lctx.modifyLocalDecl ldecl.fvarId fun _ => newDecl

  return (type, lctx)

/-- How an argument contributes to an application pattern. -/
inductive ArgPattern where
  | hole
  | recurse (term : Expr)
  | fixed

def Affix.argPattern (affix : Affix) (binder : BinderInfo) (type arg : Expr) : MetaM ArgPattern := do
  if affix matches .typeParameters && type.isType then return .fixed
  if affix ≥ .types && type.isSort then return .recurse arg
  if binder.isInstImplicit && (← isClass? type).isSome then return .recurse (← unfoldInstDefn arg)
  return .hole

/-- Build a pattern for `e`, applying the same argument selection at every depth. -/
partial def monoPattern (e : Expr) (select : BinderInfo → Expr → Expr → MonoM ArgPattern :=
    fun binder type arg => do (← get).affix.argPattern binder type arg) : MonoM (Option Expr) :=
  withApp e fun fn args => do
    unless fn.isConst || fn.isFVar || fn.isMVar do return none
    let (metas, binders, _) ← forallMetaTelescopeReducing (← inferType fn) args.size
    if metas.size != args.size then return none
    for binder in binders, param in metas, arg in args do
      let type ← param.mvarId!.getType
      let fixed ← match ← select binder type arg, arg.hasExprMVar with
        | .hole, _ => continue
        | _, true => return none
        | .fixed, _ => pure arg
        | .recurse term, _ =>
          let some pattern ← monoPattern term select | return none
          pure pattern
      -- Save the general pattern before unification fills in its holes.
      if type.isSort || binder.isInstImplicit then addAsCandidate fixed (isType := type.isSort)
      unless ← isDefEqGuarded param fixed do
        logWarning m!"Failed to specialize argument {arg} to {fixed}"
        return none
    instantiateMVars (mkAppN fn metas)

/-- `isDefEq` that also assigns metavariables within proof arguments of `pattern`,
    which `isDefEq` skips by proof irrelevance. -/
partial def isDefEqProofRelevant (pattern e : Expr) : MetaM Bool := withoutProofIrrelevance do
  let fn := pattern.getAppFn
  if fn.isConst && fn.constName? == e.getAppFn.constName? && pattern.getAppNumArgs == e.getAppNumArgs then
    isDefEqGuarded fn e.getAppFn <&&> (pattern.getAppArgs.zip e.getAppArgs).allM fun (p, a) => isDefEqProofRelevant p a
  else isDefEqGuarded pattern e

def eligibleHead (e type : Expr) (affix : Affix) : MetaM Bool := do
  unless e.isApp do return false
  forallTelescopeReducing type fun xs body => do
    let considerTypes := affix ≥ .types && !body.isSort
    xs.anyM fun x => do
      let decl ← x.fvarId!.getDecl
      return decl.binderInfo.isInstImplicit || (considerTypes && decl.type.isSort)

private def monomorphizeHead? (e : Expr) : MonoM (Option Expr) :=
  withOptions (backward.isDefEq.respectTransparency.set · false) do
    let some (fn, type, _) ← getHeadInfo e.getAppFn | return none
    unless ← eligibleHead e type (← get).affix do return none
    let cached := (← get).mono.getD fn []
    for ⟨id, assignment⟩ in cached do
      let some args ← Meta.withNewMCtxDepth do
          let (metas, _, body) ← lambdaMetaTelescope assignment
          unless ← isDefEqProofRelevant body e do return none
          return some (← metas.mapM instantiateMVars)
        | continue
      return some (mkAppN (.mvar id) args)

    let some (abstracted, args) ← Meta.withNewMCtxDepth do
        let some pattern ← withConfig ({ · with univApprox := false }) (monoPattern e) | return none
        unless ← onlyHasGlobalFVars pattern do return none
        -- Matching supplies the arguments for this occurrence. Cache the pattern with holes.
        let ⟨_, mvars, abstracted⟩ ← abstractMVars pattern (levels := false)
        unless ← isDefEqProofRelevant pattern e do
          logWarning s!"Failed to monomorphize {fn}"
          return none
        addConstants pattern.getUsedConstantsAsSet
        return some (abstracted, ← mvars.mapM instantiateMVars)
      | return none
    let name := mkMonoName (← toName fn) cached.length
    let symbol ← mkFreshExprMVar (← inferType abstracted) .syntheticOpaque name
    modify fun s => { s with mono := s.mono.insert fn (⟨symbol.mvarId!, abstracted⟩ :: cached) }
    return some (mkAppN symbol args)

def monoTransformStep (e : Expr) : MonoM TransformStep := do
  return .continue (← monomorphizeHead? e)

def preprocessMono (e : Expr) : MonoM Expr := do
  if e.isAppOf ``dite then return e
  return (← monomorphizeHead? e).getD e

/-- Expand any temporary symbols that were not replaced by local hypotheses. -/
def finalizeMonos : MonoM Unit := do
  for monos in (← get).mono.values do
    for mono in monos do
      unless ← mono.id.isAssigned do mono.id.assign mono.assignment

/-- Collect the instance argument types occurring in a premise body. -/
partial def getInstanceTypes (e : Expr) (types : HashSet Expr := {}) : MetaM (HashSet Expr) := do
  match e with
  | app _ _ =>
    let (fn, args) := Expr.getAppFnArgs e
    let mut types := types
    if let some info := (← getEnv).find? fn then
      for binder in (← getAllBinderInfos info.type), arg in args do
        if binder.isInstImplicit && !arg.hasLooseBVars then
          types := types.insert (← inferType arg)
    args.foldlM (fun types arg => getInstanceTypes arg types) types
  | mdata _ b | lam _ _ b _ | letE _ _ _ b _ => getInstanceTypes b types
  | _ => return types

/-- List the premise's instance requirements, followed by their parents in breadth-first order. -/
private def premiseInstanceTypes (body : Expr) (instParams : Array Expr) : MetaM (List Expr) := do
  let mut seen ← getInstanceTypes body
  for inst in instParams do
    seen := seen.insert (← inst.mvarId!.getType)
  let mut todo := seen.toArray
  let mut i := 0
  let env ← getEnv
  while h : i < todo.size do
    let type ← whnfR todo[i]
    i := i + 1
    let .const c us := type.getAppFn | continue
    let some info := getStructureInfo? env c | continue
    for p in info.parentInfo do
      unless isClass env p.structName do continue
      let projType := (← getConstInfo p.projFn).instantiateTypeLevelParams us
      let .forallE _ _ parent _ ← instantiateForall projType type.getAppArgs | continue
      -- Skip parents that depend on the child instance itself.
      if parent.hasLooseBVars || seen.contains parent then continue
      seen := seen.insert parent
      todo := todo.push parent
  return todo.toList

/-- Match instance requirements before type parameters. Stop once `mkCopy` has produced
    `limit` distinct copies. -/
def unifyWithCand (instances : List Expr) (params : Array Expr) (limit : Nat)
    (mkCopy : MonoM (Option Expr)) : MonoM (List Expr) := do
  if limit == 0 then return []
  let s ← get
  let candidates := s.candidateInsts.toList
  let mut targets := instances.map (·, candidates)
  if s.affix ≥ .types && !s.candidateTypes.isEmpty then
    let types := s.candidateTypes.toList
    let typeParams ← params.toList.filterM fun param => return (← param.mvarId!.getType).isSort
    targets := targets ++ typeParams.map (·, types)
  return (← search targets #[]).toList
where
  search (targets : List (Expr × List Expr)) (copies : Array Expr) : MonoM (Array Expr) := do
    let (target, candidates) :: rest := targets |
      let some copy ← mkCopy | return copies
      return if copies.contains copy then copies else copies.push copy
    let target ← instantiateMVars target
    unless target.hasMVar do return ← search rest copies
    let mut matched := false
    let mut copies := copies
    for candidate in candidates do
      let some next ← withoutModifyingState do
          let (_, _, candidate) ← lambdaMetaTelescope candidate
          unless ← isDefEqGuarded target candidate do return none
          return some (← search rest copies)
        | continue
      matched := true
      copies := next
      if copies.size ≥ limit then return copies
    -- A candidate can match even if instance synthesis later fails.
    if matched then return copies
    search rest copies

/-- Generate up to `maxMonomorphizations` distinct copies accepted by the caller. -/
def monomorphizeConst (name : Name)
    (maxMonomorphizations := defaultMaxMonomorphizations)
    (accept : Expr → MetaM Bool := fun _ => pure true) : MonoM (List Expr) := Meta.withNewMCtxDepth do
  if maxMonomorphizations == 0 then return []
  let info ← getConstInfo name
  let levels ← mkFreshLevelMVarsFor info
  let (mvars, binders, body) ← forallMetaTelescopeReducing (info.instantiateTypeLevelParams levels)
  let mut instParams := #[]
  for mvar in mvars, binder in binders do
    if binder.isInstImplicit then
      instParams := instParams.push mvar
  let s ← get
  let instances ← if s.candidateInsts.isEmpty then pure [] else premiseInstanceTypes body instParams
  let cached := s.mono.getD (.const name (levels.map fun _ => .zero)) []
  withOptions (backward.isDefEq.respectTransparency.set · false) <|
    unifyWithCand instances mvars maxMonomorphizations do
      for param in instParams do
        let type ← instantiateMVars (← param.mvarId!.getType)
        match ← trySynthInstance type with
        | .some inst => unless ← isDefEqGuarded param inst do return none
        | .none => return none
        | .undef => pure ()

      -- A local hypothesis cannot introduce fresh universe parameters.
      unless ← processPostponed (mayPostpone := false) do return none
      for level in levels do
        if let .mvar id := level then
          unless ← isLevelMVarAssigned id do assignLevelMVar id .zero

      -- Restore the original binder annotations on parameters left open by the search.
      let copy ← abstractMVars (mkAppN (.const name levels) mvars) (levels := false)
      let binderInfos := copy.mvars.map fun mvar =>
        (mvars.idxOf? mvar).map fun idx => binders[idx]!
      let result := updateLambdaBinderInfos copy.expr binderInfos.toList
      if cached.any (·.assignment == result) then return none
      unless ← accept result do return none
      addConstants result.getUsedConstantsAsSet
      return result

declare_config_elab monoConfig MonoConfig

def monomorphizeTactic (goal : MVarId) (ids : Array Syntax) (config : MonoConfig) : MonoM MVarId := do
  modify fun s => { s with affix := config.affix }
  for decl in (← goal.getDecl).lctx do
    if decl.binderInfo.isInstImplicit then addFVarAsCandidate decl.fvarId
  -- Collect candidates and symbols from the original goal before adding any premise copies.
  let _ ← transformMVar goal fun e => Meta.transform e (pre := monoTransformStep)

  let consts ← ids.mapM resolveGlobalConstNoOverload
  let copies ← consts.mapM fun name => monomorphizeConst name config.maxMonomorphizations
  let mut goal := goal
  for name in consts, results in copies do
    for (result, idx) in results.zipIdx do
      goal := (← goal.note (mkMonoName name idx) result).2
  unless config.canonicalize do return goal

  for monos in (← get).mono.values do
    for mono in monos do
      let name := (← mono.id.getDecl).userName
      let (fvarId, nextGoal) ← goal.note name mono.assignment
      mono.id.assign (.fvar fvarId)
      goal := nextGoal
  -- Rewrite in the extended context so the new symbols are in scope.
  let (type, lctx) ← goal.withContext do
    transformMVar goal fun e => Meta.transform e (pre := monoTransformStep)
  finalizeMonos
  goal.modifyLCtx fun _ => lctx
  goal.replaceTargetDefEq type

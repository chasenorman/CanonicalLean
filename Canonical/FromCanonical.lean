module

public import Lean.Meta.Basic
public import Canonical.Basic
import Canonical.Util
import Canonical.Symbols
import Lean.Meta

namespace Canonical

public section

open Lean Std Meta Syntax

/-- When translating from Canonical, we associate names in the `Expr` with corresponding Lean `FVarId`s -/
abbrev FromCanonicalM := StateT (HashMap String FVarId) MetaM

/-- Converts `Pi.f` at the head into an application. -/
partial def removePi (t : Canonical.Expr) : Canonical.Expr :=
  if t.spine.head == (``Pi.f).toString then
    let fn := t.spine.args[2]!
    removePi { t with
      params := t.params ++ fn.params, lets := t.lets ++ fn.lets
      spine := { fn.spine with
        args := fn.spine.args ++ t.spine.args[3:]
        premiseRules := fn.spine.premiseRules ++ t.spine.premiseRules } }
  else t

/-- Syntax for `simp` and `simpa` calls generated given the `premiseRules` and `goalRules` attribution. -/
def toSyntax (premiseRules: Array String) (goalRules: Array String) : Syntax := Unhygienic.run do
  let premiseRules := premiseRules.toList.toSSet.toList.toArray
  let goalRules := goalRules.toList.toSSet.toList.toArray
  let result ← if premiseRules.isEmpty then `(tacticSeq| exact $(TSyntax.mk .missing)) else
    let cc : Array (TSyntax `ident) := premiseRules.map (fun s => mkIdent s.toName)
    `(tacticSeq| simpa only [$[$cc:ident],*] using $(TSyntax.mk .missing))
  let result ← if goalRules.isEmpty then
    `(term| by $result)
  else do
    let cc : Array (TSyntax `ident) := goalRules.map (fun s => mkIdent s.toName)
    `(term| by simp only [$[$cc:ident],*] <;> $(TSyntax.mk result))
  pure result

/- Inverse of `toHead` in `Util.lean`. -/
def fromHead (s : String) : FromCanonicalM (Lean.Expr × Lean.Expr) := do
  if s == (`Sort).toString then
    let l ← mkFreshLevelMVar
    return (.sort l, .sort l.succ)
  else if let some n := s.toNat? then
    return (mkNatLit n, .const ``Nat [])
  else if s.startsWith "\"" && s.endsWith "\"" then
    return (mkStrLit ((s.drop 1).dropEnd 1).toString, .const ``String [])
  else if let some id := (← getMCtx).findUserName? s.toName then
    return (← instantiateMVars (.mvar id), ← id.getType)
  else if let some info := (← getEnv).find? s.toName then
    let const ← mkConstWithFreshMVarLevels info.name
    return (const, info.instantiateTypeLevelParams const.constLevels!)
  else if let some id := (← get).get? s then
    return (.fvar id, ← id.getType)
  else
    let name := (s.dropWhile (!·.isAlphanum)).takeWhile (·.isAlphanum)
    return (← mkFreshExprMVar none (userName := name.toName), .sort .zero)

mutual
  /-- Builds a λ-expression of type `type` following the parameters of `t`. -/
  partial def fromTerm (t : Canonical.Expr) (type : Lean.Expr) : FromCanonicalM Lean.Expr := do
    let t := removePi t
    forallBoundedTelescope type t.params.size fun xs body => do
      assert! xs.size == t.params.size
      let ids := xs.map (fun x => x.fvarId!)
      let names := t.params.map (fun v => v.name)
      modify (·.insertMany (names.zip ids))

      let spine ← if t.spine.head == "<synthInstance>" then do
        if let .some result ← withoutArityUnfold do trySynthInstance body then pure result
          else pure (← mkFreshExprMVar none)
      else if t.spine.head == (``Pi.mk).toString then
        fromTerm t.spine.args[2]! body
      else fromSpine t.spine

      let premiseRules := if ← t.spine.premiseRules.allM (fun s => do isRflTheorem s.toName) then #[] else t.spine.premiseRules
      let goalRules := if ← t.goalRules.allM (fun s => do isRflTheorem s.toName) then #[] else t.goalRules

      if (!premiseRules.isEmpty || !goalRules.isEmpty) then
        return ← mkLambdaFVars xs (.mdata (KVMap.empty.insert `canonical (.ofSyntax (toSyntax premiseRules goalRules))) spine)
      else return ← mkLambdaFVars xs spine

  /-- Builds an application expression from `s`. -/
  partial def fromSpine (s : Spine) : FromCanonicalM Lean.Expr := do
    if s.head == (``Pi).toString then
      let binderType ← fromTerm s.args[0]! (.sort (← mkFreshLevelMVar))
      let lam ← fromTerm s.args[1]! (.forallE `a binderType (.sort (← mkFreshLevelMVar)) .default)
      if let .lam a b c d := lam then
        return (.forallE a b c d)
      else throwError "Failure to convert Pi to forallE."
    let (fn, fnType) ← fromHead s.head
    let e ← whnf (mkAppN fn (← fromApp s.args.toList fnType).toArray)
    let env ← getEnv
    deltaExpand e fun n => RULE_HARD_CODE.contains n &&
      getReducibilityStatusCore env n matches .reducible

  /-- Recursively translates the arguments of a head symbol with type `type`.  -/
  partial def fromApp (args : List Canonical.Expr) (type : Lean.Expr) : FromCanonicalM (List Lean.Expr) := do
    match args with
    | [] => return []
    | head :: tail =>
      let .forallE _ binderType body _ ← withTransparency .all do whnf type
        | throwError "cannot expose forall in type of applied symbol"
      let arg ← fromTerm (head) binderType
      return arg :: (← fromApp tail (body.instantiate1 arg))
end

/-- Converts a term `t` of type `type` to a Lean expression. -/
def fromCanonical (t : Canonical.Expr) (type : Lean.Expr) : MetaM Lean.Expr := do
  return ← (fromTerm t type).run' (← (← getLCtx).foldlM (fun acc decl =>
    do pure (acc.insert (← toHead decl.toExpr).1.toString decl.fvarId)) {})

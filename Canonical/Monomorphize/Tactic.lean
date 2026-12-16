module

public meta import Canonical.Monomorphize.Basic
open Lean Elab Tactic

namespace Monomorphize

syntax (name := monomorphize) "monomorphize " Parser.Tactic.optConfig ("[" ident,* "]")? : tactic

@[tactic monomorphize] public meta def evalMonomorphize : Tactic
| `(tactic| monomorphize $config $[[$ids?:ident,*]]?) => do
  let config ← monoConfig config
  let ids := (ids?.map (·.getElems)).getD #[]
  liftMetaTactic1 fun goal => do
    (monomorphizeTactic goal ids config).run' { globalFVars := .ofArray (← getLCtx).getFVarIds }
| _ => throwUnsupportedSyntax

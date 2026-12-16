module

namespace Monomorphize

public section

inductive Affix where
  /-- Fix instances and the arguments they determine. -/
  | insts
  /-- Also specialize type arguments recursively, so `Fin n` gives the pattern `Fin ?n`. -/
  | types
  /-- Fix arguments of type `Type u` in full, including the index in `Fin n`. -/
  | typeParameters
  deriving Ord

instance : LE Affix := leOfOrd

def defaultMaxMonomorphizations : Nat := 3

structure MonoConfig where
  /-- Replace specialized applications in the goal and hypotheses with local symbols. -/
  canonicalize : Bool := true
  /-- With `.types` and `.typeParameters`, also match premise parameters against observed types. -/
  affix : Affix := .insts
  /-- Maximum number of distinct copies to generate per premise. -/
  maxMonomorphizations : Nat := defaultMaxMonomorphizations

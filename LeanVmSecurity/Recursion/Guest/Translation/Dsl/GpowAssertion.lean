/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Expressions
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Validator

/-! Generator-power assertions retain the exact actual indirect read required by the guest. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.GpowAssertion
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The source scalar must have an independently proved defined indirect read. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (stmt : Stmt)
    (proof : EqualityProof) : Option Term := do
  let .call _ "assert_gpow" [expression] := stmt | none
  let .scalar value ← map.encode ast expression | none
  guard (definedBy premises (.load value 1) proof)
  pure value

/-- Accepted actual indirect reads supply both source base membership and its exact addressed memory cell. -/
theorem sound (ast : Ast) (map : FrameMap) (premises : List Equation) (stmt : Stmt)
    (proof : EqualityProof) (term : Term) (checked : check ast map premises stmt proof = some term)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) : Statement ast read env stmt (.next env) := by
  unfold check at checked
  split at checked <;> try contradiction
  rename_i original line expression
  obtain ⟨value, encoded, tail⟩ := Option.bind_eq_some_iff.mp checked
  cases value <;> try cases tail
  rename_i value
  obtain ⟨accepted, same⟩ := guard_some tail
  cases same
  obtain ⟨word, accessed⟩ := definedBy_sound premises (.load term 1) proof read fp valid accepted
  obtain ⟨x, sourceRead, remaining⟩ := Option.bind_eq_some_iff.mp accessed
  have base : IsInK x := by
    by_contra outside
    simp only [guard, outside, ↓reduceIte] at remaining
    contradiction
  have cell : read (x.limb 0) = some word := by
    have allowed : (guard (IsInK x) : Option Unit) = some () := by simp only [guard, base, ↓reduceIte, pure]
    rw [allowed] at remaining
    change read (x.limb 0 * 1) = some word at remaining
    simpa only [mul_one] using remaining
  have source := map.encode_sound ast env read fp represented expression (.scalar term) (.scalar x)
    encoded (congrArg (Option.map Value.scalar) sourceRead)
  exact .intrinsic (.cons source .nil) ⟨base, word, cell⟩

end LeanVmSecurity.Recursion.Translation.Dsl.GpowAssertion

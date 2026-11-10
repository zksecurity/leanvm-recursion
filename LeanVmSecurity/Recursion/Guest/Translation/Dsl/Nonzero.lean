/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Expressions

/-! Nonzero certificates use actual defined instruction equalities rather than witness-generator inversion. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A nonzero derivation contains only literal checks, checked equalities and nonzero product factors. -/
inductive NonzeroProof where
  /-- A nonzero literal is a defined value. -/
  | constant (value : E)
  /-- Transport nonzeroness through a defined checked equality. -/
  | equal (equality : EqualityProof) (proof : NonzeroProof)
  /-- A nonzero product has a nonzero left factor. -/
  | left (proof : NonzeroProof)
  /-- A nonzero product has a nonzero right factor. -/
  | right (proof : NonzeroProof)

/-- Check the exact term established nonzero by a finite derivation. -/
def NonzeroProof.check (premises : List Equation) : NonzeroProof → Option Term
  | .constant value => do
    guard (value ≠ 0)
    pure (.constant value)
  | .equal equality proof => do
    let eq ← equality.check premises
    let term ← proof.check premises
    guard (eq.right = term)
    pure eq.left
  | .left proof => do
    let .mul lhs _ ← proof.check premises | none
    pure lhs
  | .right proof => do
    let .mul _ rhs ← proof.check premises | none
    pure rhs

/-- Successful nonzero checking certifies both actual definedness and inequality to zero. -/
theorem NonzeroProof.check_sound (premises : List Equation) (proof : NonzeroProof)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp) (term : Term)
    (checked : proof.check premises = some term) : ∃ value, term.eval read fp = some value ∧ value ≠ 0 := by
  induction proof generalizing term with
  | constant value =>
    obtain ⟨nonzero, same⟩ := guard_some checked
    cases same
    exact ⟨value, rfl, nonzero⟩
  | equal equality proof ih =>
    obtain ⟨eq, equation, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨other, established, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨same, result⟩ := guard_some tail
    cases result
    obtain ⟨x, left, right⟩ := equality.check_sound premises read fp valid eq equation
    obtain ⟨y, evaluated, nonzero⟩ := ih other established
    have identical : x = y := Option.some.inj (right.symm.trans (same ▸ evaluated))
    exact ⟨x, left, identical ▸ nonzero⟩
  | left proof ih =>
    obtain ⟨product, established, tail⟩ := Option.bind_eq_some_iff.mp checked
    cases product with
    | constant | «local» | frame | pow | load | add => cases tail
    | mul a b =>
      cases tail
      obtain ⟨x, evaluated, nonzero⟩ := ih (.mul term b) established
      obtain ⟨left, leftRead, rest⟩ := Option.bind_eq_some_iff.mp evaluated
      obtain ⟨right, _, product⟩ := Option.bind_eq_some_iff.mp rest
      have same : left * right = x := Option.some.inj product
      exact ⟨left, leftRead, fun zero => nonzero (by rw [← same, zero, zero_mul])⟩
  | right proof ih =>
    obtain ⟨product, established, tail⟩ := Option.bind_eq_some_iff.mp checked
    cases product with
    | constant | «local» | frame | pow | load | add => cases tail
    | mul a b =>
      cases tail
      obtain ⟨x, evaluated, nonzero⟩ := ih (.mul a term) established
      obtain ⟨left, _, rest⟩ := Option.bind_eq_some_iff.mp evaluated
      obtain ⟨right, rightRead, product⟩ := Option.bind_eq_some_iff.mp rest
      have same : left * right = x := Option.some.inj product
      exact ⟨right, rightRead, fun zero => nonzero (by rw [← same, zero, mul_zero])⟩

end LeanVmSecurity.Recursion.Translation.Dsl

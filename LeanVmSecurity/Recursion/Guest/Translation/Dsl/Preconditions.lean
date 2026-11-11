/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ExponentBound
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CoefficientFacts

/-! Callee assumptions are derived from exact caller equalities or independently checked finite exponent facts. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Preconditions
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A contract assumption retains its complete derivation at the actual caller. -/
inductive Evidence where
  /-- An existing defined equality supplies the exact required equation. -/
  | equality (proof : EqualityProof)
  /-- Coefficient consequences preserve the exact original field operations and modulus. -/
  | coefficients (proof : Evidence)
  /-- An impossible branch derives an equation only from a checked equality of distinct field literals. -/
  | absurd (equation : Equation) (left right : E) (proof : EqualityProof)
  /-- A finite exponent certificate supplies the corresponding exact root equation. -/
  | range (value : Term) (bound : Nat) (proof : ExponentBound.Evidence)

/-- Check one actual caller derivation and return only the equation it establishes. -/
def Evidence.check (premises : List Equation) : Evidence → Option Equation
  | .equality proof => proof.check premises
  | .coefficients proof => proof.check (CoefficientFacts.facts premises)
  | .absurd equation left right proof => do
    guard (left ≠ right)
    guard (checkTermEq premises (.constant left) (.constant right) proof)
    pure equation
  | .range value bound proof => do
    guard (ExponentBound.check premises value bound proof)
    pure ⟨FiniteRoots.term value 0 bound, .constant 0⟩

/-- Checked precondition evidence establishes a defined equation over the actual bounded caller image. -/
theorem Evidence.check_sound (premises : List Equation) (proof : Evidence) (equation : Equation)
    (checked : proof.check premises = some equation) {κ : Nat} (image : MemImage κ)
    (memoryBound : κ ≤ maxLogMem) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds image.read fp) :
    equation.Holds image.read fp := by
  induction proof generalizing premises equation with
  | absurd selected left right proof =>
    obtain ⟨different, tail⟩ := guard_some checked
    obtain ⟨accepted, _⟩ := guard_some tail
    obtain ⟨value, first, second⟩ := checkTermEq_sound premises _ _ proof image.read fp valid accepted
    cases first
    exact False.elim (different (Option.some.inj second.symm))
  | coefficients proof ih =>
    exact ih (CoefficientFacts.facts premises) equation checked (CoefficientFacts.sound premises image.read fp valid)
  | equality proof => exact proof.check_sound premises image.read fp valid equation checked
  | range value bound proof =>
    obtain ⟨accepted, same⟩ := guard_some checked
    cases same
    obtain ⟨exponent, less, accessed⟩ := ExponentBound.check_sound premises value bound proof accepted image memoryBound fp valid
    refine ⟨0, ?_, rfl⟩
    rw [FiniteRoots.eval value image.read fp _ accessed]
    exact congrArg some (FiniteRoots.zero _ 0 bound exponent (Nat.zero_le _) (by omega) rfl)

/-- Every required equation must match the complete exact endpoints of its caller derivation. -/
def check (premises : List Equation) (frame : Term) : List Equation → List Evidence → Bool
  | [], [] => true
  | eq :: rest, proof :: proofs => match proof.check premises with
    | none => false
    | some actual => decide (actual.left = eq.left.inFrame frame ∧ actual.right = eq.right.inFrame frame) &&
        check premises frame rest proofs
  | _, _ => false

/-- The complete checked caller list proves every required equation at the exact advised callee frame. -/
theorem sound (premises : List Equation) (frame : Term) (equations : List Equation)
    (proofs : List Evidence) (checked : check premises frame equations proofs = true)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (fp callee : K)
    (pointer : frame.eval image.read fp = some (ofK callee))
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) : ∀ eq ∈ equations, eq.Holds image.read callee := by
  induction equations generalizing proofs with
  | nil => intro eq member; cases member
  | cons eq rest ih =>
    cases proofs with
    | nil => cases checked
    | cons proof proofs =>
      cases found : proof.check premises with
      | none => simp only [check, found] at checked; contradiction
      | some actual =>
        simp only [check, found, Bool.and_eq_true, decide_eq_true_eq] at checked
        intro selected member
        rcases List.mem_cons.mp member with equal | later
        · subst selected
          obtain ⟨value, left, right⟩ := proof.check_sound premises actual found image memoryBound fp valid
          rw [checked.1.1, Term.inFrame_sound frame eq.left image.read fp callee pointer] at left
          rw [checked.1.2, Term.inFrame_sound frame eq.right image.read fp callee pointer] at right
          exact ⟨value, left, right⟩
        · exact ih proofs checked.2 selected later

end LeanVmSecurity.Recursion.Translation.Dsl.Preconditions

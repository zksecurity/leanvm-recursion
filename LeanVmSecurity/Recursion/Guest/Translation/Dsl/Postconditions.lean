/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Preconditions

/-! Exported equations retain their exact endpoints and actual frame pointer. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Postconditions
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Rebase an exported equation through the actual source frame pointer. -/
def inFrame (frame : Term) (equation : Equation) : Equation :=
  ⟨equation.left.inFrame frame, equation.right.inFrame frame⟩

/-- Rebased equations describe the same defined values at the exact target frame. -/
theorem inFrame_iff (frame : Term) (equation : Equation) (read : K → Option E) (fp target : K)
    (pointer : frame.eval read fp = some (ofK target)) :
    (inFrame frame equation).Holds read fp ↔ equation.Holds read target := by
  simp only [inFrame, Equation.Holds, Term.inFrame_sound frame _ read fp target pointer]

/-- Every exported equation has an independent derivation with its complete exact endpoints. -/
def check (premises : List Equation) : List Equation → List Preconditions.Evidence → Bool
  | [], [] => true
  | equation :: equations, proof :: proofs =>
    match proof.check premises with
    | none => false
    | some actual => decide (actual.left = equation.left ∧ actual.right = equation.right) &&
        check premises equations proofs
  | _, _ => false

/-- Accepted postcondition lists contain only consequences of established execution facts. -/
theorem sound (premises equations : List Equation) (proofs : List Preconditions.Evidence)
    (checked : check premises equations proofs = true) {κ : Nat} (image : MemImage κ)
    (memoryBound : κ ≤ maxLogMem) (fp : K)
    (valid : ∀ equation ∈ premises, equation.Holds image.read fp) :
    ∀ equation ∈ equations, equation.Holds image.read fp := by
  induction equations generalizing proofs with
  | nil => intro equation member; cases member
  | cons equation equations ih =>
    cases proofs with
    | nil => cases checked
    | cons proof proofs =>
      cases found : proof.check premises with
      | none => simp only [check, found] at checked; contradiction
      | some actual =>
        simp only [check, found, Bool.and_eq_true, decide_eq_true_eq] at checked
        intro selected member
        rcases List.mem_cons.mp member with rfl | later
        · obtain ⟨value, left, right⟩ := proof.check_sound premises actual found image memoryBound fp valid
          rw [checked.1.1] at left
          rw [checked.1.2] at right
          exact ⟨value, left, right⟩
        · exact ih proofs checked.2 selected later

/-- All exported callee facts become caller facts at the independently checked advised frame. -/
theorem rebase_sound (equations : List Equation) (frame : Term) (read : K → Option E) (fp target : K)
    (pointer : frame.eval read fp = some (ofK target))
    (valid : ∀ equation ∈ equations, equation.Holds read target) :
    ∀ equation ∈ equations.map (inFrame frame), equation.Holds read fp := by
  intro equation member
  obtain ⟨source, sourceMember, same⟩ := List.mem_map.mp member
  rw [← same]
  exact (inFrame_iff frame source read fp target pointer).mpr (valid source sourceMember)

end LeanVmSecurity.Recursion.Translation.Dsl.Postconditions

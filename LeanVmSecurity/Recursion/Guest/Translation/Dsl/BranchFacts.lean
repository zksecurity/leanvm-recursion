/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Branches
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EquationCases

/-! Actual branch outcomes establish exact zero or nonzero equations without constraining untaken paths. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.BranchFacts
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A nonzero extension-field value satisfies its exact multiplicative-group equation. -/
def nonzeroEquation (value : Term) : Equation := ⟨.pow value (2 ^ 192 - 1), .constant 1⟩

/-- A branch refinement describes only the actually selected outcome of its condition read. -/
def equation (condition : Nat) (zero : Bool) : Equation :=
  if zero then ⟨.local (gpow condition), .constant 0⟩ else nonzeroEquation (.local (gpow condition))

/-- The selected source equality determines the actual VM condition's exact refinement. -/
theorem sound (condition : Nat) (read : K → Option E) (fp : K) (x y : E)
    (accessed : (Term.local (gpow condition)).eval read fp = some (x + y)) (zero : Bool)
    (selected : zero = decide (x = y)) : (equation condition zero).Holds read fp := by
  subst zero
  by_cases same : x = y
  · simp only [same, decide_true, equation, ↓reduceIte]
    exact ⟨0, by simpa only [same, CharTwo.add_self_eq_zero] using accessed, rfl⟩
  · have nonzero : x + y ≠ 0 := fun zero => same ((Dsl.xor_zero_iff x y).mp zero)
    let : Fintype E := Fintype.ofFinite E
    have power := FiniteField.pow_card_sub_one_eq_one (x + y) nonzero
    rw [BF64.card_ext3] at power
    simp only [same, decide_false, equation, Bool.false_eq_true, ↓reduceIte, nonzeroEquation]
    refine ⟨1, ?_, rfl⟩
    change ((Term.local (gpow condition)).eval read fp).map (· ^ (2 ^ 192 - 1)) = some 1
    rw [accessed, Option.map_some, power]

/-- Every exported branch fact retains separate complete evidence from both possible paths. -/
structure Exports where
  /-- Exact common equations available after either checked path. -/
  equations : List Equation
  /-- Each equation is independently proved at the zero-arm join. -/
  zero : List EquationCases.Evidence
  /-- Each equation is independently proved at the nonzero-arm join. -/
  nonzero : List EquationCases.Evidence

/-- A complete export list checks exact endpoints and rejects omitted or surplus proofs. -/
def check (premises : List Equation) : List Equation → List EquationCases.Evidence → Bool
  | [], [] => true
  | equation :: equations, proof :: proofs =>
    (match proof.check premises with
    | some actual => actual.left == equation.left && actual.right == equation.right
    | none => false) && check premises equations proofs
  | _, _ => false

/-- Every common exported equation follows from the actually executed arm's original facts. -/
theorem check_sound (premises equations : List Equation) (proofs : List EquationCases.Evidence)
    (accepted : check premises equations proofs = true) (read : K → Option E) (fp : K)
    (valid : ∀ original ∈ premises, original.Holds read fp) : ∀ equation ∈ equations, equation.Holds read fp := by
  induction equations generalizing proofs with
  | nil => intro equation member; cases member
  | cons equation equations ih =>
    cases proofs with
    | nil => cases accepted
    | cons proof proofs =>
      simp only [check, Bool.and_eq_true] at accepted
      cases found : proof.check premises with
      | none => simp only [found, Bool.false_eq_true] at accepted; exact False.elim accepted.1
      | some actual =>
        have endpoints : actual.left = equation.left ∧ actual.right = equation.right := by
          simpa only [found, Bool.and_eq_true, beq_iff_eq] using accepted.1
        have same : actual = equation := by cases actual; cases equation; simp_all
        intro original member
        rcases List.mem_cons.mp member with rfl | tail
        · exact same ▸ proof.sound premises actual found read fp valid
        · exact ih proofs accepted.2 original tail

end LeanVmSecurity.Recursion.Translation.Dsl.BranchFacts

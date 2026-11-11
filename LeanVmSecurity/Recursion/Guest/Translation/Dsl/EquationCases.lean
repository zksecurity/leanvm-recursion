/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FrameCheck
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FiniteRoots
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CoefficientFacts

/-! Finite invariant cases retain every original selector equation and exact refined branch. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.EquationCases
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- An invariant equation follows from exact equalities, coefficient consequences or exhaustive finite roots. -/
inductive Evidence where
  /-- A complete defined equality proves the original invariant. -/
  | equality (proof : EqualityProof)
  /-- Exact coefficient consequences remain scoped to their original premises. -/
  | coefficients (proof : EqualityProof)
  /-- A checked equality between distinct literals excludes an impossible refinement. -/
  | absurd (equation : Equation) (left right : E) (proof : EqualityProof)
  /-- Every possible original root has its own checked refined invariant equation. -/
  | cases (selector : Term) (count : Nat) (roots : EqualityProof) (equation : Equation)
      (branches : Fin count → Evidence)

/-- Every finite branch must prove exactly the same invariant under its own selector refinement. -/
def Evidence.check (premises : List Equation) : Evidence → Option Equation
  | .equality proof => proof.check premises
  | .coefficients proof => proof.check (CoefficientFacts.facts premises)
  | .absurd equation left right proof => do
    guard (left ≠ right)
    guard (checkTermEq premises (.constant left) (.constant right) proof)
    pure equation
  | .cases selector count roots equation branches => do
    guard (checkTermEq premises (FiniteRoots.term selector 0 count) (.constant 0) roots)
    guard ((List.finRange count).all fun i =>
      match (branches i).check (premises ++ [⟨selector, .constant (ofK (gpow i.val))⟩]) with
      | some actual => actual.left == equation.left && actual.right == equation.right
      | none => false)
    pure equation

/-- Exhaustive finite equations are valid for arbitrary reads without an added memory-width assumption. -/
theorem Evidence.sound (premises : List Equation) (proof : Evidence) (equation : Equation)
    (checked : proof.check premises = some equation) (read : K → Option E) (fp : K)
    (valid : ∀ original ∈ premises, original.Holds read fp) : equation.Holds read fp := by
  induction proof generalizing premises equation with
  | equality proof => exact proof.check_sound premises read fp valid equation checked
  | coefficients proof => exact proof.check_sound _ read fp (CoefficientFacts.sound premises read fp valid) equation checked
  | absurd selected left right proof =>
    obtain ⟨different, tail⟩ := guard_some checked
    obtain ⟨accepted, _⟩ := guard_some tail
    obtain ⟨value, first, second⟩ := checkTermEq_sound premises _ _ proof read fp valid accepted
    cases first
    exact False.elim (different (Option.some.inj second.symm))
  | cases selector count roots selected branches ih =>
    obtain ⟨rootChecked, tail⟩ := guard_some checked
    obtain ⟨branchesChecked, same⟩ := guard_some tail
    cases same
    have rootEquation := checkTermEq_sound premises _ _ roots read fp valid rootChecked
    have rootHolds : (⟨FiniteRoots.term selector 0 count, .constant 0⟩ : Equation).Holds read fp := rootEquation
    obtain ⟨index, less, accessed⟩ := FiniteRoots.sound selector count read fp rootHolds
    let chosen : Fin count := ⟨index, less⟩
    have branchChecked := List.all_eq_true.mp branchesChecked chosen (List.mem_finRange chosen)
    cases result : (branches chosen).check (premises ++ [⟨selector, .constant (ofK (gpow index))⟩]) with
    | none => simp only [chosen, result, Bool.false_eq_true] at branchChecked
    | some actual =>
      have endpoints : actual.left = selected.left ∧ actual.right = selected.right := by
        simpa only [chosen, result, Bool.and_eq_true, beq_iff_eq] using branchChecked
      have sameEquation : actual = selected := by cases actual; cases selected; simp_all
      subst actual
      apply ih chosen _ selected result
      intro original member
      rcases List.mem_append.mp member with old | extra
      · exact valid original old
      · cases List.mem_singleton.mp extra
        exact ⟨ofK (gpow index), accessed, rfl⟩

end LeanVmSecurity.Recursion.Translation.Dsl.EquationCases

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FrameCheck

/-! Impossible paths require an independently checked equality between distinct field literals. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Inconsistent
open LeanVmSecurity.Field

/-- Contradiction evidence retains both distinct field values and their exact equality derivation. -/
structure Evidence where
  /-- The first literal in the checked equality. -/
  left : E
  /-- The distinct second literal in the checked equality. -/
  right : E
  /-- Every equality premise belongs to the actual path's established facts. -/
  equality : EqualityProof

/-- An impossible path is rejected unless its actual premises prove a distinct-literal equality. -/
def check (premises : List Equation) (evidence : Evidence) : Bool :=
  decide (evidence.left ≠ evidence.right) &&
    checkTermEq premises (.constant evidence.left) (.constant evidence.right) evidence.equality

/-- Accepted contradiction evidence excludes the identical source environment and execution image. -/
theorem check_sound (premises : List Equation) (evidence : Evidence)
    (accepted : check premises evidence = true) (read : K → Option E) (fp : K)
    (valid : ∀ equation ∈ premises, equation.Holds read fp) : False := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨value, first, second⟩ := checkTermEq_sound premises _ _ evidence.equality read fp valid accepted.2
  exact accepted.1 ((Option.some.inj first).trans (Option.some.inj second).symm)

end LeanVmSecurity.Recursion.Translation.Dsl.Inconsistent

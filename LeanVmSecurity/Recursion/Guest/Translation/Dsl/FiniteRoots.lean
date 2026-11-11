/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Constraints

/-! Finite exponent contracts use exact root products rather than unchecked bound assumptions. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.FiniteRoots
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- An ordered root product describes an exact consecutive set of generator powers. -/
def term (value : Term) (start count : Nat) : Term := .roots value start count

/-- Congruence transports every exact root through one independently checked value equality. -/
def congruence (proof : EqualityProof) (start count : Nat) : EqualityProof := .roots proof start count

/-- The field product of the same exact consecutive roots. -/
abbrev product := rootProduct

/-- Defined source values evaluate the root product without any further memory access. -/
theorem eval (value : Term) (read : K → Option E) (fp : K) (x : E)
    (accessed : value.eval read fp = some x) (start count : Nat) :
    (term value start count).eval read fp = some (product x start count) := by
  simp only [term, Term.eval, accessed, Option.map_some]

/-- Rebasing a root equation preserves every root and the exact advised value operand. -/
theorem inFrame (value frame : Term) (start count : Nat) :
    (term value start count).inFrame frame = term (value.inFrame frame) start count := by rfl

/-- A zero product contains an actual root in its stated finite interval. -/
theorem root (x : E) (start count : Nat) (zero : product x start count = 0) :
    ∃ exponent, start ≤ exponent ∧ exponent < start + count ∧ x = ofK (gpow exponent) := by
  induction count generalizing start with
  | zero => exact False.elim (one_ne_zero zero)
  | succ count ih =>
    rcases mul_eq_zero.mp zero with first | later
    · refine ⟨start, Nat.le_refl _, by omega, ?_⟩
      have same := congrArg (fun y : E => y + ofK (gpow start)) first
      simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using same
    · obtain ⟨exponent, lower, upper, same⟩ := ih (start + 1) later
      exact ⟨exponent, by omega, by omega, same⟩

/-- Every stated root makes the exact finite product zero. -/
theorem zero (x : E) (start count exponent : Nat) (lower : start ≤ exponent)
    (upper : exponent < start + count) (same : x = ofK (gpow exponent)) : product x start count = 0 := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (x + ofK (gpow start)) * product x (start + 1) count = 0
    by_cases first : exponent = start
    · subst exponent
      rw [same, CharTwo.add_self_eq_zero, zero_mul]
    · rw [ih (start + 1) (by omega) (by omega), mul_zero]

/-- A zero root equation recovers both the actual source read and its finite natural exponent. -/
theorem sound (value : Term) (count : Nat) (read : K → Option E) (fp : K)
    (holds : (Equation.mk (term value 0 count) (.constant 0)).Holds read fp) :
    ∃ exponent, exponent < count ∧ value.eval read fp = some (ofK (gpow exponent)) := by
  obtain ⟨result, accessed, constant⟩ := holds
  have resultZero : result = 0 := Option.some.inj constant.symm
  subst result
  obtain ⟨value, valueRead, computed⟩ := Option.map_eq_some_iff.mp accessed
  obtain ⟨exponent, _, upper, same⟩ := root value 0 count computed
  exact ⟨exponent, by omega, same ▸ valueRead⟩

/-- Decode only the exact compact consecutive-root expression with its original interval. -/
def decode (expression : Term) : Option (Term × Nat) := do
  let .roots value 0 count := expression | none
  guard (0 < count)
  pure (value, count)

end LeanVmSecurity.Recursion.Translation.Dsl.FiniteRoots

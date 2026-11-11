/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Field.Generator

/-! Opening sizes use ordinary natural bounds before interpreting generator exponents. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.OpeningSize
open LeanVmSecurity.Field

/-- The exact source size-selector literal cancels twenty-two generator factors. -/
theorem selector_literal : K.ofBits 8198552432976855044 * gpow 22 = 1 := by
  decide +kernel

/-- The checked seven-size selector restricts its original logarithm to twenty-two through twenty-eight. -/
theorem log_of_selector (log selector : Nat) (logBound : log < 34) (selectorBound : selector < 7)
    (checked : ofK (gpow log) * ofK (K.ofBits 8198552432976855044) = ofK (gpow selector)) :
    log = selector + 22 := by
  have scaled := congrArg (fun x : E => x * ofK (gpow 22)) checked
  rw [mul_assoc, ← ofK_mul, selector_literal] at scaled
  change ofK (gpow log) * 1 = ofK (gpow selector) * ofK (gpow 22) at scaled
  rw [mul_one, ← ofK_mul, ← pow_add] at scaled
  exact gpow_injOn (by change log < 2 ^ 64 - 1; omega)
    (by change selector + 22 < 2 ^ 64 - 1; omega) (ofK_injective scaled)

/-- The actual upper-quotient check cannot wrap when both its natural operands fit below the generator order. -/
theorem upper_of_quotient (total log difference : Nat) (totalBound : total < 99 * 2 ^ 34)
    (logBound : log < 34) (differenceBound : difference < 2 ^ 36)
    (checked : ofK (gpow (2 ^ log)) / ofK (gpow total) = ofK (gpow difference)) :
    total ≤ 2 ^ log := by
  have nonzero : ofK (gpow total) ≠ 0 := by
    intro zero
    have same : gpow total = 0 := ofK_injective zero
    exact pow_ne_zero total g_ne_zero same
  have multiplied := (div_eq_iff nonzero).mp checked
  rw [← ofK_mul, ← pow_add] at multiplied
  have powerBound : 2 ^ log ≤ (2 : Nat) ^ 33 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have same : 2 ^ log = difference + total := gpow_injOn
    (by change 2 ^ log < 2 ^ 64 - 1; omega)
    (by change difference + total < 2 ^ 64 - 1; omega) (ofK_injective multiplied)
  omega

/-- A column's positive contribution to the actual total fits every accepted opening size. -/
theorem column_bound (column total log : Nat) (contribution : 2 ^ column ≤ total)
    (upper : total ≤ 2 ^ log) (logBound : log < 29) : column < 29 := by
  have ordered : column ≤ log := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp
    (contribution.trans upper)
  omega

end LeanVmSecurity.Recursion.GuestReader.OpeningSize

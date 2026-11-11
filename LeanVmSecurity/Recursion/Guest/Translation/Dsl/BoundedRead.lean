/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FrameCheck

/-! An exact frame origin and an actual higher read establish addressability of a smaller fixed cell. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.BoundedRead
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A fixed-address read retains the actual upper address and the original frame-origin equality. -/
structure Certificate where
  /-- The requested natural memory index. -/
  target : Nat
  /-- An already read natural memory index at least as large. -/
  ceiling : Nat
  /-- The current frame is exactly the initial multiplicative unit. -/
  origin : EqualityProof
  /-- The upper cell has an independently established defined value. -/
  accessed : EqualityProof

/-- A defined self-equality exports only the requested exact fixed cell. -/
def equation (target : Nat) : Equation := ⟨.local (gpow target), .local (gpow target)⟩

/-- Fixed reads require the exact original frame and an actual upper access below the generator order. -/
def check (premises : List Equation) (certificate : Certificate) : Bool :=
  certificate.target ≤ certificate.ceiling && certificate.ceiling < 2 ^ 64 - 1 &&
    checkTermEq premises (.frame 1) (.constant 1) certificate.origin &&
    checkTermEq premises (.local (gpow certificate.ceiling)) (.local (gpow certificate.ceiling)) certificate.accessed

/-- Addressability follows from the existing committed image, without a memory-size or allocation assumption. -/
theorem sound (premises : List Equation) (certificate : Certificate)
    (checked : check premises certificate = true) {κ : Nat} (image : MemImage κ)
    (small : κ < 64) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds image.read fp) :
    (equation certificate.target).Holds image.read fp := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨lower, order⟩, origin⟩, accessed⟩ := checked
  obtain ⟨value, frame, literal⟩ := checkTermEq_sound premises _ _ certificate.origin image.read fp valid origin
  have frameOne : fp = 1 := by
    have same : ofK (fp * 1) = (1 : E) := (Option.some.inj frame).trans (Option.some.inj literal).symm
    apply ofK_injective
    simpa only [mul_one, ofK, CompPoly.Extension.Ext.ofBase_one] using same
  subst fp
  obtain ⟨value, read, _⟩ := checkTermEq_sound premises _ _ certificate.accessed image.read 1 valid accessed
  change image.read (1 * gpow certificate.ceiling) = some value at read
  rw [one_mul] at read
  have ceilingBound : certificate.ceiling < 2 ^ κ := by
    by_contra outside
    have absent := gLog?_gpow_eq_none (Nat.le_of_not_gt outside) order
    simp only [MemImage.read, absent, Option.map_none] at read
    cases read
  let target : Fin (2 ^ κ) := ⟨certificate.target, Nat.lt_of_le_of_lt lower ceilingBound⟩
  refine ⟨image target, ?_, ?_⟩ <;>
    simpa only [equation, Term.eval, one_mul] using image.read_gpow small target

end LeanVmSecurity.Recursion.Translation.Dsl.BoundedRead

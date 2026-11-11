/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Field.Native
public import LeanVmSecurity.Field.Generator

/-! Certified base-field powers keep generator offsets on the machine-word carrier. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.NativeArithmetic
open LeanVmSecurity.Field

/-- Binary base-field powers use only the existing certified masked word product. -/
def power (a : K) (n : Nat) : K :=
  BF64.Word.toField (BF64.wordPow (BF64.Word.ofField 1) BF64.Word.mulMasked (BF64.Word.ofField a) n)

/-- Word powers preserve the exact polynomial-basis value of specification powers. -/
theorem power_eq (a : K) (n : Nat) : power a n = a ^ n := by
  rw [power, BF64.map_wordPow BF64.Word.toField BF64.Word.toField_injective
    _ BF64.Word.mulMasked (BF64.Word.toField_ofField 1) BF64.Word.toField_mulMasked,
    BF64.Word.toField_ofField]

/-- The compiled power dictionary retains binary machine-word exponentiation. -/
@[instance_reducible] def nativePow : Pow K Nat := ⟨power⟩

/-- Base-field generator powers compile through an exactly equal power dictionary. -/
@[csimp] theorem pow_native : BF64.instPowNat = nativePow := by
  exact congrArg Pow.mk (funext fun a => funext fun n => (power_eq a n).symm)

/-- Compute a generator offset with the certified word-power implementation. -/
def generator (n : Nat) : K := power g n

/-- Generator offsets compile directly through the certified word-power implementation. -/
@[csimp] theorem generator_native : gpow = generator := by
  funext n
  exact (power_eq g n).symm

end LeanVmSecurity.Recursion.Translation.Dsl.NativeArithmetic

/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6.
-/
module

public import LeanVmSecurity.Field.Basic
public import Clean.Utils.FiniteField

@[expose] public section

namespace LeanVmSecurity.Field

/-- Clean's `FiniteField K`: `val` is the word's value and `fromNat` its inverse below `2^64`. -/
instance instFiniteFieldK : FiniteField K where
  val x := x.toBitVec.toNat
  fromNat := K.ofBits
  size := 2 ^ 64
  val_lt x := x.toBitVec.isLt
  val_injective := fun _ _ h ↦ BF64.toBitVec_injective (BitVec.eq_of_toNat_eq h)
  val_fromNat n hn := by simp [K.ofBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  val_zero := rfl
  val_one := rfl

/-- The interface introduces no second field structure: its `Field K` is CompPoly's. -/
theorem instFiniteFieldK_toField : (instFiniteFieldK.toField : Field K) = BF64.instField := rfl

end LeanVmSecurity.Field

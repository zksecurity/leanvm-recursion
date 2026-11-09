/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.PackedColumns
/-! Scalar conditional loads for packed table columns. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open CompStark.Sumcheck
/-- Read one packed coordinate without constructing a padded extension scalar. -/
@[inline] def PackedColumns.coordinateWord (table : PackedColumns)
    (plane : PackedScalars table.height → BF64.Packed.Buffer table.height)
    (row column : USize) : UInt64 :=
  if hc : column < table.width.toUSize then
    let c := table.columns.toArray.uget column (by
      rw [USize.lt_iff_toNat_lt, USize.toNat_ofNat_of_lt' (by have := table.widthBound; omega)] at hc
      simpa only [Vector.size_toArray] using hc)
    if hr : row < table.height.toUSize then
      (readWord (plane c) row (by
        rw [USize.lt_iff_toNat_lt, USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)] at hr
        exact hr) table.heightBound).val
    else 0
  else 0
/-- Assemble padded table scalars after each coordinate has its native conditional result. -/
@[inline] def PackedColumns.getWords (table : PackedColumns) (row column : USize) : Scalar :=
  ⟨⟨table.coordinateWord (·.c0) row column⟩,
   ⟨table.coordinateWord (·.c1) row column⟩,
   ⟨table.coordinateWord (·.c2) row column⟩⟩
/-- Coordinate-wise padded loads preserve the complete packed-table scalar. -/
@[csimp] theorem PackedColumns.getD_words : getD = getWords := by
  funext table row column
  unfold getD getWords coordinateWord PackedScalars.getD PackedScalars.read
  split
  · split <;> rfl
  · rfl
/-- Deliver a base-field product directly to a specialized scalar-word continuation. -/
@[inline] def withBaseProduct {A : Type} (a : BF64.Word) (b : Scalar)
    (next : UInt64 → UInt64 → UInt64 → A) : A :=
  if a.val = 0 then next 0 0 0 else if a.val = 1 then next b.c0.val b.c1.val b.c2.val else
    let p := BF64.WordExt3.mulScalar b a
    next p.c0.val p.c1.val p.c2.val
/-- Base-product delivery agrees with the dispatched scalar result in every branch. -/
theorem withBaseProduct_eq {A : Type} (a : BF64.Word) (b : Scalar)
    (next : UInt64 → UInt64 → UInt64 → A) :
    withBaseProduct a b next = next (mulBaseWord a b).c0.val (mulBaseWord a b).c1.val (mulBaseWord a b).c2.val := by
  unfold withBaseProduct mulBaseWord
  split
  · rfl
  · split <;> rfl
/-- Keep dispatch branches outside the scalar product's native-word continuation. -/
@[inline] def withProduct {A : Type} (a b : Scalar)
    (next : UInt64 → UInt64 → UInt64 → A) : A :=
  if a.c1.val = 0 ∧ a.c2.val = 0 then withBaseProduct a.c0 b next
  else if b.c1.val = 0 ∧ b.c2.val = 0 then withBaseProduct b.c0 a next
  else
    let p := CompStark.Sumcheck.extMulFive a b
    next p.c0.val p.c1.val p.c2.val
/-- Branch-local product delivery preserves the complete field multiplication. -/
theorem withProduct_eq {A : Type} (a b : Scalar)
    (next : UInt64 → UInt64 → UInt64 → A) :
    withProduct a b next = next (mul a b).c0.val (mul a b).c1.val (mul a b).c2.val := by
  rw [← mulDispatched_eq]
  unfold withProduct mulDispatched
  split
  · exact withBaseProduct_eq ..
  · split
    · exact withBaseProduct_eq ..
    · rfl
end LeanVmSecurity.Prover.Bus

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Physical

/-! Physical stack size bounds from the verifier's public setup caps. -/

@[expose] public section

namespace LeanVmSecurity.Instance

open LeanVmSecurity.Semantics LeanVmSecurity.Protocol

noncomputable section

/-- Every physical piece fits in the physical stack dimension. -/
theorem piece_height_le (prog : Program) (layout : Layout) (piece : Piece) :
    piece.height prog layout ≤ stackVars prog layout := by
  have h := (blocks prog layout).offset_add_pow_le_total (pieceIndex prog layout piece)
  rw [block_size] at h
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.le_add_left _ _).trans (h.trans (blocks_fit prog layout))

/-- The mandatory memory size supplies more than the twelve initial schedule variables. -/
theorem stackVars_min (prog : Program) (layout : Layout) (valid : layout.Valid) :
    12 ≤ stackVars prog layout := by
  have h := piece_height_le prog layout (.memory 0)
  change layout.memoryLog ≤ stackVars prog layout at h
  have hm := valid.2.1
  change 16 ≤ layout.memoryLog at hm
  omega

/-- A table's rounded height respects the executed-row cap. -/
theorem table_height_max (layout : Layout) (valid : layout.Valid) (table : Fin 6) :
    layout.height table ≤ 32 := by
  apply max_le
  · split <;> decide
  · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    exact max_le (by decide) (valid.1 table)

/-- Packing the six slot coordinates is the largest possible physical piece height. -/
theorem piece_height_max (prog : Program) (layout : Layout) (valid : layout.Valid) (piece : Piece) :
    piece.height prog layout ≤ 38 := by
  cases piece with
  | column table c => exact (table_height_max layout valid table).trans (by decide)
  | memory limb => exact valid.2.2.trans (by decide)
  | memoryFinalize => exact valid.2.2.trans (by decide)
  | bytecodeFinalize => exact prog.logSize_le.trans (by decide)
  | keccak => have := table_height_max layout valid 5; change layout.height 5 + 6 ≤ 38; omega

/-- The physical stack has fewer than 256 independently aligned pieces. -/
theorem piece_card : Fintype.card Piece ≤ 256 := by decide +kernel

/-- Summing bounded physical pieces gives a conservative 46-variable stack cap. -/
theorem stackVars_max (prog : Program) (layout : Layout) (valid : layout.Valid) :
    stackVars prog layout ≤ 46 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [Algebra.Blocks.total_eq_sum]
  calc
    _ ≤ ∑ _ : Fin (blocks prog layout).n, (2 : ℕ) ^ 38 := by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.pow_le_pow_right (by decide) (piece_height_max prog layout valid ((pieceEquiv prog layout) i))
    _ = Fintype.card Piece * 2 ^ 38 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact congrArg (· * 2 ^ 38) ((Fintype.card_fin _).symm.trans
        (Fintype.card_congr (pieceEquiv prog layout)))
    _ ≤ 256 * 2 ^ 38 := Nat.mul_le_mul_right _ piece_card
    _ = 2 ^ 46 := by decide

end
end LeanVmSecurity.Instance

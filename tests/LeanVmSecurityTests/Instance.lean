/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Parameters

/-! Kernel-checked non-vacuity of the concrete physical parameter constructor. -/

@[expose] public section

namespace LeanVmSecurityTests.Instance

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol LeanVmSecurity.Instance

/-- One final bytecode instruction at the minimum bytecode size. -/
def smallProgram : Program := ⟨0, by decide, fun _ => .setConstant 1 0⟩

/-- Empty executed prefixes with the mandatory minimum physical memory and Keccak padding. -/
def smallLayout : Layout := ⟨fun _ => 0, 16⟩

/-- The minimum layout satisfies every verifier-announced row and memory cap. -/
theorem smallLayout_valid : smallLayout.Valid := by
  refine ⟨fun _ => Nat.zero_le _, by decide, by decide⟩

/-- The minimum layout fits production's exact-query dimension range. -/
theorem smallLayout_stack : 15 ≤ stackVars smallProgram smallLayout ∧
    stackVars smallProgram smallLayout ≤ 28 := by
  constructor
  · have h := piece_height_le smallProgram smallLayout (.memory 0)
    change 16 ≤ stackVars smallProgram smallLayout at h
    omega
  · have cap : ∀ piece : Piece, piece.height smallProgram smallLayout ≤ 16 := by
      intro piece
      cases piece with
      | column table c => fin_cases table <;> norm_num [Piece.height, Layout.height, smallLayout]
      | memory _ | memoryFinalize => exact le_rfl
      | bytecodeFinalize => decide
      | keccak => norm_num [Piece.height, Layout.height, smallLayout]
    exact (stackVars_le_of_piece_height smallProgram smallLayout 16 cap piece_card).trans (by decide)

/-- Zero public input words. -/
def smallInput : PublicInput := ⟨fun _ => 0⟩

/-- A concrete bundle with all structural, encoding and decoder proofs checked by the kernel. -/
noncomputable def smallParameters :
    LeanVmSecurity.Compose.Parameters smallProgram smallInput
      (stackVars smallProgram smallLayout) (packs smallLayout) :=
  parameters smallLayout smallProgram smallInput smallLayout_valid 1 (by decide) smallLayout_stack productionChoices

example : Nonempty (LeanVmSecurity.Compose.Parameters smallProgram smallInput
    (stackVars smallProgram smallLayout) (packs smallLayout)) := ⟨smallParameters⟩

/-- Every permitted initial rate yields an inhabited concrete parameter bundle. -/
noncomputable def smallParametersAtRate (rate : ℕ) (hrate : 1 ≤ rate ∧ rate ≤ 4) :
    LeanVmSecurity.Compose.Parameters smallProgram smallInput
      (stackVars smallProgram smallLayout) (packs smallLayout) :=
  parameters smallLayout smallProgram smallInput smallLayout_valid rate hrate smallLayout_stack productionChoices

example : LeanVmSecurity.Compose.initialRate (smallParametersAtRate 4 (by decide)).schedule = 4 :=
  parameters_initialRate smallLayout smallProgram smallInput smallLayout_valid 4 (by decide)
    smallLayout_stack productionChoices

example : (List.ofFn (tableValueColumn 5)) =
    List.range 13 ++ (List.range 25).map (40 + ·) ++ (List.range 25).map (90 + ·) ++
      (List.range 27).map (13 + ·) := by decide +kernel

example : (blocks (⟨1, by decide, fun _ => .setConstant 1 0⟩ : Program) smallLayout).total = 308293 := by
  rw [blocks_total]
  simp only [pieceOrder, List.map_append, List.sum_append, Piece.height, Layout.height,
    smallLayout, Nat.clog_one_right, Nat.zero_le, max_eq_left]
  decide +kernel

example : productionQueries 0 4 = [223, 56, 32] := rfl

example : productionQueries 3 13 = [56, 32, 23, 18, 15, 12] := rfl

example : LeanVmSecurity.Compose.openingClaimBound = 142 := by decide

end LeanVmSecurityTests.Instance

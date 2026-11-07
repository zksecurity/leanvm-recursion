/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.GkrTotality
/-! Native allocation bounds derived from valid public bus layouts. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- A maximum fold preserves a common bound on its initial value and elements. -/
theorem fold_max_le (items : List Nat) (initial bound : Nat) (start : initial ≤ bound)
    (bounded : ∀ item ∈ items, item ≤ bound) : items.foldl max initial ≤ bound := by
  induction items generalizing initial with
  | nil => exact start
  | cons item items ih =>
    exact ih (max initial item) (max_le start (bounded item List.mem_cons_self))
      (fun x hx => bounded x (List.mem_cons_of_mem item hx))

/-- Each bus source height respects the thirty-two-variable public cap. -/
theorem source_height_cap (prog : Semantics.Program) (layout : Layout) (valid : layout.Valid) (source : Source) :
    source.height layout prog ≤ 32 := by
  cases source with
  | state _ => exact Nat.zero_le _
  | memory _ => exact valid.2.2
  | bytecode _ => exact prog.logSize_le
  | table t _ | count t _ => exact Instance.table_height_max layout valid t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- Every bus side has fewer than two hundred fifty-six source blocks. -/
theorem sources_length_cap (side : Fin 3) : (sources side).length ≤ 256 := by
  fin_cases side <;> decide +kernel

/-- Summing the capped source blocks fits a forty-variable ambient bus cube. -/
theorem leafCount_cap (prog : Semantics.Program) (layout : Layout) (valid : layout.Valid) (side : Fin 3) :
    leafCount layout prog side ≤ 2 ^ 40 := by
  unfold leafCount
  have bound : ((sources side).map (fun s => 2 ^ s.height layout prog)).sum ≤
      ((sources side).map (fun _ => 2 ^ 32)).sum := by
    apply List.sum_le_sum
    intro source member
    exact Nat.pow_le_pow_right (by decide) (source_height_cap prog layout valid source)
  have length := sources_length_cap side
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at bound
  omega

/-- The actual common bus depth fits the native forty-variable allocation budget. -/
theorem busDepth_cap (prog : Semantics.Program) (layout : Layout) (valid : layout.Valid) :
    layout.busDepth prog ≤ 40 := by
  unfold Layout.busDepth
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  apply max_le (by decide)
  apply fold_max_le _ _ _ (Nat.zero_le _)
  intro count member
  obtain ⟨side, rfl⟩ := List.mem_ofFn.mp member
  exact leafCount_cap prog layout valid side

/-- All descending table rounds respect the thirty-two-variable cap. -/
theorem maxHeight_cap (layout : Layout) (valid : layout.Valid) : layout.maxHeight ≤ 32 := by
  unfold Layout.maxHeight
  apply fold_max_le _ _ _ (Nat.zero_le _)
  intro height member
  obtain ⟨table, rfl⟩ := List.mem_ofFn.mp member
  exact Instance.table_height_max layout valid table

/-- A forty-variable native allocation budget covers every smaller power-of-two column. -/
theorem native_power_fits (native : 8 * 2 ^ 40 < USize.size) (height : Nat) (bound : height ≤ 40) :
    8 * 2 ^ height < USize.size := by
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) bound
  omega

/-- The sixty-four-bit target admits every allocation covered by the public caps. -/
theorem native_capacity_of_64 (platform : System.Platform.numBits = 64) : 8 * 2 ^ 40 < USize.size := by
  change 8 * 2 ^ 40 < 2 ^ System.Platform.numBits
  rw [platform]
  decide +kernel

/-- Capped refined input tables fit all packed terminal column openings. -/
theorem Input.Refines.rows_fit {prog : Semantics.Program} (input : Input prog) (w : Witness prog)
    (refines : input.Refines w) (caps : Caps w) (native : 8 * 2 ^ 40 < USize.size) :
    ∀ t : Fin 6, 8 * input.rows[t].size < USize.size := by
  intro t
  rw [refines.rowCount input w t]
  apply native_power_fits native
  rw [refines.layout]
  exact (Instance.table_height_max _ ⟨fun t => caps.table_heights (tableOpcode t), caps.memory_size⟩ t).trans (by decide)

/-- Capped refined boundary columns fit all packed source openings. -/
theorem Input.Refines.boundaries_fit {prog : Semantics.Program} (input : Input prog) (w : Witness prog)
    (refines : input.Refines w) (caps : Caps w) (native : 8 * 2 ^ 40 < USize.size) :
    (8 * input.memory.size < USize.size) ∧
      (8 * input.memoryFinalize.size < USize.size) ∧ (8 * input.bytecodeFinalize.size < USize.size) := by
  have valid : input.layout.Valid := by
    rw [refines.layout]
    exact ⟨fun t => caps.table_heights (tableOpcode t), caps.memory_size⟩
  have each (column : BoundaryColumn) : 8 * (boundaryWords input column).size < USize.size := by
    rw [boundaryWords_size input w refines caps.memory_shape]
    apply native_power_fits native
    cases column with
    | memory _ | memoryFinalize => exact valid.2.2.trans (by decide)
    | bytecodeFinalize => exact prog.logSize_le.trans (by decide)
  have memory := each (.memory 0)
  simp only [boundaryWords, Array.size_map] at memory
  exact ⟨memory, each .memoryFinalize, each .bytecodeFinalize⟩

end
end LeanVmSecurity.Prover.Bus

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Semantics
import Mathlib.Tactic.IntervalCases

/-! Source sponge bytes retain the exact little-endian lanes consumed by the permutation. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SpongeBytes
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A lane contributes its eight little-endian bytes in source message order. -/
def laneBytes (lane : UInt64) : List UInt8 :=
  (List.range 8).map fun i => ((lane >>> (8 * i).toUInt64) &&& 255).toUInt8

/-- Source cells serialize their two low lanes and omit the canonical zero top lane. -/
theorem cellBytes_eq_lanes (cell : E) :
    cellBytes cell = laneBytes (laneWord (cell.limb 0)) ++ laneBytes (laneWord (cell.limb 1)) := by
  rfl

/-- Reassembling the eight source bytes preserves every bit of the original lane. -/
theorem messageLane_laneBytes (lane : UInt64) : messageLane (laneBytes lane) 0 = lane := by
  simp only [messageLane, laneBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [← UInt64.toBitVec_inj]
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_and, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i bound
  interval_cases i <;> simp


/-- A source lane depends only on its eight actually selected message bytes. -/
theorem messageLane_congr (left right : List UInt8) (lo ro : Nat)
    (same : ∀ i < 8, left[lo + i]? = right[ro + i]?) :
    messageLane left lo = messageLane right ro := by
  simp only [messageLane, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide,
    List.foldl_cons, List.foldl_nil,
    same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
    same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]

/-- Bytes after a complete selected lane cannot affect that lane's source value. -/
theorem messageLane_append (bytes rest : List UInt8) (offset : Nat)
    (inside : offset + 8 ≤ bytes.length) :
    messageLane (bytes ++ rest) offset = messageLane bytes offset := by
  apply messageLane_congr
  intro i bound
  exact List.getElem?_append_left (by omega)

/-- Appending a later message suffix preserves an already complete serialized lane. -/
theorem messageLane_laneBytes_append (lane : UInt64) (rest : List UInt8) :
    messageLane (laneBytes lane ++ rest) 0 = lane := by
  rw [messageLane_append _ _ _ (by simp only [laneBytes, List.length_map, List.length_range]; omega),
    messageLane_laneBytes]

/-- Skipping complete serialized bytes selects the identical lane in the remaining message. -/
theorem messageLane_append_offset (front rest : List UInt8) (offset : Nat) :
    messageLane (front ++ rest) (front.length + offset) = messageLane rest offset := by
  apply messageLane_congr
  intro i bound
  rw [List.getElem?_append_right (by omega)]
  congr 1
  omega

/-- Each serialized source cell contributes exactly sixteen bytes. -/
theorem cellBytes_length (cell : E) : (cellBytes cell).length = 16 := by
  simp only [cellBytes, List.length_map, List.length_range]

/-- Either low lane is recovered from the exact byte position in its source cell. -/
theorem messageLane_cellBytes (cell : E) (lane : Fin 2) :
    messageLane (cellBytes cell) (8 * lane.val) = laneWord (cell.limb ⟨lane.val, by omega⟩) := by
  rw [cellBytes_eq_lanes]
  fin_cases lane
  · exact messageLane_laneBytes_append _ _
  · change messageLane (laneBytes (laneWord (cell.limb 0)) ++ laneBytes (laneWord (cell.limb 1))) 8 =
      laneWord (cell.limb 1)
    have offset := messageLane_append_offset (laneBytes (laneWord (cell.limb 0)))
      (laneBytes (laneWord (cell.limb 1))) 0
    simp only [laneBytes, List.length_map, List.length_range, Nat.add_zero] at offset
    exact offset.trans (messageLane_laneBytes _)

/-- A complete cell prefix contributes its exact byte count without inspecting the values. -/
theorem cellsBytes_length (cells : List E) : (cells.flatMap cellBytes).length = 16 * cells.length := by
  induction cells with
  | nil => rfl
  | cons cell cells ih =>
    simp only [List.flatMap_cons, List.length_append, cellBytes_length, ih, List.length_cons]
    omega

/-- A selected source cell lane is unchanged by the bytes of all other cells. -/
theorem messageLane_cells (cells : List E) (index : Fin cells.length) (lane : Fin 2) :
    messageLane (cells.flatMap cellBytes) (16 * index.val + 8 * lane.val) =
      laneWord (cells[index.val].limb ⟨lane.val, by omega⟩) := by
  induction cells with
  | nil => exact Fin.elim0 index
  | cons cell cells ih =>
    refine Fin.cases ?_ (fun i => ?_) index
    · simp only [List.flatMap_cons, Fin.val_zero, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [messageLane_append _ _ _ (by rw [cellBytes_length]; omega)]
      exact messageLane_cellBytes cell lane
    · simp only [List.flatMap_cons, Fin.val_succ, List.getElem_cons_succ]
      have offset : 16 * (i.val + 1) + 8 * lane.val = (cellBytes cell).length +
          (16 * i.val + 8 * lane.val) := by rw [cellBytes_length]; omega
      rw [offset, messageLane_append_offset]
      exact ih i

/-- Equal selected block lanes yield identical source sponge executions from the same state. -/
theorem spongeBlocks_congr (left right : List UInt8) (count offset : Nat) (initial : KeccakState)
    (same : ∀ block < count, ∀ lane : Fin 25, lane.val < 17 →
      messageLane left (offset + 136 * block + 8 * lane.val) =
        messageLane right (offset + 136 * block + 8 * lane.val)) :
    spongeBlocks left count offset initial = spongeBlocks right count offset initial := by
  induction count generalizing offset initial with
  | zero => rfl
  | succ count ih =>
    simp only [spongeBlocks]
    have first : (fun i : Fin 25 => if i.val < 17 then initial i ^^^
        messageLane left (offset + 8 * i.val) else initial i) =
        (fun i : Fin 25 => if i.val < 17 then initial i ^^^
        messageLane right (offset + 8 * i.val) else initial i) := by
      funext i
      split
      · rw [show messageLane left (offset + 8 * i.val) = messageLane right (offset + 8 * i.val) from
          by simpa only [Nat.mul_zero, Nat.add_zero] using same 0 (by omega) i (by assumption)]
      · rfl
    rw [first]
    apply ih
    intro block bound lane rate
    have selected := same (block + 1) (by omega) lane rate
    convert selected using 1 <;> congr 1 <;> omega

end LeanVmSecurity.Recursion.Translation.Dsl.SpongeBytes

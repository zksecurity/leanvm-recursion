/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeBytes

/-! Whole-cell messages retain ordinary byte padding across arbitrarily many rate blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SpongeWhole
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Ordinary padding contains one through seventeen complete lanes. -/
def padding (extra : Fin 17) : List UInt8 :=
  [1] ++ List.replicate (8 * (extra.val + 1) - 2) 0 ++ [128]

/-- Each padding lane retains the first domain byte and the final rate bit. -/
theorem padding_lane (extra : Fin 17) (i : Fin (extra.val + 1)) :
    messageLane (padding extra) (8 * i.val) =
      (if i.val = 0 then 1 else 0) ^^^
      (if i.val = extra.val then 0x8000000000000000 else 0) := by
  fin_cases extra <;> fin_cases i <;> decide

/-- Whole-cell source messages use the exact finite padding suffix selected by their lane remainder. -/
def bytes (cells : List E) : List UInt8 :=
  cells.flatMap cellBytes ++ padding ⟨16 - (2 * cells.length) % 17, by omega⟩

/-- Padding brings the message to the next complete rate block. -/
theorem bytes_length (cells : List E) :
    (bytes cells).length = 136 * (2 * cells.length / 17 + 1) := by
  simp only [bytes, List.length_append, SpongeBytes.cellsBytes_length, padding,
    List.length_cons, List.length_nil, List.length_replicate]
  omega

/-- The source's ordinary byte-count semantics agrees with the complete whole-cell block stream. -/
theorem sponge_eq (cells : List E) (initial : KeccakState) :
    sponge cells (some (16 * cells.length)) initial =
      stateToCells false (spongeBlocks (bytes cells) (2 * cells.length / 17 + 1) 0 initial) := by
  have length := SpongeBytes.cellsBytes_length cells
  have take : (cells.flatMap cellBytes).take (16 * cells.length) = cells.flatMap cellBytes := by
    rw [← length, List.take_length]
  have remainder : (16 * cells.length) % 136 = 8 * ((2 * cells.length) % 17) := by omega
  have different : (16 * cells.length) % 136 ≠ 135 := by omega
  have zeros : (135 - (16 * cells.length) % 136) % 136 - 1 =
      8 * (16 - (2 * cells.length) % 17 + 1) - 2 := by omega
  simp only [sponge, take, different, ↓reduceIte, zeros]
  simp only [List.append_assoc]
  change stateToCells false (spongeBlocks (bytes cells) (((bytes cells).length + 135) / 136) 0 initial) = _
  rw [bytes_length]
  congr 2
  omega

/-- Every rate lane is its ordered source coefficient or its exact domain and final padding bits. -/
theorem lane (cells : List E) (index : Nat) (bound : index < 17 * (2 * cells.length / 17 + 1)) :
    messageLane (bytes cells) (8 * index) =
      if early : index < 2 * cells.length then
        laneWord (cells[index / 2].limb ⟨index % 2, by omega⟩)
      else (if index = 2 * cells.length then 1 else 0) ^^^
        (if index + 1 = 17 * (2 * cells.length / 17 + 1) then 0x8000000000000000 else 0) := by
  by_cases early : index < 2 * cells.length
  · simp only [early, ↓reduceDIte]
    rw [bytes, SpongeBytes.messageLane_append _ _ _ (by rw [SpongeBytes.cellsBytes_length]; omega)]
    have offset : 8 * index = 16 * (index / 2) + 8 * (index % 2) := by omega
    rw [offset]
    exact SpongeBytes.messageLane_cells cells ⟨index / 2, by omega⟩ ⟨index % 2, by omega⟩
  · simp only [early, ↓reduceDIte]
    have offset : 8 * index = (cells.flatMap cellBytes).length + 8 * (index - 2 * cells.length) := by
      rw [SpongeBytes.cellsBytes_length]; omega
    rw [bytes, offset, SpongeBytes.messageLane_append_offset,
      padding_lane _ ⟨index - 2 * cells.length, by dsimp only; omega⟩]
    have first : (index - 2 * cells.length = 0) ↔ index = 2 * cells.length := by omega
    have last : (index - 2 * cells.length = 16 - (2 * cells.length) % 17) ↔
        index + 1 = 17 * (2 * cells.length / 17 + 1) := by omega
    simp only [first, last]

end LeanVmSecurity.Recursion.Translation.Dsl.SpongeWhole

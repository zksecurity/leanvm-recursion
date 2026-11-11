/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeBytes

/-! Whole-word messages retain the exact domain byte, omitted zero lanes and final rate bit. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.PaddedWords
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Up to eight complete source words leave space for ordinary Keccak padding in one block. -/
def padding (n : Fin 9) : List UInt8 := [1] ++ List.replicate (134 - 16 * n.val) 0 ++ [128]

/-- Every padding lane has its exact domain, zero or final-bit value. -/
theorem padding_lane (n : Fin 9) (i : Fin (17 - 2 * n.val)) : messageLane (padding n) (8 * i.val) =
    (if i.val = 0 then 1 else 0) ^^^
      (if 2 * n.val + i.val = 16 then 0x8000000000000000 else 0) := by
  fin_cases n <;> fin_cases i <;> decide

/-- The padded instruction contains every original word and all fixed suffix cells. -/
def inputs (n : Fin 9) (cells : Fin n.val → E) (i : Fin 13) : E :=
  if h : i.val < n.val then cells ⟨i.val, h⟩
  else ofK ((if i.val = n.val then K.ofBits 1 else 0) +
    (if i.val = 8 then K.ofBits 0x8000000000000000 else 0))

/-- A complete short message occupies exactly one padded rate block. -/
theorem sponge_block (n : Fin 9) (cells : Fin n.val → E) (initial : KeccakState) :
    sponge (List.ofFn cells) (some (16 * n.val)) initial =
      stateToCells false (spongeBlocks ((List.ofFn cells).flatMap cellBytes ++ padding n) 1 0 initial) := by
  have length : ((List.ofFn cells).flatMap cellBytes).length = 16 * n.val := by
    rw [SpongeBytes.cellsBytes_length, List.length_ofFn]
  have take : ((List.ofFn cells).flatMap cellBytes).take (16 * n.val) = (List.ofFn cells).flatMap cellBytes := by
    rw [← length, List.take_length]
  have count : 16 * n.val < 135 := by have := n.isLt; omega
  have zeros : (135 - (16 * n.val) % 136) % 136 - 1 = 134 - 16 * n.val := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have paddedLength : ((List.ofFn cells).flatMap cellBytes ++ padding n).length = 136 := by
    simp only [List.length_append, length, padding, List.length_cons, List.length_nil, List.length_replicate]
    omega
  simp only [sponge, take, Nat.mod_eq_of_lt (show 16 * n.val < 136 by omega),
    show 16 * n.val ≠ 135 by omega, ↓reduceIte]
  rw [show (135 - 16 * n.val) % 136 - 1 = 134 - 16 * n.val by simpa only [Nat.mod_eq_of_lt (show 16 * n.val < 136 by omega)] using zeros]
  simp only [padding, List.append_assoc] at paddedLength ⊢
  rw [paddedLength]

/-- Packed precompile input lanes are exactly the short source message and ordinary byte padding. -/
theorem input_state (n : Fin 9) (cells : Fin n.val → E) : cellsToState false (inputs n cells) =
    (fun i : Fin 25 => if i.val < 17 then
      messageLane ((List.ofFn cells).flatMap cellBytes ++ padding n) (8 * i.val) else 0) := by
  have length : ((List.ofFn cells).flatMap cellBytes).length = 16 * n.val := by
    rw [SpongeBytes.cellsBytes_length, List.length_ofFn]
  funext i
  by_cases early : i.val < 2 * n.val
  · have lane := SpongeBytes.messageLane_cells (List.ofFn cells)
      ⟨i.val / 2, by simp only [List.length_ofFn]; omega⟩ ⟨i.val % 2, by omega⟩
    have offset : 16 * (i.val / 2) + 8 * (i.val % 2) = 8 * i.val := by omega
    rw [offset] at lane
    simp only [show i.val < 17 by have := n.isLt; omega, ↓reduceIte]
    rw [SpongeBytes.messageLane_append _ _ _ (by omega), lane]
    simp only [List.getElem_ofFn, cellsToState, Bool.false_or, decide_eq_true_eq]
    simp only [show ¬17 ≤ i.val by have := n.isLt; omega, ↓reduceIte, inputs,
      show i.val / 2 < n.val by omega, ↓reduceDIte]
  · by_cases rate : i.val < 17
    · simp only [rate, ↓reduceIte]
      have offset : 8 * i.val = ((List.ofFn cells).flatMap cellBytes).length + 8 * (i.val - 2 * n.val) := by
        rw [length]; omega
      rw [offset, SpongeBytes.messageLane_append_offset,
        padding_lane n ⟨i.val - 2 * n.val, by omega⟩]
      fin_cases n <;> fin_cases i <;> norm_num at early <;> norm_num at rate <;>
        simp_all [cellsToState, inputs, laneWord, K.ofBits] <;> rfl
    · fin_cases n <;> fin_cases i <;> norm_num at early <;> norm_num at rate <;>
        simp_all [cellsToState, inputs, laneWord] <;> rfl

/-- Every short whole-word byte hash agrees with its exact one-block precompile permutation. -/
theorem sponge_eq (n : Fin 9) (cells : Fin n.val → E) : sponge (List.ofFn cells) (some (16 * n.val)) (fun _ => 0) =
    stateToCells false (keccakState (cellsToState false (inputs n cells))) := by
  rw [sponge_block, input_state]
  simp only [spongeBlocks, UInt64.zero_xor, Nat.zero_add]

end LeanVmSecurity.Recursion.Translation.Dsl.PaddedWords

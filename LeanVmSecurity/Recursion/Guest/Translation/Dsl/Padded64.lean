/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeBytes

/-! A complete four-cell message occupies eight lanes before the exact Keccak padding suffix. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Padded64
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The padding after a complete sixty-four-byte message fills the remaining nine rate lanes. -/
def padding : List UInt8 := [1] ++ List.replicate 70 0 ++ [128]

/-- The nine padding lanes contain the domain byte and final high bit at their exact positions. -/
theorem padding_lane (i : Fin 9) : messageLane padding (8 * i.val) =
    (if i.val = 0 then 1 else if i.val = 8 then 0x8000000000000000 else 0) := by
  fin_cases i <;> decide

/-- The instruction block contains the original four words, the domain byte and the final rate bit. -/
def inputs (cells : Fin 4 → E) (i : Fin 13) : E :=
  if h : i.val < 4 then cells ⟨i.val, h⟩
  else if i.val = 4 then E.ofLimbs (K.ofBits 1) 0 0
  else if i.val = 8 then E.ofLimbs (K.ofBits 0x8000000000000000) 0 0
  else 0

/-- The source byte sponge pads a complete four-word message into exactly one block. -/
theorem sponge_block (cells : Fin 4 → E) :
    sponge (List.ofFn cells) (some 64) (fun _ => 0) =
      stateToCells false (spongeBlocks ((List.ofFn cells).flatMap cellBytes ++ padding) 1 0 (fun _ => 0)) := by
  have length : ((List.ofFn cells).flatMap cellBytes).length = 64 := by
    rw [SpongeBytes.cellsBytes_length, List.length_ofFn]
  have take : ((List.ofFn cells).flatMap cellBytes).take 64 = (List.ofFn cells).flatMap cellBytes := by
    rw [← length, List.take_length]
  have paddedLength : ((List.ofFn cells).flatMap cellBytes ++ padding).length = 136 := by
    rw [List.length_append, length]
    rfl
  simp only [sponge, take]
  change stateToCells false (spongeBlocks ((List.ofFn cells).flatMap cellBytes ++ padding)
      ((((List.ofFn cells).flatMap cellBytes ++ padding).length + 135) / 136) 0 _) = _
  rw [paddedLength]

/-- The packed instruction rate is exactly the padded source message's seventeen lanes. -/
theorem input_state (cells : Fin 4 → E) : cellsToState false (inputs cells) =
    (fun i : Fin 25 => if i.val < 17 then
      messageLane ((List.ofFn cells).flatMap cellBytes ++ padding) (8 * i.val) else 0) := by
  have length : ((List.ofFn cells).flatMap cellBytes).length = 64 := by
    rw [SpongeBytes.cellsBytes_length, List.length_ofFn]
  funext i
  by_cases early : i.val < 8
  · have lane := SpongeBytes.messageLane_cells (List.ofFn cells)
      ⟨i.val / 2, by simp only [List.length_ofFn]; omega⟩ ⟨i.val % 2, by omega⟩
    have offset : 16 * (i.val / 2) + 8 * (i.val % 2) = 8 * i.val := by omega
    rw [offset] at lane
    simp only [show i.val < 17 by omega, ↓reduceIte]
    rw [SpongeBytes.messageLane_append _ _ _ (by omega), lane]
    simp only [List.getElem_ofFn, cellsToState, Bool.false_or, decide_eq_true_eq]
    simp only [show ¬17 ≤ i.val by omega, ↓reduceIte, inputs,
      show i.val / 2 < 4 by omega, ↓reduceDIte]
  · by_cases rate : i.val < 17
    · simp only [rate, ↓reduceIte]
      have offset : 8 * i.val = ((List.ofFn cells).flatMap cellBytes).length + 8 * (i.val - 8) := by
        rw [length]; omega
      rw [offset, SpongeBytes.messageLane_append_offset,
        padding_lane ⟨i.val - 8, by omega⟩]
      fin_cases i <;> norm_num at early <;> norm_num at rate <;>
        simp_all [cellsToState, inputs, laneWord, K.ofBits] <;> rfl
    · fin_cases i <;> norm_num at rate <;> simp_all [cellsToState, inputs, laneWord] <;> rfl

/-- Hashing four complete cells agrees with the exact padded precompile permutation. -/
theorem sponge_eq (cells : Fin 4 → E) : sponge (List.ofFn cells) (some 64) (fun _ => 0) =
    stateToCells false (keccakState (cellsToState false (inputs cells))) := by
  rw [sponge_block, input_state]
  simp only [spongeBlocks, UInt64.zero_xor, Nat.zero_add]

/-- The padded block's nine fixed suffix cells contain every domain, zero and final-bit constraint. -/
def suffix (i : Fin 9) : E := inputs (fun _ => 0) ⟨4 + i.val, by omega⟩

/-- Four retained source cells and all nine fixed suffix checks identify the entire instruction block. -/
theorem inputs_eq (actual : Fin 13 → E)
    (padding : ∀ i : Fin 9, actual ⟨4 + i.val, by omega⟩ = suffix i) :
    inputs (fun i : Fin 4 => actual ⟨i.val, by omega⟩) = actual := by
  funext i
  by_cases first : i.val < 4
  · simp only [inputs, first, ↓reduceDIte]
  · have h := padding ⟨i.val - 4, by omega⟩
    have same : 4 + (i.val - 4) = i.val := by omega
    simpa only [suffix, inputs, same, first, ↓reduceDIte] using h.symm

/-- The source's full sixty-four-byte hash follows from the exact padded permutation and source reads. -/
theorem sound (read : K → Option E) (a b out : Value) (actual outputs : Fin 13 → E)
    (left : words read a = some [actual 0, actual 1])
    (right : words read b = some [actual 2, actual 3])
    (output : Output read out outputs)
    (relation : KeccakCells false false actual outputs)
    (padding : ∀ i : Fin 9, actual ⟨4 + i.val, by omega⟩ = suffix i) :
    KeccakCall read "keccak" [a, b, out] := by
  simp only [KeccakCall, ↓reduceIte]
  refine ⟨a, b, out, [], [actual 0, actual 1], [actual 2, actual 3], none, none, none,
    rfl, left, rfl, right, rfl, rfl, rfl, rfl, [], rfl, ?_, 64, rfl, ?_⟩
  · intro x member
    simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact relation.1 0
    · exact relation.1 1
    · exact relation.1 2
    · exact relation.1 3
  · change Output read out (sponge (List.ofFn (fun i : Fin 4 => actual ⟨i.val, by omega⟩)) (some 64) (fun _ => 0))
    rw [sponge_eq, inputs_eq actual padding, ← funext relation.2]
    exact output

end LeanVmSecurity.Recursion.Translation.Dsl.Padded64

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CounterPadding

/-! Complete byte-counted sponge streams retain every full cell and the four-byte terminal counter. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.CounterStream
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The source front is followed by its four-byte counter and the exact remaining rate padding. -/
def bytes (front : List E) (counter : E) : List UInt8 :=
  front.flatMap cellBytes ++ CounterPadding.bytes counter ⟨16 - (2 * front.length) % 17, by omega⟩

/-- Four counter bytes and their padding finish the next complete rate block. -/
theorem bytes_length (front : List E) (counter : E) :
    (bytes front counter).length = 136 * (2 * front.length / 17 + 1) := by
  simp only [bytes, CounterPadding.bytes, List.length_append, SpongeBytes.cellsBytes_length,
    List.length_take, SpongeBytes.cellBytes_length, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

/-- The selected byte count preserves every full front cell and exactly the counter's four low bytes. -/
theorem take_bytes (front : List E) (counter : E) :
    ((front ++ [counter]).flatMap cellBytes).take (16 * front.length + 4) =
      front.flatMap cellBytes ++ (cellBytes counter).take 4 := by
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take_append]
  rw [List.take_of_length_le (by rw [SpongeBytes.cellsBytes_length]; omega)]
  rw [SpongeBytes.cellsBytes_length, show 16 * front.length + 4 - 16 * front.length = 4 by omega]

/-- Exact byte-counted source hashing agrees with the entire padded multi-block stream. -/
theorem sponge_eq (front : List E) (counter : E) (initial : KeccakState) :
    sponge (front ++ [counter]) (some (16 * front.length + 4)) initial =
      stateToCells false (spongeBlocks (bytes front counter) (2 * front.length / 17 + 1) 0 initial) := by
  have remainder : (16 * front.length + 4) % 136 = 8 * ((2 * front.length) % 17) + 4 := by omega
  have different : (16 * front.length + 4) % 136 ≠ 135 := by omega
  have zeros : (135 - (16 * front.length + 4) % 136) % 136 - 1 =
      8 * (16 - (2 * front.length) % 17) + 2 := by omega
  simp only [sponge, take_bytes, different, ↓reduceIte, zeros, List.append_assoc]
  change stateToCells false (spongeBlocks (bytes front counter) (((bytes front counter).length + 135) / 136) 0 initial) = _
  rw [bytes_length]
  congr 2
  omega

/-- Every absorbed lane contains its original source coefficient or its exact four-byte counter padding. -/
theorem lane (front : List E) (counter : E) (within : ByteBound.Within32 counter) (index : Nat)
    (bound : index < 17 * (2 * front.length / 17 + 1)) :
    messageLane (bytes front counter) (8 * index) =
      if early : index < 2 * front.length then
        laneWord (front[index / 2].limb ⟨index % 2, by omega⟩)
      else (if index = 2 * front.length then laneWord (counter.limb 0) ^^^ 0x100000000 else 0) ^^^
        (if index + 1 = 17 * (2 * front.length / 17 + 1) then 0x8000000000000000 else 0) := by
  by_cases early : index < 2 * front.length
  · simp only [early, ↓reduceDIte]
    rw [bytes, SpongeBytes.messageLane_append _ _ _ (by rw [SpongeBytes.cellsBytes_length]; omega)]
    have offset : 8 * index = 16 * (index / 2) + 8 * (index % 2) := by omega
    rw [offset]
    exact SpongeBytes.messageLane_cells front ⟨index / 2, by omega⟩ ⟨index % 2, by omega⟩
  · simp only [early, ↓reduceDIte]
    have offset : 8 * index = (front.flatMap cellBytes).length + 8 * (index - 2 * front.length) := by
      rw [SpongeBytes.cellsBytes_length]; omega
    rw [bytes, offset, SpongeBytes.messageLane_append_offset,
      CounterPadding.lane counter within _ ⟨index - 2 * front.length, by dsimp only; omega⟩]
    have first : (index - 2 * front.length = 0) ↔ index = 2 * front.length := by omega
    have last : (index - 2 * front.length = 16 - (2 * front.length) % 17) ↔
        index + 1 = 17 * (2 * front.length / 17 + 1) := by omega
    simp only [first, last]

end LeanVmSecurity.Recursion.Translation.Dsl.CounterStream

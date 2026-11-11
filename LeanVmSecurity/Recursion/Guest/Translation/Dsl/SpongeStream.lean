/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeWhole

/-! Complete source streams retain their explicit finalization mode and exact zero tails. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SpongeStream
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Final streams include domain padding; nonfinal streams use exactly the original bytes. -/
def bytes (finalize : Bool) (cells : List E) : List UInt8 :=
  if finalize then SpongeWhole.bytes cells else cells.flatMap cellBytes

/-- The exact number of consumed rate blocks includes a partial nonfinal block's zero tail. -/
def blocks (finalize : Bool) (count : Nat) : Nat :=
  if finalize then 2 * count / 17 + 1 else (2 * count + 16) / 17

/-- Finalization determines the source byte-count argument without changing its state semantics. -/
def length (finalize : Bool) (count : Nat) : Option Nat :=
  if finalize then some (16 * count) else none

/-- Both finalization modes agree with the original source sponge definition. -/
theorem sponge_eq (finalize : Bool) (cells : List E) (initial : KeccakState) :
    sponge cells (length finalize cells.length) initial =
      stateToCells false (spongeBlocks (bytes finalize cells) (blocks finalize cells.length) 0 initial) := by
  cases finalize with
  | true => exact SpongeWhole.sponge_eq cells initial
  | false =>
    simp only [length, bytes, blocks, Bool.false_eq_true, ↓reduceIte, sponge,
      SpongeBytes.cellsBytes_length]
    congr 2
    omega

/-- Reads beyond the original source byte stream supply exact zero lane tails. -/
theorem lane_zero (cells : List E) (index : Nat) (outside : 2 * cells.length ≤ index) :
    messageLane (cells.flatMap cellBytes) (8 * index) = 0 := by
  have empty : messageLane ([] : List UInt8) 0 = 0 := by decide
  rw [← empty]
  apply SpongeBytes.messageLane_congr
  intro i bound
  rw [List.getElem?_eq_none (by rw [SpongeBytes.cellsBytes_length]; omega)]
  rfl

/-- Each absorbed lane is an original coefficient, exact final padding or a proved zero tail. -/
theorem lane (finalize : Bool) (cells : List E) (index : Nat)
    (bound : index < 17 * blocks finalize cells.length) :
    messageLane (bytes finalize cells) (8 * index) =
      if early : index < 2 * cells.length then
        laneWord (cells[index / 2].limb ⟨index % 2, by omega⟩)
      else if finalize then
        (if index = 2 * cells.length then 1 else 0) ^^^
          (if index + 1 = 17 * blocks finalize cells.length then 0x8000000000000000 else 0)
      else 0 := by
  cases finalize with
  | true => exact SpongeWhole.lane cells index bound
  | false =>
    simp only [bytes, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i early
      have offset : 8 * index = 16 * (index / 2) + 8 * (index % 2) := by omega
      rw [offset]
      exact SpongeBytes.messageLane_cells cells ⟨index / 2, by omega⟩ ⟨index % 2, by omega⟩
    · exact lane_zero cells index (by omega)

end LeanVmSecurity.Recursion.Translation.Dsl.SpongeStream

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.HashBytes

/-! Complete source absorption blocks compose with the final padded message suffix in wire order. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.HashStream
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Splitting a chronological block traversal preserves the intermediate state and next byte offset. -/
theorem blocks_add (bytes : List UInt8) (first rest offset : Nat) (initial : KeccakState) :
    spongeBlocks bytes (first + rest) offset initial =
      spongeBlocks bytes rest (offset + 136 * first) (spongeBlocks bytes first offset initial) := by
  induction first generalizing offset initial with
  | zero => simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, spongeBlocks]
  | succ first ih =>
    rw [Nat.succ_add, spongeBlocks, ih, spongeBlocks]
    congr 1
    omega

/-- Complete blocks in a prefix never inspect the later byte suffix. -/
theorem blocks_prefix (front rest : List UInt8) (count offset : Nat) (initial : KeccakState)
    (inside : offset + 136 * count ≤ front.length) :
    spongeBlocks (front ++ rest) count offset initial = spongeBlocks front count offset initial := by
  induction count generalizing offset initial with
  | zero => rfl
  | succ count ih =>
    have lanes : (fun i : Fin 25 => if i.val < 17 then
        initial i ^^^ messageLane (front ++ rest) (offset + 8 * i.val) else initial i) =
        (fun i : Fin 25 => if i.val < 17 then
        initial i ^^^ messageLane front (offset + 8 * i.val) else initial i) := by
      funext i
      split
      · rw [SpongeBytes.messageLane_append _ _ _ (by omega)]
      · rfl
    rw [spongeBlocks, lanes, ih _ _ (by omega), spongeBlocks]

/-- Skipping a byte prefix yields the same block traversal of the remaining bytes. -/
theorem blocks_suffix (front rest : List UInt8) (count offset : Nat) (initial : KeccakState) :
    spongeBlocks (front ++ rest) count (front.length + offset) initial =
      spongeBlocks rest count offset initial := by
  induction count generalizing offset initial with
  | zero => rfl
  | succ count ih =>
    have lanes : (fun i : Fin 25 => if i.val < 17 then
        initial i ^^^ messageLane (front ++ rest) (front.length + offset + 8 * i.val) else initial i) =
        (fun i : Fin 25 => if i.val < 17 then
        initial i ^^^ messageLane rest (offset + 8 * i.val) else initial i) := by
      funext i
      split
      · rw [Nat.add_assoc, SpongeBytes.messageLane_append_offset]
      · rfl
    rw [spongeBlocks, lanes, Nat.add_assoc, ih, spongeBlocks]

/-- Concatenating an integral number of rate blocks feeds its exact final state into the suffix. -/
theorem blocks_append (front rest : List UInt8) (count later : Nat) (initial : KeccakState)
    (aligned : front.length = 136 * count) :
    spongeBlocks (front ++ rest) (count + later) 0 initial =
      spongeBlocks rest later 0 (spongeBlocks front count 0 initial) := by
  rw [blocks_add, blocks_prefix front rest count 0 initial (by omega), Nat.zero_add, ← aligned]
  exact blocks_suffix front rest later 0 _

/-- A whole-cell prefix ending at a rate boundary contributes no bytes to the final padding suffix. -/
theorem padded_append (front rest : List E) (aligned : front.length % 17 = 0) :
    SpongeWhole.bytes (front ++ rest) = front.flatMap Translation.Dsl.cellBytes ++ SpongeWhole.bytes rest := by
  have remainder : (2 * (front.length + rest.length)) % 17 = (2 * rest.length) % 17 := by omega
  simp only [SpongeWhole.bytes, List.flatMap_append, List.length_append, remainder, List.append_assoc]

/-- Source absorption without final padding retains the exact state after all complete message blocks. -/
theorem unpadded_state (front : List E) (aligned : front.length % 17 = 0) (initial : KeccakState) :
    cellsToState false (sponge front none initial) =
      spongeBlocks (front.flatMap Translation.Dsl.cellBytes) (2 * front.length / 17) 0 initial := by
  simp only [sponge, cellsToState_stateToCells, SpongeBytes.cellsBytes_length]
  congr 1
  omega

/-- Consecutive unpadded source calls compose at a complete rate boundary. -/
theorem unpadded_append (front rest : List E) (aligned : front.length % 17 = 0) (initial : KeccakState) :
    sponge (front ++ rest) none initial =
      sponge rest none (cellsToState false (sponge front none initial)) := by
  rw [unpadded_state front aligned]
  have count : (16 * front.length + 16 * rest.length + 135) / 136 =
      2 * front.length / 17 + (16 * rest.length + 135) / 136 := by omega
  have length : (front.flatMap Translation.Dsl.cellBytes).length = 136 * (2 * front.length / 17) := by
    rw [SpongeBytes.cellsBytes_length]
    omega
  simp only [sponge, List.flatMap_append, List.length_append, SpongeBytes.cellsBytes_length, count]
  rw [blocks_append _ _ _ _ _ length]

/-- Full source hashing equals unpadded prefix absorption followed by the padded suffix. -/
theorem sponge_append (front rest : List E) (aligned : front.length % 17 = 0) (initial : KeccakState) :
    sponge (front ++ rest) (some (16 * (front ++ rest).length)) initial =
      sponge rest (some (16 * rest.length)) (cellsToState false (sponge front none initial)) := by
  have count : 2 * (front ++ rest).length / 17 + 1 =
      2 * front.length / 17 + (2 * rest.length / 17 + 1) := by
    rw [List.length_append]
    omega
  have length : (front.flatMap Translation.Dsl.cellBytes).length = 136 * (2 * front.length / 17) := by
    rw [SpongeBytes.cellsBytes_length]
    omega
  rw [SpongeWhole.sponge_eq, SpongeWhole.sponge_eq, padded_append front rest aligned,
    count, blocks_append _ _ _ _ _ length, unpadded_state front aligned]

/-- A zero-byte final call hashes the empty suffix regardless of its unused advised cells. -/
theorem zero_length (cells : List E) (initial : KeccakState) :
    sponge cells (some 0) initial = sponge [] (some 0) initial := by
  simp only [sponge, List.take_zero]

/-- Splitting source hashing at a complete rate boundary preserves the exact published byte digest. -/
theorem digest_append (front rest : List E) (aligned : front.length % 17 = 0) :
    let output := sponge rest (some (16 * rest.length))
      (cellsToState false (sponge front none (fun _ => 0)))
    [output 0, output 1] =
      Commit.digestScalars (Commit.hash ⟨((front ++ rest).flatMap Translation.Dsl.cellBytes).toArray⟩) := by
  dsimp only
  rw [← sponge_append front rest aligned]
  exact HashBytes.sponge_digest (front ++ rest)

end LeanVmSecurity.Recursion.GuestReader.HashStream

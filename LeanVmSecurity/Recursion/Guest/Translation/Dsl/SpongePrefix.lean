/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PaddedWords

/-! Source byte counts select exact cell prefixes independently of unused trailing source words. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SpongePrefix
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Sixteen bytes per source cell make byte truncation agree with complete-word truncation. -/
theorem bytes_take (cells : List E) (n : Nat) :
    (cells.take n).flatMap cellBytes = (cells.flatMap cellBytes).take (16 * n) := by
  induction n generalizing cells with
  | zero => simp only [List.take_zero, List.flatMap_nil, Nat.mul_zero]
  | succ n ih =>
    cases cells with
    | nil => simp only [List.take_nil, List.flatMap_nil]
    | cons cell rest =>
      rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, List.take_append]
      have bound : (cellBytes cell).length ≤ 16 * (n + 1) := by rw [SpongeBytes.cellBytes_length]; omega
      rw [List.take_of_length_le bound, SpongeBytes.cellBytes_length]
      rw [show 16 * (n + 1) - 16 = 16 * n by omega, ← ih]

/-- A byte count within a known prefix is independent of the cells that follow it. -/
theorem append (front rest : List E) (length : Nat) (bound : length ≤ 16 * front.length)
    (initial : KeccakState) :
    sponge (front ++ rest) (some length) initial = sponge front (some length) initial := by
  simp only [sponge, List.flatMap_append]
  rw [List.take_append_of_le_length (by simpa only [SpongeBytes.cellsBytes_length] using bound)]

/-- Whole-word source byte counts use exactly the selected ordered source prefix. -/
theorem take (cells : List E) (n : Nat) (initial : KeccakState) :
    sponge cells (some (16 * n)) initial = sponge (cells.take n) (some (16 * n)) initial := by
  simp only [sponge, bytes_take, List.take_take, Nat.min_self]

end LeanVmSecurity.Recursion.Translation.Dsl.SpongePrefix

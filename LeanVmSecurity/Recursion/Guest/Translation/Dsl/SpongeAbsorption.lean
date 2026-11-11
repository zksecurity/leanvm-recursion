/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PaddedWords

/-! Sponge absorption preserves arbitrary previous states and the exact packed lane alignment. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SpongeAbsorption
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Polynomial-basis field addition is exactly lane XOR. -/
theorem laneWord_add (left right : K) : laneWord (left + right) = laneWord left ^^^ laneWord right := by
  rfl

/-- Packed cell addition is lane-wise XOR in both actual precompile layouts. -/
theorem cellsToState_add (odd : Bool) (left right : Fin 13 → E) :
    cellsToState odd (fun i => left i + right i) =
      fun i => cellsToState odd left i ^^^ cellsToState odd right i := by
  funext i
  exact (congrArg laneWord (limb_add _ _ _)).trans (laneWord_add _ _)

/-- A short padded message absorbs into the complete supplied previous state. -/
theorem padded (n : Fin 9) (cells : Fin n.val → E) (initial : KeccakState) :
    sponge (List.ofFn cells) (some (16 * n.val)) initial =
      stateToCells false (keccakState (fun i => initial i ^^^
        cellsToState false (PaddedWords.inputs n cells) i)) := by
  rw [PaddedWords.sponge_block]
  simp only [spongeBlocks, Nat.zero_add]
  congr 2
  funext i
  have unpacked := congrFun (PaddedWords.input_state n cells) i
  split
  · rename_i rate
    simp only [rate, ↓reduceIte] at unpacked
    exact congrArg (fun lane => initial i ^^^ lane) unpacked.symm
  · rw [unpacked]
    simp only [show ¬i.val < 17 by assumption, ↓reduceIte, UInt64.xor_zero]

end LeanVmSecurity.Recursion.Translation.Dsl.SpongeAbsorption

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeWhole
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PermutationTrace

/-! Complete permutation chains preserve every intermediate state and exact rate-block offset. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SpongeChain
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Appending one block consumes the exact state after all earlier blocks. -/
theorem append (bytes : List UInt8) (count offset : Nat) (initial : KeccakState) :
    spongeBlocks bytes (count + 1) offset initial =
      keccakState (fun i => if i.val < 17 then
        spongeBlocks bytes count offset initial i ^^^ messageLane bytes (offset + 136 * count + 8 * i.val)
        else spongeBlocks bytes count offset initial i) := by
  induction count generalizing offset initial with
  | zero => simp only [spongeBlocks, Nat.mul_zero, Nat.add_zero]
  | succ count ih =>
    rw [spongeBlocks, ih]
    congr 1
    funext i
    simp only [spongeBlocks]
    have offsets : offset + 136 + 136 * count = offset + 136 * (count + 1) := by omega
    rw [offsets]

/-- The state before a block is the initial state or the complete output of its exact predecessor. -/
def previous (count : Nat) (initial : KeccakState) (outputOdd : Fin count → Bool)
    (outputs : Fin count → Fin 13 → E) (block : Fin count) : KeccakState :=
  if first : block.val = 0 then initial
  else cellsToState (outputOdd ⟨block.val - 1, by omega⟩) (outputs ⟨block.val - 1, by omega⟩)

/-- Every accepted absorption equation fixes the complete source state through the corresponding actual permutation. -/
theorem sound (bytes : List UInt8) (count : Nat) (initial : KeccakState)
    (inputOdd outputOdd : Fin count → Bool) (inputs outputs : Fin count → Fin 13 → E)
    (relations : ∀ b, KeccakCells (inputOdd b) (outputOdd b) (inputs b) (outputs b))
    (absorbed : ∀ b i, cellsToState (inputOdd b) (inputs b) i =
      if i.val < 17 then previous count initial outputOdd outputs b i ^^^
        messageLane bytes (136 * b.val + 8 * i.val) else previous count initial outputOdd outputs b i) :
    ∀ b, cellsToState (outputOdd b) (outputs b) = spongeBlocks bytes (b.val + 1) 0 initial := by
  have step : ∀ b, cellsToState (outputOdd b) (outputs b) = keccakState (cellsToState (inputOdd b) (inputs b)) := by
    intro b
    rw [show outputs b = stateToCells (outputOdd b) (keccakState (cellsToState (inputOdd b) (inputs b))) from funext (relations b).2]
    exact cellsToState_stateToCells _ _
  have all : ∀ n, ∀ b : Fin count, b.val = n →
      cellsToState (outputOdd b) (outputs b) = spongeBlocks bytes (n + 1) 0 initial := by
    intro n
    induction n with
    | zero =>
      intro b first
      rw [step, append]
      congr 1
      funext i
      rw [absorbed]
      simp only [previous, first, ↓reduceDIte, spongeBlocks, Nat.zero_add, Nat.mul_zero]
    | succ n ih =>
      intro b index
      have priorBound : n < count := by have := b.isLt; omega
      have prior := ih ⟨n, priorBound⟩ rfl
      rw [step, append]
      congr 1
      funext i
      rw [absorbed]
      have nonzero : b.val ≠ 0 := by omega
      have pred : b.val - 1 = n := by omega
      simp only [previous, nonzero, ↓reduceDIte, pred]
      rw [prior]
      simp only [Nat.zero_add, index]
  intro b
  exact all b.val b rfl

end LeanVmSecurity.Recursion.Translation.Dsl.SpongeChain

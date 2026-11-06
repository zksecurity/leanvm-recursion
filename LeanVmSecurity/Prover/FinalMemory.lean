/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.ExecutionCompleteness
public import LeanVmSecurity.Prover.Fast.AddressRefinement

/-! Final zero-filled memory, its canonical committed image and public input boundaries. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- The memory data rows contain exactly one three-limb word per allocated cell. -/
theorem Memory.data_size (memory : Memory) : (memRows memory.data).size = memory.cells.size := by
  simp only [Memory.data, memRows, eq_self, and_self, ↓reduceDIte, Memory.words, Array.size_map]

/-- An exactly allocated power-of-two memory retains its announced logarithm in the image interface. -/
theorem Memory.data_log (memory : Memory) (size : memory.cells.size = 2 ^ memoryLog)
    (cap : memoryLog ≤ maxLogMem) : (imageOf memory.data).1 = memoryLog := by
  simp only [imageOf, memory.data_size, size, Nat.log_pow (by decide : 1 < 2), Nat.min_eq_left cap]

/-- The committed image word is exactly the zero-filled allocated cell, without truncating any limb. -/
theorem Memory.data_word (memory : Memory) (i : Fin (2 ^ (imageOf memory.data).1)) :
    (imageOf memory.data).2 i = (memory.cells[i.val]?.getD {}).value.getD 0 := by
  simp only [imageOf, memRows, Memory.data, eq_self, and_self, ↓reduceDIte,
    Memory.words, Array.getElem?_map]
  cases found : memory.cells[i.val]? with
  | none => rfl
  | some cell =>
    simp only [Option.map_some, Option.getD_some, limbs, circuit_norm]
    exact ofLimbs_limb _

/-- Canonical address lookup resolves every allocated exponent to its exact cell. -/
theorem Memory.resolve_gpow (memory : Memory) (size : memory.cells.size = 2 ^ memoryLog)
    (addresses : memory.addresses = Addresses.build memoryLog)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (i : Fin (2 ^ memoryLog)) :
    memory.resolve (gpow i.val) = .ok i.val := by
  obtain ⟨book, cells, links⟩ := memory
  dsimp only at addresses size ⊢
  subst book
  simp only [resolve, Fast.buildAddresses_lookup memoryLog bound i, size, i.isLt, ↓reduceIte]
  rfl

/-- Final zero-filled reads recover exactly the cell's initialized value or its canonical zero. -/
theorem Memory.finalWord_gpow (memory : Memory) (size : memory.cells.size = 2 ^ memoryLog)
    (addresses : memory.addresses = Addresses.build memoryLog)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (i : Fin (2 ^ memoryLog)) :
    finalWord memory (gpow i.val) = (memory.cells[i.val]?.getD {}).value.getD 0 := by
  unfold finalWord
  rw [memory.resolve_gpow size addresses bound i]
  simp only [Except.toOption, Option.bind_some]
  unfold Memory.read
  cases found : memory.cells[i.val]? with
  | none =>
    have inside : i.val < memory.cells.size := by rw [size]; exact i.isLt
    have someCell := Array.getElem?_eq_some_getElem! memory.cells i.val inside
    rw [found] at someCell
    cases someCell
  | some cell =>
    simp only [Option.getD_some]
    cases cell.value <;> rfl

/-- The total final-word reader models all written values and pending equalities of well-linked memory. -/
theorem Memory.finalWord_models (memory : Memory) (size : memory.cells.size = 2 ^ memoryLog)
    (addresses : memory.addresses = Addresses.build memoryLog)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (linked : memory.Linked []) :
    memory.Models (fun i => finalWord memory (gpow i)) := by
  have model := memory.models_words linked
  constructor
  · intro i cell found value hv
    have inside : i < 2 ^ memoryLog := by rw [← size]; exact (Array.getElem?_eq_some_iff.mp found).1
    change finalWord memory (gpow i) = value
    rw [memory.finalWord_gpow size addresses bound ⟨i, inside⟩]
    exact model.1 i cell found value hv
  · intro i cell found j edge
    obtain ⟨other, otherFound, _⟩ := (linked i cell found).2 j edge
    have inside : i < 2 ^ memoryLog := by rw [← size]; exact (Array.getElem?_eq_some_iff.mp found).1
    have otherInside : j < 2 ^ memoryLog := by rw [← size]; exact (Array.getElem?_eq_some_iff.mp otherFound).1
    change finalWord memory (gpow i) = finalWord memory (gpow j)
    rw [memory.finalWord_gpow size addresses bound ⟨i, inside⟩,
      memory.finalWord_gpow size addresses bound ⟨j, otherInside⟩]
    exact model.2 i cell found j edge

/-- A successful public execution's total final-word reader satisfies every retained memory constraint. -/
theorem ExecutionFacts.finalWord_models {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    machine.memory.Models (fun i => finalWord machine.memory (gpow i)) := by
  have cap : memoryLog ≤ 32 := facts.memoryLogBounds.2
  have bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1 :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) cap).trans (by decide)
  exact machine.memory.finalWord_models facts.size facts.addresses bound facts.linked

end LeanVmSecurity.Prover

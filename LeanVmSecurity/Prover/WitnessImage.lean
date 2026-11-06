/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.FinalMemory

/-! Exact committed image and public boundaries of every successful honest execution. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- The memory cap keeps every allocated exponent below the generator's order. -/
theorem ExecutionFacts.address_bound {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    2 ^ memoryLog ≤ 2 ^ 64 - 1 :=
  (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) facts.memoryLogBounds.2).trans (by decide)

/-- The committed image is the total final reader on the exact announced finite domain. -/
theorem Memory.image_eq (memory : Memory) (size : memory.cells.size = 2 ^ memoryLog)
    (addresses : memory.addresses = Addresses.build memoryLog) (cap : memoryLog ≤ maxLogMem)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) :
    imageOf memory.data = ⟨memoryLog, fun i => finalWord memory (gpow i.val)⟩ := by
  have logarithm := memory.data_log size cap
  have words := memory.data_word
  generalize original : imageOf memory.data = image at logarithm words ⊢
  obtain ⟨log, image⟩ := image
  dsimp only at logarithm
  subst log
  apply congrArg (fun values : MemImage memoryLog => Sigma.mk memoryLog values)
  funext i
  exact (words i).trans (memory.finalWord_gpow size addresses bound i).symm

/-- Every successful execution commits the complete canonical final memory image. -/
theorem ExecutionFacts.image_eq {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    imageOf machine.memory.data = ⟨memoryLog, fun i => finalWord machine.memory (gpow i.val)⟩ :=
  machine.memory.image_eq facts.size facts.addresses facts.memoryLogBounds.2 facts.address_bound

/-- The exact allocated array loses no memory rows through the prover-data interface. -/
theorem ExecutionFacts.wellShaped {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    WellShapedData machine.memory.data := by
  constructor
  rw [machine.memory.data_size, facts.image_eq]
  exact facts.size

/-- The honest image has the public memory size and both canonical public-input words. -/
theorem ExecutionFacts.publicBoundary {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    (machine.witness code.program).PublicBoundary input := by
  change minLogMem ≤ (imageOf machine.memory.data).1 ∧
    (imageOf machine.memory.data).1 ≤ maxLogMem ∧
    (imageOf machine.memory.data).2.read (gpow 0) = some input.word0 ∧
    (imageOf machine.memory.data).2.read (gpow 1) = some input.word1
  rw [facts.image_eq]
  have inputs := facts.boundary _ facts.finalWord_models
  have twoCells : 2 ≤ 2 ^ memoryLog := (by decide : 2 ≤ 2 ^ minLogMem).trans
    (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) facts.memoryLogBounds.1)
  refine ⟨facts.memoryLogBounds.1, facts.memoryLogBounds.2, ?_, ?_⟩
  · rw [MemImage.read_gpow (κ := memoryLog) (by have := facts.memoryLogBounds.2; change memoryLog ≤ 32 at this; omega) _ ⟨0, by omega⟩]
    exact congrArg some inputs.1
  · rw [MemImage.read_gpow (κ := memoryLog) (by have := facts.memoryLogBounds.2; change memoryLog ≤ 32 at this; omega) _ ⟨1, by omega⟩]
    exact congrArg some inputs.2

end LeanVmSecurity.Prover

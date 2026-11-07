/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.MemoryMessages
public import LeanVmSecurity.Prover.WitnessRows

/-! Complete alias-sensitive memory bus balance and nonzero lookup counts. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Generated memory pulls enumerate exactly the chronological counted accesses. -/
theorem ExecutionFacts.memory_pulls {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    ((machine.witness code.program).messages MemPull .pull).Perm
      ((records.flatMap CountedStep.memoryEvents).map fun event =>
        (⟨gpow event.1.val, gpow event.2,
          limbs (finalWord machine.memory (gpow event.1.val))⟩ : MemMsg K)) := by
  apply (machine.witness_messages code.program MemPull .pull).trans
  rw [facts.steps, List.flatMap_map, List.map_flatMap]
  apply List.Perm.flatMap_left
  intro record present
  exact CountedStep.Valid.memory_pull record _ (facts.valid record present) facts.finalWord_models _

/-- The generated memory bus telescopes every access against the complete image seed and final counts. -/
theorem ExecutionFacts.memory_balanced {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    BalancedPair (machine.witness code.program).bus.memory := by
  have logarithm := machine.memory.data_log facts.size facts.memoryLogBounds.2
  subst memoryLog
  have images (i : Fin (2 ^ (imageOf machine.memory.data).1)) :
      (imageOf machine.memory.data).2 i =
        finalWord machine.memory (gpow i.val) := by
    exact (machine.memory.data_word i).trans
      (machine.memory.finalWord_gpow facts.size facts.addresses facts.address_bound i).symm
  let message := fun (i : Fin (2 ^ (imageOf machine.memory.data).1)) (count : Nat) =>
    (⟨gpow i.val, gpow count, limbs (finalWord machine.memory (gpow i.val))⟩ : MemMsg K)
  have history := facts.memoryHistory.balanced message
  have pulls := facts.memory_pulls
  have pushes := pulls.map (fun m => { m with count := g * m.count })
  rw [← Witness.memory_advances] at pushes
  simp only [List.map_map, Function.comp_def] at pushes
  simp only [message, gpow_succ, pow_zero] at history
  have balance := (List.Perm.refl _ |>.append pushes).trans
    (history.trans (pulls.symm.append (List.Perm.refl _)))
  simpa only [BalancedPair, Witness.bus, Machine.witness, images, Memory.counter, limbs] using balance

/-- Every memory and public-bytecode pull carries the nonzero power of its natural pre-access count. -/
theorem ExecutionFacts.countsNonzero {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    (machine.witness code.program).CountsNonzero := by
  constructor
  · intro message present
    obtain ⟨event, _, equality⟩ := List.mem_map.mp (facts.memory_pulls.mem_iff.mp present)
    subst message
    exact gpow_ne_zero event.2
  · intro message present
    obtain ⟨record, _, equality⟩ := List.mem_map.mp (facts.bytecode_pulls.mem_iff.mp present)
    subst message
    exact gpow_ne_zero record.bytecodeEvent.2

end LeanVmSecurity.Prover

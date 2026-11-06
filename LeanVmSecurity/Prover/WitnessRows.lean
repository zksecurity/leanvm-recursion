/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.StateBytecodeMessages
public import LeanVmSecurity.Prover.WitnessImage

/-! Row-local constraints, Keccak validity and public caps for generated tables. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Each generated row is the complete encoding of one valid chronological counted record. -/
theorem ExecutionFacts.row_record {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records)
    (op : Opcode) (row : Array K) (present : row ∈ (machine.witness code.program).rows op) :
    ∃ record ∈ records, record.step.instruction.opcode = op ∧ row = record.step.row machine.memory := by
  rw [machine.witness_rows] at present
  obtain ⟨step, selected, rfl⟩ := List.mem_map.mp present
  obtain ⟨member, opcode⟩ := List.mem_filter.mp selected
  rw [facts.steps] at member
  obtain ⟨record, retained, rfl⟩ := List.mem_map.mp member
  exact ⟨record, retained, of_decide_eq_true opcode, rfl⟩

/-- Every honest generated row has the correct width and satisfies its actual AIR constraints. -/
theorem ExecutionFacts.tableConstraints {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    (machine.witness code.program).TableConstraints := by
  intro op row present
  obtain ⟨record, retained, opcode, rfl⟩ := facts.row_record op row present
  rw [← opcode]
  exact ⟨record.step.row_size machine.memory
    (CountedStep.Valid.counts_size record _ (facts.valid record retained) _ facts.finalWord_models),
    record.step.row_constraints machine.memory machine.memory.data⟩

/-- Every honest Keccak row has the exact round-twelve and final permutation states. -/
theorem ExecutionFacts.keccakRowsValid {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records) :
    (machine.witness code.program).KeccakRowsValid := by
  intro row present
  obtain ⟨record, retained, opcode, rfl⟩ := facts.row_record .keccak row present
  exact record.step.keccak_relation machine.memory machine.memory.data opcode
    (CountedStep.Valid.counts_size record _ (facts.valid record retained) _ facts.finalWord_models)

/-- Successful honest execution with capped table heights satisfies every public instance size cap. -/
theorem ExecutionFacts.caps {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records)
    (heights : ∀ op, ((machine.witness code.program).rows op).length ≤ 2 ^ maxLogRows) :
    Caps (machine.witness code.program) := by
  refine ⟨?_, facts.wellShaped, heights, (instance_read_cap _ heights).2⟩
  change minLogMem ≤ (imageOf machine.memory.data).1 ∧ (imageOf machine.memory.data).1 ≤ maxLogMem
  rw [facts.image_eq]
  exact facts.memoryLogBounds

end LeanVmSecurity.Prover

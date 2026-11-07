/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.MemoryBusCompleteness
public import LeanVmSecurity.Prover.Fast.NativeInitializationRefinement

/-! Universal honest-run completeness of the specification and certified native witness generator. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Every successful honest run within the public table caps produces a satisfied witness. -/
theorem ExecutionFacts.satisfied {code : Executable} {input : PublicInput} {memoryLog : Nat}
    {machine : Machine} {records} (facts : ExecutionFacts code input memoryLog machine records)
    (heights : ∀ op, ((machine.witness code.program).rows op).length ≤ 2 ^ maxLogRows) :
    SatisfiedBy code.program input (machine.witness code.program) :=
  ⟨facts.tableConstraints, ⟨facts.state_balanced, facts.memory_balanced, facts.bytecode_balanced⟩,
    facts.countsNonzero, facts.caps heights, facts.keccakRowsValid, facts.publicBoundary⟩

/-- Successful capped execution universally satisfies the complete arithmetization relation. -/
theorem execute_satisfied (code : Executable) (input : PublicInput) (memoryLog fuel : Nat)
    (machine : Machine) (success : execute code input memoryLog fuel = .ok machine)
    (heights : ∀ op, ((machine.witness code.program).rows op).length ≤ 2 ^ maxLogRows) :
    SatisfiedBy code.program input (machine.witness code.program) := by
  obtain ⟨records, facts⟩ := execute_facts code input memoryLog fuel machine success
  exact facts.satisfied heights

end LeanVmSecurity.Prover

namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- The certified native executor inherits universal witness completeness through its full refinement theorem. -/
theorem execute_satisfied (code : Executable) (input : PublicInput) (memoryLog fuel : Nat)
    (fits : 24 * 2 ^ memoryLog < USize.size) (machine : Machine (2 ^ memoryLog))
    (success : execute code input memoryLog fuel = .ok machine)
    (heights : ∀ op, (((machine.view memoryLog).witness code.program).rows op).length ≤ 2 ^ maxLogRows) :
    SatisfiedBy code.program input ((machine.view memoryLog).witness code.program) := by
  have equal := execute_eq code input memoryLog fuel fits
  rw [success] at equal
  exact Prover.execute_satisfied code input memoryLog fuel (machine.view memoryLog) equal.symm heights

end LeanVmSecurity.Prover.Fast.Native

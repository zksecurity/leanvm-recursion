/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Certify

/-! Row-local AIR constraints of the witness generator, including honest jump witnesses. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Every generated row satisfies its local AIR residuals; lookup truth is proved separately. -/
theorem Step.row_constraints (memory : Memory) (step : Step) (data : ProverData K) :
    (opcodeOperations step.instruction.opcode).ConstraintsHold
      (Environment.fromArray (step.row memory) data) := by
  obtain ⟨source, instruction, counts, bytecodeCount⟩ := step
  cases instruction <;>
    simp only [opcodeOperations, Instr.opcode, operationsOf, xorTable, mulTable, setTable,
      derefTable, jumpTable, keccakTable, instructionStep, memRead, bytecodeRead,
      Operations.ConstraintsHold, circuit_norm, and_true]
  simp only [Step.row, Id.run_pure, circuit_norm]
  intro e he
  rcases he with rfl | rfl
  all_goals simp only [circuit_norm, List.getElem?_toArray, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  all_goals split_ifs with zero
  · simp only [zero, inv_zero, zero_mul, add_zero]
  · rw [mul_inv_cancel₀ zero, CharTwo.add_self_eq_zero]
  · simp only [zero, zero_mul]
  · rw [CharTwo.add_self_eq_zero, mul_zero]

end LeanVmSecurity.Prover

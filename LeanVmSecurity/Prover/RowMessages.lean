/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.RowConstraints
public import LeanVmSecurity.Prover.RowDecode

/-! Exact typed state, memory and public-bytecode messages of generated logical rows. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- The ISA's exact number of memory accesses for an executed instruction. -/
def instructionArity : Instr → Nat
  | .setConstant .. => 1
  | .keccak .. => 26
  | _ => 3

/-- SET's provable structure has exactly the eight production scalar coordinates. -/
theorem setRowOf_array (pc fp offset : K) (value : E) (count bytecodeCount : K) :
    (toElements (M := SetRow) (setRowOf pc fp offset value count bytecodeCount)).toArray =
      #[pc, fp, offset, value.limb 0, value.limb 1, value.limb 2, count, bytecodeCount] := by
  apply Array.toList_inj.mp
  simp only [Vector.toList_toArray, setRowOf, circuit_norm]
  rfl

/-- The generated logical row evaluated on one explicitly directed protocol channel. -/
def Step.messages (memory : Memory) (data : ProverData K) (step : Step)
    {Message : TypeMap} [ProvableType Message] (channel : Channel K Message)
    (direction : Channel.Direction) : List (Message K) :=
  operationMessages (opcodeOperations step.instruction.opcode)
    (Environment.fromArray (step.row memory) data) channel direction

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Every generated row pulls exactly its retained source registers. -/
theorem Step.state_pull (memory : Memory) (data : ProverData K) (step : Step)
    (shape : step.counts.size = instructionArity step.instruction) :
    step.messages memory data StatePull .pull = [step.source] := by
  obtain ⟨source, instruction, counts, bytecodeCount⟩ := step
  cases instruction <;> simp only [instructionArity] at shape <;>
    simp only [Step.messages, Instr.opcode, operationMessages, opcodeOperations, operationsOf,
      xorTable, mulTable, setTable, derefTable, jumpTable, keccakTable,
      instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
      List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
      StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush]
  all_goals simp only [shape, Step.row, setRowOf_array, keccakAddresses_read, Id.run_pure, circuit_norm,
    Array.getElem?_append, Array.getElem?_push, Array.size_push, Array.size_append, Array.size_ofFn, Vector.size_toArray, List.size_toArray,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
    ↓reduceIte, List.getElem?_toArray, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]

  all_goals rfl

/-- The logical instruction-address vector has the ISA's exact access arity. -/
theorem instructionAddresses_size (read : K → E) (source : Regs K) (instruction : Instr) :
    (instructionAddresses read source instruction).size = instructionArity instruction := by
  cases instruction <;> simp only [instructionAddresses, instructionArity, keccakAddresses,
    Array.size_append, Array.size_ofFn, List.size_toArray, List.length_cons, List.length_nil]

/-- An honest counted record stores exactly one count per ISA memory access. -/
theorem CountedStep.Valid.counts_size {prog : Program} (record : CountedStep n (2 ^ prog.logSize))
    (memory : Memory) (valid : record.Valid prog memory) (read : K → E)
    (model : memory.Models (fun i => read (gpow i))) :
    record.step.counts.size = instructionArity record.step.instruction := by
  have counts := congrArg List.length valid.1
  have addresses := congrArg List.length (valid.2.2.2.2 read model).2
  simp only [Array.length_toList, List.length_map, instructionAddresses_size] at counts addresses
  exact counts.trans addresses

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Every generated row fetches its exact retained public instruction and bytecode count. -/
theorem Step.bytecode_pull (memory : Memory) (data : ProverData K) (step : Step)
    (shape : step.counts.size = instructionArity step.instruction) :
    step.messages memory data BytecodePull .pull =
      [⟨step.source.pc, step.bytecodeCount, (entry step.instruction)[0],
        Vector.ofFn (fun j : Fin 10 => (entry step.instruction)[j.val + 1])⟩] := by
  obtain ⟨source, instruction, counts, bytecodeCount⟩ := step
  cases instruction <;> simp only [instructionArity] at shape <;>
    simp only [Step.messages, Instr.opcode, operationMessages, opcodeOperations, operationsOf,
      xorTable, mulTable, setTable, derefTable, jumpTable, keccakTable,
      instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
      List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
      StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush]
  all_goals simp only [shape, Step.row, setRowOf_array, keccakAddresses_read, Id.run_pure, circuit_norm,
    Array.getElem?_append, Array.getElem?_push, Array.size_push, Array.size_append, Array.size_ofFn, Vector.size_toArray, List.size_toArray,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
    ↓reduceIte, List.getElem?_toArray, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  all_goals simp only [entry, circuit_norm]
  all_goals rfl

/-- Every generated row has the exact logical column width of its opcode. -/
theorem Step.row_size (memory : Memory) (step : Step)
    (shape : step.counts.size = instructionArity step.instruction) :
    (step.row memory).size = opcodeWidth step.instruction.opcode := by
  obtain ⟨source, instruction, counts, bytecodeCount⟩ := step
  cases instruction <;> simp only [instructionArity] at shape <;>
    simp only [Step.row, setRowOf_array, keccakAddresses_read, Id.run_pure, Instr.opcode,
      opcodeWidth, circuit_norm, Array.size_append, Array.size_push, Array.size_ofFn,
      Vector.size_toArray, List.size_toArray, List.length_cons, List.length_nil,
      shape, Nat.reduceAdd]

attribute [local irreducible] keccakMiddle keccakState

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000 in
/-- Generated Keccak lanes satisfy the exact middle-round and final permutation relations. -/
theorem Step.keccak_relation (memory : Memory) (data : ProverData K) (step : Step)
    (opcode : step.instruction.opcode = .keccak)
    (shape : step.counts.size = instructionArity step.instruction) :
    KeccakRelation (valueFromOffset KeccakRow 0 (Environment.fromArray (step.row memory) data)) := by
  obtain ⟨source, instruction, counts, bytecodeCount⟩ := step
  cases instruction <;> try cases opcode
  simp only [instructionArity] at shape
  rw [keccak_step_row _ _ _ _ _ _ _ _ _ _ _ shape, valueFromOffset_encoded]
  simp only [KeccakRelation, keccakLaneState_ofFn, and_self]

/-- Total consecutive reads select the corresponding exponent-addressed words. -/
theorem readCells_total (read : K → E) (fp base : K) (n : Nat) :
    readCells (fun address => some (read address)) fp base n =
      some (fun i => read (gpow i.val * fp * base)) :=
  (readCells_eq_some_iff _ _ _ _ _).mpr (fun _ => rfl)

/-- The successor registers encoded by an honest instruction row. -/
def Step.successor (memory : Memory) (step : Step) : Regs K :=
  match step.instruction with
  | .jump oc od of =>
    if (finalWord memory (step.source.fp * oc)).limb 0 = 0 then step.source.next
    else ⟨(finalWord memory (step.source.fp * od)).limb 0,
      (finalWord memory (step.source.fp * of)).limb 0⟩
  | _ => step.source.next

/-- Successful ISA execution fixes exactly the successor encoded by the generated row. -/
theorem Step.successor_eq (memory : Memory) (step : Step) (next : Regs K)
    (exec : executeWith (fun address => some (finalWord memory address))
      step.source step.instruction = some next) : step.successor memory = next := by
  obtain ⟨source, instruction, counts, bytecodeCount⟩ := step
  cases instruction <;>
    simp only [executeWith, Option.bind_eq_bind, Option.bind_some, guard_bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, keccakAddresses_read, readCells_total] at exec
  all_goals try exact exec.2
  · exact exec.2.2
  · simpa only [Step.successor, base_zero_iff _ exec.1.1] using exec.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Every generated row pushes exactly its honest successor registers. -/
theorem Step.state_push (memory : Memory) (data : ProverData K) (step : Step)
    (shape : step.counts.size = instructionArity step.instruction) :
    step.messages memory data StatePush .push = [step.successor memory] := by
  obtain ⟨source, instruction, counts, bytecodeCount⟩ := step
  cases instruction <;> simp only [instructionArity] at shape <;>
    simp only [Step.messages, Instr.opcode, operationMessages, opcodeOperations, operationsOf,
      xorTable, mulTable, setTable, derefTable, jumpTable, keccakTable,
      instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
      List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
      StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush]
  all_goals simp only [shape, Step.row, setRowOf_array, keccakAddresses_read, Id.run_pure, circuit_norm,
    Array.getElem?_append, Array.getElem?_push, Array.size_push, Array.size_append, Array.size_ofFn,
    Vector.size_toArray, List.size_toArray, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, List.getElem?_toArray, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Step.successor, Regs.next]
  all_goals try rfl
  split_ifs <;> simp only [zero_mul, one_mul, zero_add, CharTwo.add_self_eq_zero,
    add_zero, add_assoc]

end LeanVmSecurity.Prover

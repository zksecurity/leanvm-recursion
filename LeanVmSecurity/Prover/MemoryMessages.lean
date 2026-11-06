/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.RowMessages
public import LeanVmSecurity.Prover.KeccakMessages

/-! Ordered honest memory messages and their exact natural-count occurrences. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- One honest memory message for each instruction access, retaining aliases and pre-access counts. -/
def Step.expectedMemory (memory : Memory) (step : Step) : List (MemMsg K) :=
  List.ofFn fun i : Fin (instructionArity step.instruction) =>
    let address := (instructionAddresses (finalWord memory) step.source step.instruction)[i.val]?.getD 0
    ⟨address, step.counts[i.val]?.getD 0, limbs (finalWord memory address)⟩

/-- The indexed message enumeration is the exact zip of ordered addresses and retained counts. -/
theorem Step.expectedMemory_eq_zip (memory : Memory) (step : Step)
    (shape : step.counts.size = instructionArity step.instruction) :
    step.expectedMemory memory =
      (instructionAddresses (finalWord memory) step.source step.instruction).toList.zipWith
        (fun address count => (⟨address, count, limbs (finalWord memory address)⟩ : MemMsg K))
        step.counts.toList := by
  have size := instructionAddresses_size (finalWord memory) step.source step.instruction
  apply List.ext_getElem
  · simp only [Step.expectedMemory, List.length_ofFn, List.length_zipWith,
      Array.length_toList, shape, size, Nat.min_self]
  · intro i left right
    have inside : i < instructionArity step.instruction := by
      simpa only [Step.expectedMemory, List.length_ofFn] using left
    have addressInside : i < (instructionAddresses (finalWord memory) step.source step.instruction).size := by rw [size]; exact inside
    have countInside : i < step.counts.size := by rw [shape]; exact inside
    simp only [Step.expectedMemory, List.getElem_ofFn, List.getElem_zipWith,
      Array.getElem_toList, getElem?_pos (instructionAddresses (finalWord memory) step.source step.instruction) i addressInside,
      getElem?_pos step.counts i countInside, Option.getD_some]

/-- Honest count/address histories determine every expected memory tuple with its natural multiplicity. -/
theorem CountedStep.Valid.expectedMemory {prog : Program} (record : CountedStep n (2 ^ prog.logSize))
    (memory : Memory) (valid : record.Valid prog memory)
    (model : memory.Models (fun i => finalWord memory (gpow i))) :
    record.step.expectedMemory memory = record.memoryEvents.map (fun event =>
      (⟨gpow event.1.val, gpow event.2, limbs (finalWord memory (gpow event.1.val))⟩ : MemMsg K)) := by
  rw [record.step.expectedMemory_eq_zip memory (CountedStep.Valid.counts_size record memory valid _ model),
    valid.1, ← (valid.2.2.2.2 (finalWord memory) model).2]
  simp only [List.zipWith_map, List.zipWith_self]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Non-Keccak generated rows pull the exact instruction accesses, with only DEREF's table reordering. -/
theorem Step.memory_pull_nonkeccak (memory : Memory) (data : ProverData K) (step : Step)
    (shape : step.counts.size = instructionArity step.instruction)
    (notKeccak : step.instruction.opcode ≠ .keccak) (next : Regs K)
    (exec : executeWith (fun address => some (finalWord memory address))
      step.source step.instruction = some next) :
    (step.messages memory data MemPull .pull).Perm (step.expectedMemory memory) := by
  obtain ⟨source, instruction, counts, bytecodeCount⟩ := step
  cases instruction <;> try exact False.elim (notKeccak rfl)
  all_goals simp only [executeWith, Option.bind_eq_bind, Option.bind_some,
    guard_bind_eq_some_iff, Option.pure_def, Option.some.injEq] at exec
  all_goals simp only [instructionArity] at shape
  all_goals simp only [Step.messages, Instr.opcode, operationMessages, opcodeOperations, operationsOf,
    xorTable, mulTable, setTable, derefTable, jumpTable, instructionStep, memRead, bytecodeRead,
    circuit_norm, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil,
    interactionMessage_eval, StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush]
  all_goals simp only [Step.row, setRowOf_array, Id.run_pure, circuit_norm,
    Array.getElem?_append, Array.size_append,
    Vector.size_toArray, List.size_toArray, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, List.getElem?_toArray, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Step.expectedMemory, instructionArity,
    instructionAddresses, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
  all_goals try simp only [mapRange_three, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ↓reduceIte, limbs_get, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  case xor =>
    rw [exec.1]
    simp only [limbs, limb_add]
    rfl
  case mulNative =>
    rw [exec.1, limbs_mul]
    rfl
  case setConstant =>
    rw [exec.1]
    rfl
  case deref =>
    rw [exec.2.1, limbs_derefSource]
    simp only [limbs, exec.1.1, exec.1.2]
    exact (List.Perm.swap _ _ []).cons _
  case jump =>
    simp only [limbs, exec.1.1.1, exec.1.1.2, exec.1.2.1.1, exec.1.2.1.2,
      exec.1.2.2.1, exec.1.2.2.2]
    rfl

attribute [local irreducible] keccakMiddle keccakState

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- A generated Keccak row pulls all twenty-six canonical input/output cells with the retained counts. -/
theorem Step.memory_pull_keccak (memory : Memory) (data : ProverData K) (step : Step)
    (shape : step.counts.size = instructionArity step.instruction)
    (opcode : step.instruction.opcode = .keccak) (next : Regs K)
    (exec : executeWith (fun address => some (finalWord memory address))
      step.source step.instruction = some next) :
    (step.messages memory data MemPull .pull).Perm (step.expectedMemory memory) := by
  obtain ⟨source, instruction, counts, rbc⟩ := step
  cases instruction <;> try cases opcode
  rename_i om tail b8 cap out oi oo
  simp only [instructionArity] at shape
  simp only [executeWith, keccakAddresses_read, readCells_total,
    Option.bind_eq_bind, Option.bind_some, guard_bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at exec
  apply List.Perm.of_eq
  simp only [Step.messages, Instr.opcode]
  rw [keccak_step_row _ _ _ _ _ _ _ _ _ _ _ shape, keccak_encoded_messages]
  change _ = List.ofFn (fun i : Fin (13 + 13) =>
    let address := (instructionAddresses (finalWord memory) source
      (.keccak om tail b8 cap out oi oo))[i.val]?.getD 0
    (⟨address, counts[i.val]?.getD 0, limbs (finalWord memory address)⟩ : MemMsg K))
  rw [List.ofFn_add (n := 13) (m := 13)]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext c
    have inside : c.val < counts.size := by omega
    simp only [instructionAddresses,
      keccakInputAddress, Vector.getElem_ofFn, Fin.val_castLE,
      Array.getElem?_append, Array.size_ofFn, keccakAddresses,
      Array.getElem_ofFn, Array.getElem?_ofFn, c.isLt, ↓reduceDIte, ↓reduceIte,
      Vector.getElem_mk, Array.getElem_push_lt inside,
      getElem?_pos counts c.val inside, Option.getD_some]
    congr 1
    simpa only [keccakAddresses, Array.getElem_ofFn] using
      keccakCell_unpack (fun c => finalWord memory (keccakAddresses source.fp om tail b8 cap)[c.val])
        oi exec.1.1 c
  · apply congrArg List.ofFn
    funext c
    have inside : c.val + 13 < counts.size := by omega
    have notInput : ¬ c.val + 13 < 13 := by omega
    simp only [keccakCell_pack, instructionAddresses, Fin.val_natAdd,
      show 13 + c.val = c.val + 13 from Nat.add_comm _ _,
      Array.getElem?_append, Array.size_ofFn, keccakAddresses,
      Vector.getElem_mk, Array.getElem_push_lt inside,
      notInput, ↓reduceIte, Nat.add_sub_cancel_right,
      Array.getElem?_ofFn, c.isLt, ↓reduceDIte, Option.getD_some,
      getElem?_pos counts (c.val + 13) inside]
    have output := exec.1.2 c
    dsimp only at output
    simp only [keccakAddresses] at output
    rw [output]

/-- Every generated row pulls the exact honest memory accesses, including repeated aliases. -/
theorem Step.memory_pull (memory : Memory) (data : ProverData K) (step : Step)
    (shape : step.counts.size = instructionArity step.instruction) (next : Regs K)
    (exec : executeWith (fun address => some (finalWord memory address))
      step.source step.instruction = some next) :
    (step.messages memory data MemPull .pull).Perm (step.expectedMemory memory) := by
  by_cases opcode : step.instruction.opcode = .keccak
  · exact step.memory_pull_keccak memory data shape opcode next exec
  · exact step.memory_pull_nonkeccak memory data shape opcode next exec

/-- Every counted row's actual lookup tuples are exactly its natural memory-history events. -/
theorem CountedStep.Valid.memory_pull {prog : Program} (record : CountedStep n (2 ^ prog.logSize))
    (memory : Memory) (valid : record.Valid prog memory)
    (model : memory.Models (fun i => finalWord memory (gpow i))) (data : ProverData K) :
    (record.step.messages memory data MemPull .pull).Perm
      (record.memoryEvents.map (fun event =>
        (⟨gpow event.1.val, gpow event.2, limbs (finalWord memory (gpow event.1.val))⟩ : MemMsg K))) := by
  rw [← CountedStep.Valid.expectedMemory record memory valid model]
  exact record.step.memory_pull memory data
    (CountedStep.Valid.counts_size record memory valid _ model) record.next (valid.2.2.2.2 _ model).1

end LeanVmSecurity.Prover

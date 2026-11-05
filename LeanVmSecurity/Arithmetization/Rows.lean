/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Statement

@[expose] public section

namespace LeanVmSecurity.Arithmetization

open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Legal dereference flags bind the row's flush tuple to its typed instruction. -/
theorem deref_row_entry (r : DerefRow K) (mode : DerefMode)
    (hflags : derefFlags mode = (r.fpc, r.ffp)) :
    #v[Opcode.deref.code] ++ #v[r.o1, r.o2, r.o3, r.fpc, r.ffp, 0, 0, 0, 0, 0] =
      entry (.deref r.o1 r.o2 r.o3 mode) := by
  have hpc : (derefFlags mode).1 = r.fpc := congrArg Prod.fst hflags
  have hfp : (derefFlags mode).2 = r.ffp := congrArg Prod.snd hflags
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_append]
  interval_cases i <;> simp [entry]
  · exact hpc.symm
  · exact hfp.symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000 in
/-- Local table soundness supplies one semantic instruction, its bytecode tuple, and its exact state transition. -/
theorem opcode_row_sound (op : Opcode) (env : Environment K)
    (hc : ConstraintsHold.Soundness env (opcodeOperations op))
    (hrel : op = .keccak → KeccakRelation (valueFromOffset KeccakRow 0 env)) :
    ∃ source target b ins,
      operationMessages (opcodeOperations op) env StatePull .pull = [source] ∧
      operationMessages (opcodeOperations op) env StatePush .push = [target] ∧
      operationMessages (opcodeOperations op) env BytecodePull .pull = [b] ∧
      b.pc = source.pc ∧ #v[b.opcode] ++ b.op = entry ins ∧
      execute (imageOf env.data).2 source ins = some target := by
  cases op with
  | xor =>
    let r := eval env (varFromOffset (F := K) XorRow 0)
    let target := eval env (xorTable.output (varFromOffset (F := K) XorRow 0) (size XorRow))
    let b : BytecodeMsg K := ⟨r.pc, r.rbc, Opcode.xor.code, #v[r.oA, r.oB, r.oC, 0, 0, 0, 0, 0, 0, 0]⟩
    have hs := (xorTable.soundness (size XorRow) env (varFromOffset (F := K) XorRow 0) r rfl
      trivial hc).1
    refine ⟨⟨r.pc, r.fp⟩, target, b, .xor r.oA r.oB r.oC, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · simp only [operationMessages, opcodeOperations, operationsOf, xorTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, r]
    · simp only [operationMessages, opcodeOperations, operationsOf, xorTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, target]
    · simp only [operationMessages, opcodeOperations, operationsOf, xorTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, b, r]
    · apply Vector.ext
      intro i hi
      rw [Vector.getElem_append]
      interval_cases i <;> simp [b, entry]
    · exact hs.exec_eq
  | mulNative =>
    let r := eval env (varFromOffset (F := K) MulRow 0)
    let target := eval env (mulTable.output (varFromOffset (F := K) MulRow 0) (size MulRow))
    let b : BytecodeMsg K := ⟨r.pc, r.rbc, Opcode.mulNative.code, #v[r.oA, r.oB, r.oC, 0, 0, 0, 0, 0, 0, 0]⟩
    have hs := (mulTable.soundness (size MulRow) env (varFromOffset (F := K) MulRow 0) r rfl
      trivial hc).1
    refine ⟨⟨r.pc, r.fp⟩, target, b, .mulNative r.oA r.oB r.oC, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · simp only [operationMessages, opcodeOperations, operationsOf, mulTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, r]
    · simp only [operationMessages, opcodeOperations, operationsOf, mulTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, target]
    · simp only [operationMessages, opcodeOperations, operationsOf, mulTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, b, r]
    · apply Vector.ext
      intro i hi
      rw [Vector.getElem_append]
      interval_cases i <;> simp [b, entry]
    · exact hs.exec_eq
  | setConstant =>
    let r := eval env (varFromOffset (F := K) SetRow 0)
    let target := eval env (setTable.output (varFromOffset (F := K) SetRow 0) (size SetRow))
    let b : BytecodeMsg K := ⟨r.pc, r.rbc, Opcode.setConstant.code, #v[r.o, r.k[0], r.k[1], r.k[2], 0, 0, 0, 0, 0, 0]⟩
    have hs := (setTable.soundness (size SetRow) env (varFromOffset (F := K) SetRow 0) r rfl
      trivial hc).1
    refine ⟨⟨r.pc, r.fp⟩, target, b, .setConstant r.o (E.ofLimbs r.k[0] r.k[1] r.k[2]), ?_, ?_, ?_, rfl, ?_, ?_⟩
    · simp only [operationMessages, opcodeOperations, operationsOf, setTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, r]
    · simp only [operationMessages, opcodeOperations, operationsOf, setTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, target]
    · simp only [operationMessages, opcodeOperations, operationsOf, setTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, b, r]
    · apply Vector.ext
      intro i hi
      rw [Vector.getElem_append]
      interval_cases i <;> simp [b, entry]
    · exact hs.exec_eq
  | deref =>
    let r := eval env (varFromOffset (F := K) DerefRow 0)
    let target := eval env (derefTable.output (varFromOffset (F := K) DerefRow 0) (size DerefRow))
    let b : BytecodeMsg K := ⟨r.pc, r.rbc, Opcode.deref.code, #v[r.o1, r.o2, r.o3, r.fpc, r.ffp, 0, 0, 0, 0, 0]⟩
    have hs := (derefTable.soundness (size DerefRow) env (varFromOffset (F := K) DerefRow 0) r rfl
      trivial hc).1
    obtain ⟨mode, bindings, hexec⟩ := hs
    refine ⟨⟨r.pc, r.fp⟩, target, b, .deref r.o1 r.o2 r.o3 mode, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · simp only [operationMessages, opcodeOperations, operationsOf, derefTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, r]
    · simp only [operationMessages, opcodeOperations, operationsOf, derefTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, target]
    · simp only [operationMessages, opcodeOperations, operationsOf, derefTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, b, r]
    · exact deref_row_entry r mode bindings.flags_eq
    · exact hexec
  | jump =>
    let r := eval env (varFromOffset (F := K) JumpRow 0)
    let target := eval env (jumpTable.output (varFromOffset (F := K) JumpRow 0) (size JumpRow))
    let b : BytecodeMsg K := ⟨r.pc, r.rbc, Opcode.jump.code, #v[r.oc, r.od, r.of, 0, 0, 0, 0, 0, 0, 0]⟩
    have hs := (jumpTable.soundness (size JumpRow) env (varFromOffset (F := K) JumpRow 0) r rfl
      trivial hc).1
    refine ⟨⟨r.pc, r.fp⟩, target, b, .jump r.oc r.od r.of, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · simp only [operationMessages, opcodeOperations, operationsOf, jumpTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, r]
    · simp only [operationMessages, opcodeOperations, operationsOf, jumpTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, target]
    · simp only [operationMessages, opcodeOperations, operationsOf, jumpTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, b, r]
    · apply Vector.ext
      intro i hi
      rw [Vector.getElem_append]
      interval_cases i <;> simp [b, entry]
    · exact hs.exec_eq
  | keccak =>
    let r := eval env (varFromOffset (F := K) KeccakRow 0)
    let target := eval env (keccakTable.output (varFromOffset (F := K) KeccakRow 0) (size KeccakRow))
    let b : BytecodeMsg K := ⟨r.pc, r.counts[26], Opcode.keccak.code, #v[r.om[0], r.om[1], r.om[2], r.om[3], r.otail, r.ob8, r.ocap, r.oout, r.oddIn, r.oddOut]⟩
    have hs := (keccakTable.soundness (size KeccakRow) env (varFromOffset (F := K) KeccakRow 0) r rfl
      (by simpa only [keccakTable, r, eval_varFromOffset_valueFromOffset] using hrel rfl) hc).1
    obtain ⟨oi, oo, hi, ho, _, hexec⟩ := hs
    refine ⟨⟨r.pc, r.fp⟩, target, b, .keccak (fun i ↦ r.om[i.val]) r.otail r.ob8 r.ocap r.oout oi oo, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · simp only [operationMessages, opcodeOperations, operationsOf, keccakTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, r]
    · simp only [operationMessages, opcodeOperations, operationsOf, keccakTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, target]
    · simp only [operationMessages, opcodeOperations, operationsOf, keccakTable,
        instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
        List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
        StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush, b, r]
    · exact keccak_entry r oi oo hi ho
    · exact hexec

end LeanVmSecurity.Arithmetization

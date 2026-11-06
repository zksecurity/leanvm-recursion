/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.RowMessages
public import LeanVmSecurity.Prover.MemoryRowHelpers

/-! Typed Keccak lookup messages and canonical input/output packing. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Keccak row evaluation preserves its typed scalar and vector components. -/
theorem keccak_eval_row (vars : Var KeccakRow K) (env : Environment K) :
    eval env vars = (⟨env vars.pc, env vars.fp, eval env vars.om,
      env vars.otail, env vars.ob8, env vars.ocap, env vars.oout,
      env vars.oddIn, env vars.oddOut, env vars.free,
      eval env vars.counts, eval env vars.input, eval env vars.middle,
      eval env vars.output⟩ : KeccakRow K) := by
  cases vars
  simp only [circuit_norm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Keccak's raw interactions enumerate its thirteen input and thirteen output cells. -/
theorem keccak_memory_messages_raw (vars : Var KeccakRow K) (env : Environment K) :
    operationMessages ((keccakTable.main vars).operations (size KeccakRow)) env MemPull .pull =
      (List.ofFn fun c : Fin 13 =>
        (⟨env (keccakInputAddress (fun n => Expression.const (gpow n)) vars c),
          env vars.counts[c.val], eval env (keccakCell vars.input vars.oddIn vars.free c)⟩ : MemMsg K)) ++
      (List.ofFn fun c : Fin 13 =>
        (⟨env (Expression.const (gpow c.val) * vars.fp * vars.oout),
          env vars.counts[c.val + 13], eval env (keccakCell vars.output vars.oddOut 0 c)⟩ : MemMsg K)) := by
  simp only [operationMessages, keccakTable, instructionStep, memRead, bytecodeRead, circuit_norm,
    List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
    StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.cons_append, List.nil_append,
    Fin.reduceSucc, Nat.reduceAdd, -ProvableStruct.structEvalProjectionExpr,
    -ProvableStruct.structEvalProjectionEvalProc, -ProvableStruct.structEvalProjectionProc]

/-- Polynomial cell packing commutes with expression evaluation. -/
theorem keccakCell_eval (env : Environment K) (lanes : Vector (Expression K) 25)
    (odd free : Expression K) (c : Fin 13) :
    eval env (keccakCell lanes odd free c) =
      keccakCell (eval env lanes) (env odd) (env free) c := by
  unfold keccakCell
  split_ifs <;> simp only [circuit_norm, ProvableType.eval_fields, Vector.getElem_map,
    -ProvableStruct.vectorMapEval, -ProvableStruct.vectorAtomLift, -ProvableStruct.vectorAtomLiftEval]
  all_goals split_ifs <;> rfl

/-- Keccak input-address arithmetic commutes with expression evaluation. -/
theorem keccakInputAddress_eval (vars : Var KeccakRow K) (env : Environment K) (c : Fin 13) :
    env (keccakInputAddress (fun n => Expression.const (gpow n)) vars c) =
      keccakInputAddress gpow (eval env vars) c := by
  rw [keccak_eval_row]
  unfold keccakInputAddress
  split_ifs <;> simp only [circuit_norm, ProvableType.eval_fields, Vector.getElem_map,
    -ProvableStruct.structEvalProjectionExpr, -ProvableStruct.structEvalProjectionEvalProc,
    -ProvableStruct.structEvalProjectionProc, -ProvableStruct.vectorMapEval,
    -ProvableStruct.vectorAtomLift, -ProvableStruct.vectorAtomLiftEval]

/-- Keccak's typed memory interactions enumerate thirteen inputs and thirteen outputs in order. -/
theorem keccak_memory_messages (vars : Var KeccakRow K) (env : Environment K) :
    operationMessages ((keccakTable.main vars).operations (size KeccakRow)) env MemPull .pull =
      (List.ofFn fun c : Fin 13 =>
        (⟨keccakInputAddress gpow (eval env vars) c, (eval env vars).counts[c.val],
          keccakCell (eval env vars).input (eval env vars).oddIn
            (eval env vars).free c⟩ : MemMsg K)) ++
      (List.ofFn fun c : Fin 13 =>
        (⟨gpow c.val * (eval env vars).fp * (eval env vars).oout,
          (eval env vars).counts[c.val + 13],
          keccakCell (eval env vars).output (eval env vars).oddOut 0 c⟩ : MemMsg K)) := by
  rw [keccak_memory_messages_raw]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext c
    rw [keccakInputAddress_eval, keccakCell_eval, keccak_eval_row]
    simp only [ProvableType.eval_fields, Vector.getElem_map]
  · apply congrArg List.ofFn
    funext c
    rw [keccakCell_eval, keccak_eval_row]
    simp only [circuit_norm, ProvableType.eval_fields, Vector.getElem_map,
      -ProvableStruct.structEvalProjectionExpr, -ProvableStruct.structEvalProjectionEvalProc,
      -ProvableStruct.structEvalProjectionProc, -ProvableStruct.vectorMapEval,
    -ProvableStruct.vectorAtomLift, -ProvableStruct.vectorAtomLiftEval]

/-- Canonical encoding makes Keccak's interactions the exact typed row messages. -/
theorem keccak_encoded_messages (r : KeccakRow K) (data : ProverData K) :
    operationMessages (opcodeOperations .keccak)
      (Environment.fromArray (toElements r).toArray data) MemPull .pull =
      (List.ofFn fun c : Fin 13 =>
        (⟨keccakInputAddress gpow r c, r.counts[c.val],
          keccakCell r.input r.oddIn r.free c⟩ : MemMsg K)) ++
      (List.ofFn fun c : Fin 13 =>
        (⟨gpow c.val * r.fp * r.oout, r.counts[c.val + 13],
          keccakCell r.output r.oddOut 0 c⟩ : MemMsg K)) := by
  have messages := keccak_memory_messages (varFromOffset (F := K) KeccakRow 0)
    (Environment.fromArray (toElements r).toArray data)
  simpa only [opcodeOperations, operationsOf, eval_varFromOffset_valueFromOffset,
    valueFromOffset_encoded] using messages

end LeanVmSecurity.Prover

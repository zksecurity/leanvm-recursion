/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.GkrTranscriptRefinement
public import LeanVmSecurity.Prover.Bus.BoundaryOpeningRefinement
public import LeanVmSecurity.Prover.Bus.TableTerminalRefinement
public import Mathlib.Tactic.Tauto
/-! Count-root acceptance and native bus paths in the retained protocol. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization LeanVmSecurity.Protocol
set_option backward.isDefEq.respectTransparency false
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- Every declared count column is the count of an actual row-local memory or bytecode pull. -/
theorem countColumn_nonzero {prog : Program} (w : Witness prog) (t : Fin 6) (row : Array K)
    (memory : ∀ m ∈ w.rowMessages (tableOpcode t) row MemPull .pull, m.count ≠ 0)
    (bytecode : ∀ m ∈ w.rowMessages (tableOpcode t) row BytecodePull .pull, m.count ≠ 0)
    (c : Nat) (member : c ∈ countColumns t) : row[c]?.getD 0 ≠ 0 := by
  fin_cases t
  all_goals first
    | (change ∀ m ∈ w.rowMessages .xor row MemPull .pull, m.count ≠ 0 at memory
       change ∀ m ∈ w.rowMessages .xor row BytecodePull .pull, m.count ≠ 0 at bytecode)
    | (change ∀ m ∈ w.rowMessages .mulNative row MemPull .pull, m.count ≠ 0 at memory
       change ∀ m ∈ w.rowMessages .mulNative row BytecodePull .pull, m.count ≠ 0 at bytecode)
    | (change ∀ m ∈ w.rowMessages .setConstant row MemPull .pull, m.count ≠ 0 at memory
       change ∀ m ∈ w.rowMessages .setConstant row BytecodePull .pull, m.count ≠ 0 at bytecode)
    | (change ∀ m ∈ w.rowMessages .deref row MemPull .pull, m.count ≠ 0 at memory
       change ∀ m ∈ w.rowMessages .deref row BytecodePull .pull, m.count ≠ 0 at bytecode)
    | (change ∀ m ∈ w.rowMessages .jump row MemPull .pull, m.count ≠ 0 at memory
       change ∀ m ∈ w.rowMessages .jump row BytecodePull .pull, m.count ≠ 0 at bytecode)
    | (change ∀ m ∈ w.rowMessages .keccak row MemPull .pull, m.count ≠ 0 at memory
       change ∀ m ∈ w.rowMessages .keccak row BytecodePull .pull, m.count ≠ 0 at bytecode)
  all_goals
    simp only [Witness.rowMessages, operationMessages, opcodeOperations, operationsOf,
      xorTable, mulTable, setTable, derefTable, jumpTable, keccakTable,
      instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
      List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
      StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      and_true, or_imp, forall_and, forall_eq] at memory bytecode
    simp only [Witness.environment, Environment.fromArray] at memory bytecode
    simp only [countColumns, Nat.reduceEqDiff, ↓reduceIte,
      or_true, or_false, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals first
    | (rcases member with rfl | rfl | rfl | rfl <;> tauto)
    | (obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
       have bound := List.mem_range.mp hi
       interval_cases i <;> tauto)

/-- Honest nonzero lookup messages make every executed read-count column nonzero. -/
theorem executedCount_nonzero {prog : Program} (w : Witness prog) (counts : w.CountsNonzero)
    (t : Fin 6) (row : Array K) (present : row ∈ w.rows (tableOpcode t))
    (c : Nat) (member : c ∈ countColumns t) : row[c]?.getD 0 ≠ 0 :=
  countColumn_nonzero w t row
    (fun m hm => counts.1 m (w.rowMessages_subset (tableOpcode t) present MemPull .pull hm))
    (fun m hm => counts.2 m (w.rowMessages_subset (tableOpcode t) present BytecodePull .pull hm)) c member

/-- Corrected count-source leaves are nonzero on executed and padding rows. -/
theorem countSource_nonzero {prog : Program} (w : Witness prog) (counts : w.CountsNonzero)
    (alpha : Fin 4 → E) (beta : E) (t : Fin 6) (c i : Nat)
    (member : c ∈ countColumns t) (bound : i < 2 ^ (Prover.witnessLayout w).height t) :
    Protocol.Bus.sourceLeaf (Prover.witnessLayout w) (Prover.logicalStack w)
      alpha beta (.count t c) i ≠ 0 := by
  by_cases executed : i < (w.rows (tableOpcode t)).length
  · have cell := executedCount_nonzero w counts t (w.rows (tableOpcode t))[i]
      (List.getElem_mem executed) c member
    have row : ((Prover.logicalStack w).rows t)[i]?.getD #[] =
        (w.rows (tableOpcode t))[i] := by
      change (w.rows (tableOpcode t) ++ _)[i]?.getD #[] = _
      rw [List.getElem?_append_left executed, List.getElem?_eq_getElem executed, Option.getD_some]
    simp only [Protocol.Bus.sourceLeaf, Protocol.Bus.form, row,
      show ¬ (Prover.witnessLayout w).executed t ≤ i by exact not_le.mpr executed,
      ↓reduceIte, add_zero]
    intro zero
    exact cell ((algebraMap K E).injective (zero.trans (map_zero _).symm))
  · rw [sourceLeaf_count_padding w alpha beta t c i member (by exact Nat.le_of_not_lt executed) bound]
    exact one_ne_zero

/-- Count-only source stacks contain nonzero leaves, including the implicit identity suffix. -/
theorem countLeaves_nonzero {prog : Program} (w : Witness prog) (counts : w.CountsNonzero)
    (alpha : Fin 4 → E) (beta : E) (i : Nat) :
    Protocol.Bus.leaves (Prover.witnessLayout w) alpha beta (Prover.logicalStack w) 2 i ≠ 0 := by
  have blocks (items : List Source) (valid : ∀ source ∈ items, source ∈ sources 2) (j : Nat) :
      Protocol.Bus.stackLeaves (Prover.witnessLayout w) (Prover.logicalStack w) alpha beta items j ≠ 0 := by
    induction items generalizing j with
    | nil => exact one_ne_zero
    | cons source items ih =>
      rw [Protocol.Bus.stackLeaves]
      split_ifs with inside
      · have present := valid source List.mem_cons_self
        change source ∈ (List.finRange 6).flatMap (fun t => (countColumns t).map (.count t)) at present
        obtain ⟨t, _, present⟩ := List.mem_flatMap.mp present
        obtain ⟨c, member, rfl⟩ := List.mem_map.mp present
        exact countSource_nonzero w counts alpha beta t c j member inside
      · exact ih (fun source member => valid source (List.mem_cons_of_mem _ member)) _
  exact blocks _ (fun source member => (List.mergeSort_perm _ _).mem_iff.mp member) i

/-- Every honest count-tree root passes the retained verifier's nonzero-root check. -/
theorem honestCountRoot_nonzero {prog : Program} (w : Witness prog) (counts : w.CountsNonzero)
    (alpha : Fin 4 → E) (beta : E) :
    (∏ i : Fin (2 ^ (Prover.witnessLayout w).busDepth prog),
      Protocol.Bus.leaves (Prover.witnessLayout w) alpha beta (Prover.logicalStack w) 2 i.val) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => countLeaves_nonzero w counts alpha beta i.val)

/-- The native bus root agrees with the product of the fixed logical witness leaves. -/
theorem prove_bus_root (prog : Program) (input : Input prog) (w : Witness prog)
    (refines : input.Refines w) (shape : WellShapedData w.data)
    (writer finalWriter : Writer) (bus : Result)
    (success : prove prog input writer = .ok (bus, finalWriter)) (side : Fin 3) :
    bus.gkr.roots[side].toField =
      ∏ i : Fin (2 ^ input.layout.busDepth prog),
        Protocol.Bus.leaves input.layout
          (fun k => (fingerprintAlpha writer).1.toArray[k.val]!.toField)
          (fingerprintAlpha writer).2.sample.1.toField (Prover.logicalStack w) side i.val := by
  obtain ⟨boundaryWriter, honest⟩ := prove_gkr_honest prog input w refines shape writer bus finalWriter success
  have roots := congrArg (fun pair : GkrResult × Writer => pair.1.roots[side].toField) honest
  simp only [honestProveGkr, Fin.getElem_fin, Vector.getElem_ofFn, BF64.WordExt3.toField_ofField,
    GrandProduct.level, Nat.sub_zero] at roots
  simpa only [Fin.getElem_fin, Nat.zero_mul, Nat.zero_add] using roots

/-- Nonzero honest lookup multiplicities discharge the actual announced count-root check. -/
theorem prove_bus_countRoot (prog : Program) (input : Input prog) (w : Witness prog)
    (refines : input.Refines w) (shape : WellShapedData w.data) (counts : w.CountsNonzero)
    (writer finalWriter : Writer) (bus : Result)
    (success : prove prog input writer = .ok (bus, finalWriter)) : bus.gkr.roots[2].toField ≠ 0 := by
  have root := prove_bus_root prog input w refines shape writer finalWriter bus success 2
  simp only [Fin.getElem_fin, Fin.val_two] at root
  rw [root, refines.layout]
  exact honestCountRoot_nonzero w counts _ _

/-- Fingerprint draws, announced roots, complete GKR messages and pooled boundary values follow one native transcript. -/
def BusPathFollows (prog : Program) (input : Input prog) (q : Stack prog) (writer : Writer) (bus : Result)
    (path : (Protocol.Bus.protocol prog input.layout).tree.ExecutionPath) (finalWriter : Writer) : Prop :=
  let boundary := Protocol.boundaryValue q input.layout (bus.gkr.point.toList.map BF64.WordExt3.toField)
  ∃ boundaryWriter collection,
    path.1 = ((fun k => (fingerprintAlpha writer).1.toArray[k.val]!.toField),
      (fingerprintAlpha writer).2.sample.1.toField) ∧
    path.2.1 = (bus.gkr.roots[0].toField, bus.gkr.roots[2].toField) ∧
    GkrProtocolFollow Protocol.Bus.terminalProtocol (GrandProduct.layers (input.layout.busDepth prog)) 0
      ((fingerprintAlpha writer).2.sample.2.writeAll #[bus.gkr.roots[0], bus.gkr.roots[2]])
      path.2.2 boundaryWriter ⟨boundary, PUnit.unit⟩ ∧
    logicalCollectSources prog input q (input.layout.busDepth prog)
      bus.gkr.point (equalityTable (fingerprintAlpha writer).1.toArray)
      (fingerprintAlpha writer).2.sample.1 boundaryWriter = .ok collection ∧
    finalWriter = collection.writer

/-- The actual native bus messages form a complete accepting retained protocol path. -/
theorem prove_bus_protocol_path (prog : Program) (input : Input prog) (w : Witness prog)
    (refines : input.Refines w) (caps : Caps w) (valid : w.TableConstraints) (counts : w.CountsNonzero)
    (writer finalWriter : Writer) (bus : Result)
    (success : prove prog input writer = .ok (bus, finalWriter)) :
    ∃ path : (Protocol.Bus.protocol prog input.layout).tree.ExecutionPath,
      BusPathFollows prog input (Prover.logicalStack w) writer bus path finalWriter ∧
      Protocol.Bus.outputClaim prog input.layout path = some (retainedBusOutput prog input w writer bus) ∧
      Protocol.Bus.Terminal input.layout (retainedBusOutput prog input w writer bus) (Prover.logicalStack w) := by
  have terminal := prove_retained_bus_terminal prog input w refines caps valid writer finalWriter bus success
  have nonzero := prove_bus_countRoot prog input w refines caps.memory_shape counts writer finalWriter bus success
  have pointSize := prove_point_size prog input writer bus finalWriter success
  have memoryBound : input.layout.memoryLog ≤ bus.gkr.point.size := by
    rw [pointSize]
    apply Protocol.Bus.sourceHeight_le_depth input.layout prog (.memory true) 0
    change Source.memory true ∈ ([Source.state true, .memory true, .bytecode true] ++ _)
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have codeBound : prog.logSize ≤ bus.gkr.point.size := by
    rw [pointSize]
    apply Protocol.Bus.sourceHeight_le_depth input.layout prog (.bytecode true) 0
    change Source.bytecode true ∈ ([Source.state true, .memory true, .bytecode true] ++ _)
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [prove] at success
  rw [fingerprintAlpha_loop] at success
  simp only [bind, Except.bind] at success
  split at success
  · cases success
  · rename_i gkrPair gkrProof
    split at success
    · cases success
    · rename_i collection collected
      simp only [pure, Except.pure] at success
      cases success
      let boundary := Protocol.boundaryValue (Prover.logicalStack w) input.layout
        (gkrPair.1.point.toList.map BF64.WordExt3.toField)
      rw [nativeBusDepth] at gkrProof
      obtain ⟨path, follows, parsed⟩ := proveGkr_transcript _ _ _ _ gkrPair.1 gkrProof
        Protocol.Bus.terminalProtocol ⟨boundary, PUnit.unit⟩
      have balanced := proveGkr_balanced _ _ _ _ gkrPair.1 gkrProof
      have common : (fun side : Fin 3 => gkrPair.1.roots[side].toField) =
          ![gkrPair.1.roots[0].toField, gkrPair.1.roots[0].toField, gkrPair.1.roots[2].toField] := by
        funext side
        fin_cases side
        · rfl
        · exact balanced.symm
        · rfl
      rw [common] at parsed
      rw [nativeBusDepth] at collected
      rw [collectSources_protocol prog input w refines caps.memory_shape _ _ memoryBound codeBound] at collected
      refine ⟨⟨((fun k => (fingerprintAlpha writer).1.toArray[k.val]!.toField),
        (fingerprintAlpha writer).2.sample.1.toField),
        (gkrPair.1.roots[0].toField, gkrPair.1.roots[2].toField), path⟩,
        ⟨gkrPair.2, collection, rfl, rfl, follows, collected, rfl⟩, ?_, terminal⟩
      simp only [Protocol.Bus.outputClaim]
      rw [show decide (gkrPair.1.roots[2].toField ≠ 0) = true from decide_eq_true nonzero, parsed]
      rfl

end
end LeanVmSecurity.Prover.Bus

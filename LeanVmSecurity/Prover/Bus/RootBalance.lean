/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.LeafAssemblyRefinement
/-! Natural-multiplicity witness balance implies equality of the native product roots. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Filtering identity factors preserves an ordered product. -/
theorem prod_filter_identity {α : Type} (xs : List α) (keep : α → Bool) (f : α → E)
    (neutral : ∀ x ∈ xs, keep x = false → f x = 1) :
    (xs.map f).prod = ((xs.filter keep).map f).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => neutral y (List.mem_cons_of_mem x hy))
    cases h : keep x <;> simp only [List.map_cons, List.prod_cons, List.filter_cons, h,
      Bool.false_eq_true, ↓reduceIte, tail]
    rw [neutral x List.mem_cons_self h, one_mul]

/-- A corrected honest source product consists exactly of its executed tuple factors. -/
theorem honestSource_product {prog : Semantics.Program} (w : Witness prog)
    (alpha : Fin 4 → E) (beta : E) (side : Fin 3) (notCount : side.val ≠ 2)
    (source : Source) (member : source ∈ sources side) :
    (∏ i : Fin (2 ^ source.height (Prover.witnessLayout w) prog),
      Protocol.Bus.sourceLeaf (Prover.witnessLayout w) (Prover.logicalStack w) alpha beta source i.val) =
      ((Protocol.Bus.sourceTuples (Prover.witnessLayout w) (Prover.logicalStack w) source).map
        (fun tuple => beta - Protocol.fingerprint alpha tuple)).prod := by
  have noCount : ∀ t c, source ≠ .count t c := by
    intro t c same
    subst source
    simp [sources, notCount] at member
  rw [← Protocol.Bus.prod_map_range]
  rw [prod_filter_identity _ (Protocol.Bus.executedEntry (Prover.witnessLayout w) source) _ (by
    intro i hi omitted
    have upper := List.mem_range.mp hi
    cases source with
    | state _ | memory _ | bytecode _ => cases omitted
    | count _ _ => exact False.elim (noCount _ _ rfl)
    | table t f =>
      exact sourceLeaf_table_padding w alpha beta t f (Protocol.Bus.source_valid side _ member) i
        (by simpa only [Protocol.Bus.executedEntry, decide_eq_false_iff_not, not_lt] using omitted) upper)]
  unfold Protocol.Bus.sourceTuples
  rw [List.map_map]
  simp only [Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i hi
  obtain ⟨upper, executed⟩ := List.mem_filter.mp hi
  have tuple := Protocol.Bus.sourceLeaf_tuple (Prover.witnessLayout w) (Prover.logicalStack w)
    alpha beta source ⟨i, List.mem_range.mp upper⟩ (by
      cases source <;> trivial)
  rw [tuple]
  cases source with
  | state _ | memory _ | bytecode _ => exact add_zero _
  | count _ _ => exact False.elim (noCount _ _ rfl)
  | table t _ =>
    have live : i < (Prover.witnessLayout w).executed t := by
      simpa only [Protocol.Bus.executedEntry, decide_eq_true_eq] using executed
    simp only [not_le.mpr live, ↓reduceIte, add_zero]

/-- Honest identity padding makes each leaf root the product of its emitted tuple factors. -/
theorem honestLeaves_product {prog : Semantics.Program} (w : Witness prog)
    (alpha : Fin 4 → E) (beta : E) (side : Fin 3) (notCount : side.val ≠ 2) :
    (∏ i : Fin (2 ^ (Prover.witnessLayout w).busDepth prog),
      Protocol.Bus.leaves (Prover.witnessLayout w) alpha beta (Prover.logicalStack w) side i.val) =
      ((Protocol.Bus.emittedTuples (Prover.witnessLayout w) (Prover.logicalStack w) side).map
        (fun tuple => beta - Protocol.fingerprint alpha tuple)).prod := by
  rw [Protocol.Bus.leaves_product_sources]
  simp only [Protocol.Bus.emittedTuples, List.map_flatMap]
  simp only [List.flatMap, List.prod_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro source member
  exact honestSource_product w alpha beta side notCount source member

/-- Full-width typed decoding preserves every raw message coordinate. -/
theorem interactionMessage_elements {M : TypeMap} [ProvableType M] (i : Interaction K)
    (width : i.msg.size = size M) : (toElements (interactionMessage (Message := M) i)).toArray = i.msg := by
  unfold interactionMessage
  rw [ProvableType.toElements_fromElements]
  apply Array.ext
  · simpa only [Vector.size_toArray] using width.symm
  · intro j hj hk
    simp only [Vector.toArray_ofFn, Array.getElem_ofFn, Array.getElem?_eq_getElem hk, Option.getD_some]

/-- Typed re-encoding preserves a named raw tuple with the correct arity. -/
theorem rawTuple_encode {prog : Semantics.Program} (q : Stack prog) (t : Fin 6)
    (f : AbstractInteraction K) (row : Array K) {M : TypeMap} [ProvableType M]
    (channel : Channel K M) (name : f.channel.name = channel.name) (arity : f.channel.arity = size M) :
    Protocol.Bus.rawTuple q t f row = busTuple channel.toRaw
      (toElements (interactionMessage (Message := M) (f.eval (q.execution.environment (tableOpcode t) row)))).toList := by
  have elements := interactionMessage_elements (M := M) (f.eval (q.execution.environment (tableOpcode t) row))
    (by simpa only [AbstractInteraction.eval, Vector.size_toArray] using arity)
  unfold Protocol.Bus.rawTuple
  rw [← elements, Vector.toList_toArray]
  apply Vector.ext
  intro j hj
  simp only [busTuple_getElem, channelSep, name, Channel.toRaw_name]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- Each named flush has exactly the tuple arity of its typed channel. -/
theorem flushes_arity (t : Fin 6) : ∀ f ∈ flushes t,
    (f.channel.name = StatePull.name ∨ f.channel.name = StatePush.name → f.channel.arity = size Semantics.Regs) ∧
    (f.channel.name = MemPull.name ∨ f.channel.name = MemPush.name → f.channel.arity = size MemMsg) ∧
    (f.channel.name = BytecodePull.name ∨ f.channel.name = BytecodePush.name → f.channel.arity = size BytecodeMsg) := by
  fin_cases t <;> decide +kernel

set_option maxHeartbeats 1600000 in
/-- Each row's tuple-factor product is the product of its three typed channel products. -/
theorem rowTuples_product {prog : Semantics.Program} (q : Stack prog) (t : Fin 6)
    (row : Array K) (push : Bool) (factor : Vector K 16 → E) :
    ((Protocol.Bus.rowTuples q t row push).map factor).prod =
      ((q.execution.rowMessages (tableOpcode t) row (if push then StatePush else StatePull)
        (if push then .push else .pull)).map (factor ∘ Protocol.Bus.encodeState)).prod *
      ((q.execution.rowMessages (tableOpcode t) row (if push then MemPush else MemPull)
        (if push then .push else .pull)).map (factor ∘ Protocol.Bus.encodeMemory)).prod *
      ((q.execution.rowMessages (tableOpcode t) row (if push then BytecodePush else BytecodePull)
        (if push then .push else .pull)).map (factor ∘ Protocol.Bus.encodeBytecode)).prod := by
  have loop (fs : List (AbstractInteraction K)) (members : ∀ f ∈ fs, f ∈ flushes t) :
      (((fs.filter fun f => f.direction == (if push then .push else .pull)).map
        (fun f => Protocol.Bus.rawTuple q t f row)).map factor).prod =
      (((fs.map (AbstractInteraction.eval (q.execution.environment (tableOpcode t) row))).filter
        (fun i => i.channel.name = (if push then StatePush else StatePull).name ∧ i.direction = (if push then .push else .pull))).map
          (fun i => factor (Protocol.Bus.encodeState (interactionMessage i)))).prod *
      (((fs.map (AbstractInteraction.eval (q.execution.environment (tableOpcode t) row))).filter
        (fun i => i.channel.name = (if push then MemPush else MemPull).name ∧ i.direction = (if push then .push else .pull))).map
          (fun i => factor (Protocol.Bus.encodeMemory (interactionMessage i)))).prod *
      (((fs.map (AbstractInteraction.eval (q.execution.environment (tableOpcode t) row))).filter
        (fun i => i.channel.name = (if push then BytecodePush else BytecodePull).name ∧ i.direction = (if push then .push else .pull))).map
          (fun i => factor (Protocol.Bus.encodeBytecode (interactionMessage i)))).prod := by
    induction fs with
    | nil => simp only [List.filter_nil, List.map_nil, List.prod_nil, one_mul]
    | cons f fs ih =>
      have rest := ih (fun g hg => members g (List.mem_cons_of_mem f hg))
      have named := Protocol.Bus.flushes_namedDirection t f (members f List.mem_cons_self)
      have arities := flushes_arity t f (members f List.mem_cons_self)
      have state (name : f.channel.name = StatePull.name ∨ f.channel.name = StatePush.name) :
          Protocol.Bus.rawTuple q t f row = Protocol.Bus.encodeState
            (interactionMessage (f.eval (q.execution.environment (tableOpcode t) row))) := by
        rcases name with name | name
        · exact rawTuple_encode q t f row StatePull name (arities.1 (Or.inl name))
        · exact rawTuple_encode q t f row StatePush name (arities.1 (Or.inr name))
      have memory (name : f.channel.name = MemPull.name ∨ f.channel.name = MemPush.name) :
          Protocol.Bus.rawTuple q t f row = Protocol.Bus.encodeMemory
            (interactionMessage (f.eval (q.execution.environment (tableOpcode t) row))) := by
        rcases name with name | name
        · exact rawTuple_encode q t f row MemPull name (arities.2.1 (Or.inl name))
        · exact rawTuple_encode q t f row MemPush name (arities.2.1 (Or.inr name))
      have bytecode (name : f.channel.name = BytecodePull.name ∨ f.channel.name = BytecodePush.name) :
          Protocol.Bus.rawTuple q t f row = Protocol.Bus.encodeBytecode
            (interactionMessage (f.eval (q.execution.environment (tableOpcode t) row))) := by
        rcases name with name | name
        · exact rawTuple_encode q t f row BytecodePull name (arities.2.2 (Or.inl name))
        · exact rawTuple_encode q t f row BytecodePush name (arities.2.2 (Or.inr name))
      rcases named with ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩
      all_goals
        have encoded := (by first | exact state (Or.inl hn) | exact state (Or.inr hn) |
          exact memory (Or.inl hn) | exact memory (Or.inr hn) |
          exact bytecode (Or.inl hn) | exact bytecode (Or.inr hn))
        cases push <;>
          simp only [List.filter_cons, List.map_cons, apply_ite, List.prod_cons,
            AbstractInteraction.eval_channel, AbstractInteraction.eval_direction, hn, hd,
            StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
            String.reduceEq, reduceCtorEq, and_true, and_false, decide_true, decide_false,
            Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
        all_goals
          simp only [Bool.false_eq_true, ↓reduceIte, StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush] at rest
          try rw [encoded]
          rw [rest]
          ac_rfl
  simpa only [Protocol.Bus.rowTuples, Witness.rowMessages, operationMessages, Operations.interactionValues, flushes, List.map_map, Function.comp_def] using
    loop (flushes t) (fun _ h => h)

/-- Products commute with flattening a mapped list of source blocks. -/
theorem prod_flatMap_map {α β : Type} (items : List α) (block : α → List β) (factor : β → E) :
    ((items.flatMap block).map factor).prod =
      (items.map fun item => ((block item).map factor).prod).prod := by
  simp only [List.map_flatMap]
  simp only [List.flatMap, List.prod_flatten, List.map_map, Function.comp_def]

/-- All table factors split into the same three typed channel products as the semantic bus. -/
theorem tableTuples_product {prog : Semantics.Program} (q : Stack prog) (push : Bool)
    (factor : Vector K 16 → E) :
    ((Protocol.Bus.tableTuples q push).map factor).prod =
      ((q.execution.messages (if push then StatePush else StatePull) (if push then .push else .pull)).map
        (factor ∘ Protocol.Bus.encodeState)).prod *
      ((q.execution.messages (if push then MemPush else MemPull) (if push then .push else .pull)).map
        (factor ∘ Protocol.Bus.encodeMemory)).prod *
      ((q.execution.messages (if push then BytecodePush else BytecodePull) (if push then .push else .pull)).map
        (factor ∘ Protocol.Bus.encodeBytecode)).prod := by
  simp only [Protocol.Bus.tableTuples, Witness.messages_eq_flatMap, Protocol.Bus.opcodes_tableOpcode,
    List.flatMap_map, prod_flatMap_map]
  simp_rw [rowTuples_product, List.prod_map_mul]

/-- Rearrange the six pull-channel product factors. -/
private theorem pull_product_order (a b c d e f : E) :
    a * b * c * (d * e * f) = a * d * (e * b) * (f * c) := by ac_rfl

/-- Rearrange the six push-channel product factors. -/
private theorem push_product_order (a b c d e f : E) :
    a * b * c * (d * e * f) = a * d * (b * e) * (c * f) := by ac_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- Boundary and row factors together are exactly the semantic bus's three channel products. -/
theorem emittedTuples_product {prog : Semantics.Program} (q : Stack prog) (layout : Layout)
    (fits : q.Fits layout) (push : Bool) (factor : Vector K 16 → E) :
    ((Protocol.Bus.emittedTuples layout q (if push then 0 else 1)).map factor).prod =
      (((if push then q.execution.bus.state.pushes else q.execution.bus.state.pulls).map
        (factor ∘ Protocol.Bus.encodeState)).prod *
      ((if push then q.execution.bus.memory.pushes else q.execution.bus.memory.pulls).map
        (factor ∘ Protocol.Bus.encodeMemory)).prod *
      ((if push then q.execution.bus.bytecode.pushes else q.execution.bus.bytecode.pulls).map
        (factor ∘ Protocol.Bus.encodeBytecode)).prod) := by
  rw [((Protocol.Bus.emittedTuples_perm layout q fits push).map factor).prod_eq,
    List.map_append, List.prod_append, Protocol.Bus.boundaryTuples_eq layout q fits,
    tableTuples_product]
  cases push <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Witness.bus, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.map_map, Function.comp_def,
      Protocol.Bus.memoryBoundary, Protocol.Bus.bytecodeBoundary]
  case false => exact pull_product_order _ _ _ _ _ _
  case true => exact push_product_order _ _ _ _ _ _

/-- Natural-multiplicity bus balance forces equal honest leaf roots at every fingerprint draw. -/
theorem honestRoots_balanced {prog : Semantics.Program} (w : Witness prog) (caps : Caps w)
    (constraints : w.TableConstraints) (balanced : w.bus.Balanced) (alpha : Fin 4 → E) (beta : E) :
    (∏ i : Fin (2 ^ (Prover.witnessLayout w).busDepth prog),
      Protocol.Bus.leaves (Prover.witnessLayout w) alpha beta (Prover.logicalStack w) 0 i.val) =
      ∏ i : Fin (2 ^ (Prover.witnessLayout w).busDepth prog),
        Protocol.Bus.leaves (Prover.witnessLayout w) alpha beta (Prover.logicalStack w) 1 i.val := by
  rw [honestLeaves_product w alpha beta 0 (by decide), honestLeaves_product w alpha beta 1 (by decide)]
  let factor : Vector K 16 → E := fun tuple => beta - Protocol.fingerprint alpha tuple
  have fits := logicalStack_fits w caps constraints
  change ((Protocol.Bus.emittedTuples (Prover.witnessLayout w) (Prover.logicalStack w) 0).map factor).prod =
    ((Protocol.Bus.emittedTuples (Prover.witnessLayout w) (Prover.logicalStack w) 1).map factor).prod
  have pushes := emittedTuples_product (Prover.logicalStack w) _ fits true factor
  have pulls := emittedTuples_product (Prover.logicalStack w) _ fits false factor
  simp only [Bool.false_eq_true, ↓reduceIte] at pushes pulls
  rw [pushes, pulls]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) ((balanced.1.map (factor ∘ Protocol.Bus.encodeState)).prod_eq)
      ((balanced.2.1.map (factor ∘ Protocol.Bus.encodeMemory)).prod_eq))
    ((balanced.2.2.map (factor ∘ Protocol.Bus.encodeBytecode)).prod_eq)

end
end LeanVmSecurity.Prover.Bus

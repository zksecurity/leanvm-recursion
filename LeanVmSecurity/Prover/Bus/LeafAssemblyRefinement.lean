/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.LeafRefinement
public import LeanVmSecurity.Prover.Bus.OpeningRefinement
public import LeanVmSecurity.Prover.Bus.SourceFormRefinement
public import LeanVmSecurity.Prover.Bus.LayerMessageRefinement
/-! Exact source-block assembly and complete native GKR refinement on the retained logical witness. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section
/-- A logical padding position reads the honest padding row on every column. -/
theorem logicalStack_padding {prog : Semantics.Program} (w : Witness prog) (t : Fin 6) (i c : Nat)
    (lower : (Prover.witnessLayout w).executed t ≤ i)
    (upper : i < 2 ^ (Prover.witnessLayout w).height t) :
    (((Prover.logicalStack w).rows t)[i]?.getD #[])[c]?.getD 0 =
      (Prover.paddingRow (tableOpcode t))[c]?.getD 0 := by
  change ((w.rows (tableOpcode t) ++ List.replicate
    (2 ^ (Prover.witnessLayout w).height t - (w.rows (tableOpcode t)).length)
      (Prover.paddingRow (tableOpcode t)))[i]?.getD #[])[c]?.getD 0 = _
  change (w.rows (tableOpcode t)).length ≤ i at lower
  rw [List.getElem?_append_right lower]
  rw [List.getElem?_replicate_of_lt (by omega), Option.getD_some]

/-- Corrected retained table fingerprints are identity leaves at every honest padding position. -/
theorem sourceLeaf_table_padding {prog : Semantics.Program} (w : Witness prog)
    (alpha : Fin 4 → E) (beta : E) (t : Fin 6) (f : AbstractInteraction K)
    (flush : f ∈ flushes t) (i : Nat)
    (lower : (Prover.witnessLayout w).executed t ≤ i)
    (upper : i < 2 ^ (Prover.witnessLayout w).height t) :
    Protocol.Bus.sourceLeaf (Prover.witnessLayout w) (Prover.logicalStack w)
      alpha beta (.table t f) i = 1 := by
  have form := tableSourceForm_congr alpha beta t f flush
    (fun c => ofK ((((Prover.logicalStack w).rows t)[i]?.getD #[])[c]?.getD 0))
    (Protocol.paddingRow t) (fun c used => by
      rw [logicalStack_padding w t i c lower upper]
      exact paddingRow_used t c used)
  simp only [Protocol.Bus.sourceLeaf, form, lower, ↓reduceIte]
  ring

/-- Corrected retained count values are identity leaves at every honest padding position. -/
theorem sourceLeaf_count_padding {prog : Semantics.Program} (w : Witness prog)
    (alpha : Fin 4 → E) (beta : E) (t : Fin 6) (c i : Nat)
    (count : c ∈ countColumns t)
    (lower : (Prover.witnessLayout w).executed t ≤ i)
    (upper : i < 2 ^ (Prover.witnessLayout w).height t) :
    Protocol.Bus.sourceLeaf (Prover.witnessLayout w) (Prover.logicalStack w)
      alpha beta (.count t c) i = 1 := by
  simp only [Protocol.Bus.sourceLeaf, Protocol.Bus.form, lower, ↓reduceIte]
  rw [logicalStack_padding w t i c lower upper,
    paddingRow_used t c (Protocol.Bus.countColumn_transmitted t c count)]
  ring

/-- Shared preparation and count-side specialization preserve each original table fingerprint. -/
theorem preparedSourceForm_refines (alpha : Vector Scalar 4) (beta : Scalar) (side : Fin 3)
    (source : Source) (member : source ∈ sources side) (row : Nat → BF64.Word) (count : Nat) :
    (evalPreparedBase
      ((normalize (sourceForm
        (if side.val = 2 then #[one] ++ Array.replicate 15 zero else equalityTable alpha.toArray)
        (if side.val = 2 then zero else beta) source)).map (prepareBaseTerm count)) row).toField =
      Protocol.Bus.form (fun k => alpha.toArray[k.val]!.toField) beta.toField source
        (fun c => ofK (row c).toField) := by
  rw [evalPreparedBase_eq, evalBase_refines, normalize_refines, sideSourceForm_refines alpha beta side source member]
  rfl

/-- The exact native block materialized for one source before aligned stacking. -/
def nativeSourceBlock (prog : Semantics.Program) (input : Input prog) (weights : Array Scalar)
    (beta : Scalar) (source : Source) : Array Scalar :=
  let sparse := match source with
    | .table _ _ | .count _ _ => normalize (sourceForm weights beta source)
    | _ => fingerprintForm weights beta (boundaryTuple prog input source 0).size
  let form := sparse.map (prepareBaseTerm (2 ^ source.height input.layout prog))
  Array.ofFn fun i : Fin (2 ^ source.height input.layout prog) =>
    match source with
    | .table t _ | .count t _ =>
      if i.val < input.layout.executed t then evalPreparedBase form (fun c => (input.rows[t][i.val]!)[c]!)
      else one
    | _ => evalPreparedBase form (fun c => (boundaryTuple prog input source i.val)[c]!)

/-- Native source blocks have exactly their announced dyadic heights. -/
theorem nativeSourceBlock_size (prog : Semantics.Program) (input : Input prog)
    (weights : Array Scalar) (beta : Scalar) (source : Source) :
    (nativeSourceBlock prog input weights beta source).size = 2 ^ source.height input.layout prog :=
  Array.size_ofFn

/-- The native leaf builder concatenates its exact blocks in the retained stable source order. -/
theorem buildLeaves_blocks (prog : Semantics.Program) (input : Input prog)
    (weights : Array Scalar) (beta : Scalar) (side : Fin 3) :
    buildLeaves prog input weights beta side =
      (sortedSources input.layout prog side).foldl
        (fun leaves source => leaves ++ nativeSourceBlock prog input weights beta source) #[] := by
  simp only [buildLeaves, nativeSourceBlock, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  congr 1

/-- Every executed or padding table-source block value is its retained corrected fingerprint. -/
theorem nativeSourceBlock_table (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (alpha : Vector Scalar 4) (beta : Scalar)
    (side : Fin 3) (t : Fin 6) (f : AbstractInteraction K) (member : Source.table t f ∈ sources side)
    (i : Fin (2 ^ input.layout.height t)) :
    ((nativeSourceBlock prog input
      (if side.val = 2 then #[one] ++ Array.replicate 15 zero else equalityTable alpha.toArray)
      (if side.val = 2 then zero else beta) (.table t f))[i.val]!).toField =
      Protocol.Bus.sourceLeaf input.layout (Prover.logicalStack w)
        (fun k => alpha.toArray[k.val]!.toField) beta.toField (.table t f) i.val := by
  rw [getElem!_pos _ i.val (by rw [nativeSourceBlock_size]; exact i.isLt)]
  simp only [nativeSourceBlock, Array.getElem_ofFn, Source.height]
  by_cases executed : i.val < input.layout.executed t
  · simp only [executed, ↓reduceIte, preparedSourceForm_refines alpha beta side (.table t f) member]
    simp only [Protocol.Bus.sourceLeaf, show ¬ input.layout.executed t ≤ i.val by omega, ↓reduceIte, add_zero]
    apply congrArg (Protocol.Bus.form (fun k => alpha.toArray[k.val]!.toField) beta.toField (.table t f))
    funext c
    rw [refines.rowColumn input w t i.val c]
  · simp only [executed, ↓reduceIte, one_toField]
    symm
    simpa only [← refines.layout] using sourceLeaf_table_padding w _ beta.toField t f (Protocol.Bus.source_valid side _ member) i.val
      (by simpa only [← refines.layout] using Nat.le_of_not_lt executed)
      (by simpa only [← refines.layout] using i.isLt)

/-- Every executed or padding count-source block value is its retained corrected count. -/
theorem nativeSourceBlock_count (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (alpha : Vector Scalar 4) (beta : Scalar)
    (side : Fin 3) (t : Fin 6) (c : Nat) (member : Source.count t c ∈ sources side)
    (i : Fin (2 ^ input.layout.height t)) :
    ((nativeSourceBlock prog input
      (if side.val = 2 then #[one] ++ Array.replicate 15 zero else equalityTable alpha.toArray)
      (if side.val = 2 then zero else beta) (.count t c))[i.val]!).toField =
      Protocol.Bus.sourceLeaf input.layout (Prover.logicalStack w)
        (fun k => alpha.toArray[k.val]!.toField) beta.toField (.count t c) i.val := by
  rw [getElem!_pos _ i.val (by rw [nativeSourceBlock_size]; exact i.isLt)]
  simp only [nativeSourceBlock, Array.getElem_ofFn, Source.height]
  by_cases executed : i.val < input.layout.executed t
  · simp only [executed, ↓reduceIte, preparedSourceForm_refines alpha beta side (.count t c) member]
    simp only [Protocol.Bus.sourceLeaf, show ¬ input.layout.executed t ≤ i.val by omega, ↓reduceIte, add_zero]
    apply congrArg (Protocol.Bus.form (fun k => alpha.toArray[k.val]!.toField) beta.toField (.count t c))
    funext c
    rw [refines.rowColumn input w t i.val c]
  · simp only [executed, ↓reduceIte, one_toField]
    symm
    simpa only [← refines.layout] using sourceLeaf_count_padding w _ beta.toField t c i.val
      (Protocol.Bus.source_count_valid side t c member)
      (by simpa only [← refines.layout] using Nat.le_of_not_lt executed)
      (by simpa only [← refines.layout] using i.isLt)


/-- A native tuple fingerprint includes exactly its nonzero padded coordinates in the protocol basis. -/
theorem fingerprint_refines (alpha : Vector Scalar 4) (beta : Scalar) (tuple : Array BF64.Word)
    (width : tuple.size ≤ 16) :
    (fingerprint (equalityTable alpha.toArray) beta tuple).toField = beta.toField -
      fingerprintE (fun k => alpha.toArray[k.val]!.toField) (fun i => ofK tuple[i.val]!.toField) := by
  let weights := equalityTable alpha.toArray
  let term := fun (i : Nat) => weights[i]!.toField * ofK tuple[i]!.toField
  have fold (indices : List Nat) (start : Scalar) :
      (indices.foldl (fun acc i => add acc (BF64.WordExt3.mulScalar weights[i]! tuple[i]!)) start).toField =
        start.toField + (indices.map term).sum := by
    induction indices generalizing start with
    | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
    | cons i rest ih =>
      simp only [List.foldl_cons, ih, add_toField, BF64.WordExt3.toField_mulScalar,
        Algebra.smul_def, List.map_cons, List.sum_cons, term, CompPoly.Extension.Ext.algebraMap_eq_ofBase, ofK]
      ring
  have rangeSum (n : Nat) : ((List.range n).map term).sum = ∑ i ∈ Finset.range n, term i := by
    induction n with
    | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Finset.range_zero, Finset.sum_empty]
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have extended : (∑ i ∈ Finset.range tuple.size, term i) = ∑ i ∈ Finset.range 16, term i := by
    apply Finset.sum_subset (Finset.range_mono width)
    intro i inside outside
    have padded : ¬ i < tuple.size := fun h => outside (Finset.mem_range.mpr h)
    have empty : tuple[i]! = (⟨0⟩ : BF64.Word) := by
      rw [getElem!_def, Array.getElem?_eq_none (Nat.le_of_not_lt padded)]
      rfl
    simp only [term, empty, show ofK (BF64.Word.mk 0).toField = (0 : E) from rfl, mul_zero]
  simp only [fingerprint, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, ← List.range_eq_range']
  rw [fold, rangeSum, extended, ← Fin.sum_univ_eq_sum_range]
  rw [CharTwo.sub_eq_add]
  apply congrArg (fun v : E => beta.toField + v)
  unfold fingerprintE
  apply Finset.sum_congr rfl
  intro i _
  have weight := equalityTable_refines alpha.toArray i.val
    (by simpa only [Vector.size_toArray, Nat.reducePow] using i.isLt)
  have exactWeight : weights[i.val]!.toField = ∏ k : Fin 4,
      eqFactor alpha.toArray[k.val]!.toField (bit i.val k.val) :=
    weight.trans (Fintype.prod_equiv (finCongr alpha.size_toArray) _ _ (fun _ => rfl))
  simp only [term, exactWeight]
  exact mul_comm _ _


/-- Honest native memory has exactly the logical image's complete row count. -/
theorem Input.Refines.memorySize {prog : Semantics.Program} (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data) :
    input.memory.size = 2 ^ input.layout.memoryLog := by
  have size := congrArg Array.size refines.memory
  simpa only [Array.size_map, shape.memRows_size, refines.layout, Prover.witnessLayout] using size

/-- Every native memory cell has the exact logical image interpretation. -/
theorem Input.Refines.memoryCell {prog : Semantics.Program} (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (i : Nat) (bound : i < 2 ^ input.layout.memoryLog) :
    input.memory[i]!.toField = (imageOf w.data).2
      ⟨i % 2 ^ (imageOf w.data).1, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  have inside : i < input.memory.size := by rw [refines.memorySize input w shape]; exact bound
  have logical : i < 2 ^ (imageOf w.data).1 := by
    simpa only [refines.layout, Prover.witnessLayout] using bound
  have mapped := congrArg (fun rows : Array (Vector K 3) => rows[i]!) refines.memory
  rw [getElem!_pos (input.memory.map fun a => limbs a.toField) i
    (by simpa only [Array.size_map] using inside), Array.getElem_map,
    ← getElem!_pos input.memory i inside] at mapped
  have same : (memRows w.data)[i]'(by rw [shape.memRows_size]; exact logical) = limbs input.memory[i]!.toField := by
    rw [← getElem!_pos (memRows w.data) i (by rw [shape.memRows_size]; exact logical)]
    exact mapped.symm
  have image := imageOf_apply shape ⟨i, logical⟩ same
  rw [show (⟨i % 2 ^ (imageOf w.data).1, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin _) =
    ⟨i, logical⟩ from Fin.ext (Nat.mod_eq_of_lt logical), image]
  simpa only [limbs, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, Fin.getElem_fin] using (ofLimbs_limb input.memory[i]!.toField).symm

/-- Native memory multiplicity powers are the retained boundary column at every logical cell. -/
theorem Input.Refines.memoryFinalCell {prog : Semantics.Program} (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (i : Nat) (bound : i < 2 ^ input.layout.memoryLog) :
    input.memoryFinalize[i]!.toField = w.memoryFinalize
      ⟨i % 2 ^ (imageOf w.data).1, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  have logical : i < 2 ^ (imageOf w.data).1 := by
    simpa only [refines.layout, Prover.witnessLayout] using bound
  have size := congrArg Array.size refines.memoryFinalize
  simp only [Array.size_map, Prover.pieceWords, Array.size_ofFn] at size
  have inside : i < input.memoryFinalize.size := by rw [size]; exact logical
  have mapped := congrArg (fun rows : Array K => rows[i]!) refines.memoryFinalize
  rw [getElem!_pos (input.memoryFinalize.map BF64.Word.toField) i
    (by simpa only [Array.size_map] using inside), Array.getElem_map,
    ← getElem!_pos input.memoryFinalize i inside] at mapped
  rw [mapped]
  simp only [Prover.pieceWords]
  rw [getElem!_pos (Array.ofFn w.memoryFinalize) i (by rw [Array.size_ofFn]; exact logical), Array.getElem_ofFn]
  apply congrArg w.memoryFinalize
  exact Fin.ext (Nat.mod_eq_of_lt logical).symm

/-- Native bytecode multiplicity powers are the retained boundary column at every public entry. -/
theorem Input.Refines.bytecodeFinalCell {prog : Semantics.Program} (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (i : Nat) (bound : i < 2 ^ prog.logSize) :
    input.bytecodeFinalize[i]!.toField = w.bytecodeFinalize
      ⟨i % 2 ^ prog.logSize, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  have size := congrArg Array.size refines.bytecodeFinalize
  simp only [Array.size_map, Prover.pieceWords, Array.size_ofFn] at size
  have inside : i < input.bytecodeFinalize.size := by rw [size]; exact bound
  have mapped := congrArg (fun rows : Array K => rows[i]!) refines.bytecodeFinalize
  rw [getElem!_pos (input.bytecodeFinalize.map BF64.Word.toField) i
    (by simpa only [Array.size_map] using inside), Array.getElem_map,
    ← getElem!_pos input.bytecodeFinalize i inside] at mapped
  rw [mapped]
  simp only [Prover.pieceWords]
  rw [getElem!_pos (Array.ofFn w.bytecodeFinalize) i (by rw [Array.size_ofFn]; exact bound), Array.getElem_ofFn]
  apply congrArg w.bytecodeFinalize
  exact Fin.ext (Nat.mod_eq_of_lt bound).symm


/-- Boundary tuples never belong to the separate count-product side. -/
theorem boundarySource_side (side : Fin 3) (source : Source)
    (boundary : match source with | .table _ _ | .count _ _ => False | _ => True)
    (member : source ∈ sources side) : side.val ≠ 2 := by
  intro countSide
  simp only [sources, countSide, ↓reduceIte] at member
  obtain ⟨t, _, entries⟩ := List.mem_flatMap.mp member
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp entries
  exact boundary

/-- Every native boundary tuple fits the protocol's sixteen-coordinate fingerprint domain. -/
theorem boundaryTuple_width (prog : Semantics.Program) (input : Input prog) (source : Source) (i : Nat) :
    (boundaryTuple prog input source i).size ≤ 16 := by
  cases source <;> simp only [boundaryTuple, Array.size_append, Array.size_map,
    Vector.size_toArray, List.size_toArray, List.length_cons, List.length_nil] <;> decide

/-- Native initial and final state tuples have exactly the retained bus coordinates. -/
theorem boundaryTuple_state (prog : Semantics.Program) (input : Input prog) (w : Witness prog)
    (push : Bool) (i : Nat) (j : Fin 16) :
    ((boundaryTuple prog input (.state push) i)[j.val]!).toField =
      (Protocol.Bus.sourceTuple (Prover.logicalStack w) (.state push) i)[j] := by
  fin_cases j <;> cases push <;>
    simp [boundaryTuple, Protocol.Bus.sourceTuple, busTuple_getElem,
      channelSep, StatePull, Channel.toRaw, List.getD, BF64.Word.toField_ofField] <;> rfl


/-- Native memory boundary tuples agree in every retained coordinate, including separators and multiplicities. -/
theorem boundaryTuple_memory (prog : Semantics.Program) (input : Input prog) (w : Witness prog)
    (refines : input.Refines w) (shape : WellShapedData w.data)
    (push : Bool) (i : Fin (2 ^ input.layout.memoryLog)) (j : Fin 16) :
    ((boundaryTuple prog input (.memory push) i.val)[j.val]!).toField =
      (Protocol.Bus.sourceTuple (Prover.logicalStack w) (.memory push) i.val)[j] := by
  have index := refines.indices i.val (by
    rw [refines.indices_size, refines.memorySize input w shape]
    exact lt_of_lt_of_le i.isLt (Nat.le_max_left _ _))
  have cell := refines.memoryCell input w shape i.val i.isLt
  have finalCell := refines.memoryFinalCell input w i.val i.isLt
  have limb0 := congrArg (fun value : E => value.limb 0) cell
  have limb1 := congrArg (fun value : E => value.limb 1) cell
  have limb2 := congrArg (fun value : E => value.limb 2) cell
  change (input.memory[i.val]!).c0.toField = _ at limb0
  change (input.memory[i.val]!).c1.toField = _ at limb1
  change (input.memory[i.val]!).c2.toField = _ at limb2
  fin_cases j <;> cases push <;>
    simp [boundaryTuple, Protocol.Bus.sourceTuple, Prover.logicalStack, busTuple_getElem,
      channelSep, MemPull, Channel.toRaw, List.getD, index, finalCell, limb0, limb1, limb2] <;> rfl

/-- Native bytecode boundary tuples agree in every retained coordinate of the public instruction. -/
theorem boundaryTuple_bytecode (prog : Semantics.Program) (input : Input prog) (w : Witness prog)
    (refines : input.Refines w) (push : Bool) (i : Fin (2 ^ prog.logSize)) (j : Fin 16) :
    ((boundaryTuple prog input (.bytecode push) i.val)[j.val]!).toField =
      (Protocol.Bus.sourceTuple (Prover.logicalStack w) (.bytecode push) i.val)[j] := by
  have index := refines.indices i.val (by
    rw [refines.indices_size]
    exact lt_of_lt_of_le i.isLt (Nat.le_max_right _ _))
  have finalCell := refines.bytecodeFinalCell input w i.val i.isLt
  fin_cases j <;> cases push <;>
    simp [boundaryTuple, Protocol.Bus.sourceTuple, Prover.logicalStack, busTuple_getElem,
      channelSep, BytecodePull, Channel.toRaw, List.getD, index, finalCell, BF64.Word.toField_ofField] <;> rfl


/-- Native boundary tuples have exactly the fixed tuple committed by the retained bus protocol. -/
theorem boundaryTuple_protocol (prog : Semantics.Program) (input : Input prog) (w : Witness prog)
    (refines : input.Refines w) (shape : WellShapedData w.data) (source : Source)
    (boundary : match source with | .table _ _ | .count _ _ => False | _ => True)
    (i : Fin (2 ^ source.height input.layout prog)) (j : Fin 16) :
    ((boundaryTuple prog input source i.val)[j.val]!).toField =
      (Protocol.Bus.sourceTuple (Prover.logicalStack w) source i.val)[j] := by
  cases source with
  | state push => exact boundaryTuple_state prog input w push i.val j
  | memory push => exact boundaryTuple_memory prog input w refines shape push i j
  | bytecode push => exact boundaryTuple_bytecode prog input w refines push i j
  | table _ _ | count _ _ => exact boundary.elim

/-- A native boundary block evaluates its complete fixed-width tuple with the shared prepared maps. -/
theorem nativeSourceBlock_boundary_value (prog : Semantics.Program) (input : Input prog)
    (weights : Array Scalar) (beta : Scalar) (source : Source)
    (boundary : match source with | .table _ _ | .count _ _ => False | _ => True)
    (i : Fin (2 ^ source.height input.layout prog)) :
    (nativeSourceBlock prog input weights beta source)[i.val]! =
      fingerprint weights beta (boundaryTuple prog input source i.val) := by
  rw [getElem!_pos _ i.val (by rw [nativeSourceBlock_size]; exact i.isLt)]
  cases source with
  | state push | memory push | bytecode push =>
    simp only [nativeSourceBlock, Array.getElem_ofFn, preparedBoundary_eq]
  | table _ _ | count _ _ => exact boundary.elim

/-- Every retained boundary-source leaf is its fixed tuple fingerprint with no table-padding correction. -/
theorem boundarySource_leaf_tuple {prog : Semantics.Program} (layout : Layout) (q : Stack prog)
    (alpha : Fin 4 → E) (beta : E) (source : Source)
    (boundary : match source with | .table _ _ | .count _ _ => False | _ => True)
    (i : Nat) (bound : i < 2 ^ source.height layout prog) :
    Protocol.Bus.sourceLeaf layout q alpha beta source i =
      beta - Protocol.fingerprint alpha (Protocol.Bus.sourceTuple q source i) := by
  cases source with
  | state push => simpa only [add_zero] using Protocol.Bus.sourceLeaf_tuple layout q alpha beta (.state push) ⟨i, bound⟩ trivial
  | memory push => simpa only [add_zero] using Protocol.Bus.sourceLeaf_tuple layout q alpha beta (.memory push) ⟨i, bound⟩ trivial
  | bytecode push => simpa only [add_zero] using Protocol.Bus.sourceLeaf_tuple layout q alpha beta (.bytecode push) ⟨i, bound⟩ trivial
  | table _ _ | count _ _ => exact boundary.elim

/-- Every native boundary-source leaf is the retained protocol's exact fixed-tuple fingerprint. -/
theorem nativeSourceBlock_boundary (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (alpha : Vector Scalar 4) (beta : Scalar) (side : Fin 3) (source : Source)
    (boundary : match source with | .table _ _ | .count _ _ => False | _ => True)
    (member : source ∈ sources side) (i : Fin (2 ^ source.height input.layout prog)) :
    ((nativeSourceBlock prog input
      (if side.val = 2 then #[one] ++ Array.replicate 15 zero else equalityTable alpha.toArray)
      (if side.val = 2 then zero else beta) source)[i.val]!).toField =
      Protocol.Bus.sourceLeaf input.layout (Prover.logicalStack w)
        (fun k => alpha.toArray[k.val]!.toField) beta.toField source i.val := by
  have nonCount := boundarySource_side side source boundary member
  simp only [nonCount, ↓reduceIte, nativeSourceBlock_boundary_value prog input _ beta source boundary]
  rw [fingerprint_refines alpha beta _ (boundaryTuple_width prog input source i.val)]
  rw [boundarySource_leaf_tuple input.layout (Prover.logicalStack w) _ beta.toField source boundary i.val i.isLt,
    Protocol.fingerprint]
  apply congrArg (fun value : E => beta.toField - value)
  apply congrArg (fingerprintE (fun k => alpha.toArray[k.val]!.toField))
  funext j
  exact congrArg ofK (boundaryTuple_protocol prog input w refines shape source boundary i j)


/-- Every scheduled native source block is the retained protocol's corrected source-leaf vector. -/
theorem nativeSourceBlock_refines (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (alpha : Vector Scalar 4) (beta : Scalar) (side : Fin 3) (source : Source)
    (member : source ∈ sources side) (i : Fin (2 ^ source.height input.layout prog)) :
    ((nativeSourceBlock prog input
      (if side.val = 2 then #[one] ++ Array.replicate 15 zero else equalityTable alpha.toArray)
      (if side.val = 2 then zero else beta) source)[i.val]!).toField =
      Protocol.Bus.sourceLeaf input.layout (Prover.logicalStack w)
        (fun k => alpha.toArray[k.val]!.toField) beta.toField source i.val := by
  cases source with
  | table t f => exact nativeSourceBlock_table prog input w refines alpha beta side t f member i
  | count t c => exact nativeSourceBlock_count prog input w refines alpha beta side t c member i
  | state push => exact nativeSourceBlock_boundary prog input w refines shape alpha beta side (.state push) trivial member i
  | memory push => exact nativeSourceBlock_boundary prog input w refines shape alpha beta side (.memory push) trivial member i
  | bytecode push => exact nativeSourceBlock_boundary prog input w refines shape alpha beta side (.bytecode push) trivial member i

/-- Ordered concatenation retains any already materialized prefix. -/
theorem sourceBlocks_prefix (blocks : Source → Array Scalar) (items : List Source) (initial : Array Scalar) :
    items.foldl (fun leaves source => leaves ++ blocks source) initial =
      initial ++ items.foldl (fun leaves source => leaves ++ blocks source) #[] := by
  induction items generalizing initial with
  | nil => exact Array.append_empty.symm
  | cons source rest ih =>
    simp only [List.foldl_cons, Array.empty_append]
    rw [ih (initial ++ blocks source), ih (blocks source), Array.append_assoc]

/-- Concatenating corrected source blocks preserves every retained ambient leaf and its identity tail. -/
theorem sourceBlocks_refines (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (alpha : Fin 4 → E) (beta : E) (items : List Source)
    (blocks : Source → Array Scalar)
    (sizes : ∀ source ∈ items, (blocks source).size = 2 ^ source.height input.layout prog)
    (entries : ∀ source ∈ items, ∀ i : Fin (2 ^ source.height input.layout prog),
      ((blocks source)[i.val]!).toField =
        Protocol.Bus.sourceLeaf input.layout (Prover.logicalStack w) alpha beta source i.val)
    (i : Nat) :
    ((items.foldl (fun leaves source => leaves ++ blocks source) #[])[i]?.getD one).toField =
      Protocol.Bus.stackLeaves input.layout (Prover.logicalStack w) alpha beta items i := by
  induction items generalizing i with
  | nil => rfl
  | cons source rest ih =>
    rw [List.foldl_cons, Array.empty_append, sourceBlocks_prefix]
    rw [Protocol.Bus.stackLeaves]
    by_cases live : i < 2 ^ source.height input.layout prog
    · rw [ite_eq_left live, Array.getElem?_append_left (by rw [sizes source (List.mem_cons_self ..)]; exact live)]
      have inside : i < (blocks source).size := by rw [sizes source (List.mem_cons_self ..)]; exact live
      rw [Array.getElem?_eq_getElem inside, Option.getD_some, ← getElem!_pos (blocks source) i inside]
      exact entries source (List.mem_cons_self ..) ⟨i, live⟩
    · rw [ite_eq_right live, Array.getElem?_append_right (by rw [sizes source (List.mem_cons_self ..)]; omega),
        sizes source (List.mem_cons_self ..)]
      exact ih (fun s h => sizes s (List.mem_cons_of_mem _ h))
        (fun s h => entries s (List.mem_cons_of_mem _ h)) (i - 2 ^ source.height input.layout prog)

/-- All three actual native leaf arrays, including their complete identity tails, are the retained bus leaves. -/
theorem buildLeaves_refines (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (alpha : Vector Scalar 4) (beta : Scalar) (side : Fin 3) (i : Nat) :
    ((buildLeaves prog input
      (if side.val = 2 then #[one] ++ Array.replicate 15 zero else equalityTable alpha.toArray)
      (if side.val = 2 then zero else beta) side)[i]?.getD one).toField =
      Protocol.Bus.leaves input.layout (fun k => alpha.toArray[k.val]!.toField) beta.toField
        (Prover.logicalStack w) side i := by
  rw [buildLeaves_blocks]
  apply sourceBlocks_refines prog input w _ _ _ _
  · intro source _
    exact nativeSourceBlock_size prog input _ _ source
  · intro source member i
    exact nativeSourceBlock_refines prog input w refines shape alpha beta side source
      ((List.mergeSort_perm _ _).mem_iff.mp member) i


/-- Actual native bus proving exports the complete honest retained GKR transcript on the witness's fixed leaves. -/
theorem prove_gkr_honest (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (writer : Writer) (bus : Result) (finalWriter : Writer)
    (success : prove prog input writer = .ok (bus, finalWriter)) :
    ∃ boundaryWriter, (bus.gkr, boundaryWriter) =
      honestProveGkr (input.layout.busDepth prog)
        (Protocol.Bus.leaves input.layout
          (fun k => (fingerprintAlpha writer).1.toArray[k.val]!.toField)
          (fingerprintAlpha writer).2.sample.1.toField (Prover.logicalStack w))
        (fingerprintAlpha writer).2.sample.2 := by
  simp only [prove] at success
  rw [fingerprintAlpha_loop] at success
  simp only [bind, Except.bind] at success
  split at success
  · cases success
  · rename_i gkrPair gkrProof
    split at success
    · cases success
    · simp only [pure, Except.pure] at success
      cases success
      refine ⟨gkrPair.2, ?_⟩
      have honest := proveGkr_honest _ _ _ _ gkrPair.1 gkrProof
      rw [nativeBusDepth] at honest
      rw [honest]
      congr 1
      funext side i
      simp only [Fin.getElem_fin, Vector.getElem_ofFn]
      exact buildLeaves_refines prog input w refines shape (fingerprintAlpha writer).1
        (fingerprintAlpha writer).2.sample.1 side i

/-- A successful native bus proof's exported leaf claims hold for the witness's fixed protocol leaves. -/
theorem prove_leaf_claim (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (writer : Writer) (bus : Result) (finalWriter : Writer)
    (success : prove prog input writer = .ok (bus, finalWriter)) :
    GrandProduct.Claim.Holds (input.layout.busDepth prog) (input.layout.busDepth prog)
      (Protocol.Bus.leaves input.layout
        (fun k => (fingerprintAlpha writer).1.toArray[k.val]!.toField)
        (fingerprintAlpha writer).2.sample.1.toField (Prover.logicalStack w))
      ⟨bus.gkr.point.toList.map BF64.WordExt3.toField, fun side => bus.gkr.values[side].toField⟩ := by
  simp only [prove] at success
  rw [fingerprintAlpha_loop] at success
  simp only [bind, Except.bind] at success
  split at success
  · cases success
  · rename_i gkrPair gkrProof
    split at success
    · cases success
    · simp only [pure, Except.pure] at success
      cases success
      have complete := proveGkr_complete _ _ _ _ gkrPair.1 gkrProof
      rw [nativeBusDepth] at complete
      have leaves : (fun side i =>
          ((Vector.ofFn fun side : Fin 3 => buildLeaves prog input
            (if side.val = 2 then #[one] ++ Array.replicate 15 zero else equalityTable (fingerprintAlpha writer).1.toArray)
            (if side.val = 2 then zero else (fingerprintAlpha writer).2.sample.1) side)[side][i]?.getD one).toField) =
          Protocol.Bus.leaves input.layout
            (fun k => (fingerprintAlpha writer).1.toArray[k.val]!.toField)
            (fingerprintAlpha writer).2.sample.1.toField (Prover.logicalStack w) := by
        funext side i
        simp only [Fin.getElem_fin, Vector.getElem_ofFn]
        exact buildLeaves_refines prog input w refines shape (fingerprintAlpha writer).1
          (fingerprintAlpha writer).2.sample.1 side i
      rw [leaves] at complete
      exact complete


/-- Successful capped native execution supplies the fixed witness and the actual bus prover's honest GKR transcript. -/
theorem execute_prove_gkr_honest (code : Prover.Executable) (publicInput : Semantics.PublicInput)
    (memoryLog fuel : Nat) (fits : 24 * 2 ^ memoryLog < USize.size)
    (machine : Prover.Fast.Native.Machine (2 ^ memoryLog))
    (executed : Prover.Fast.Native.execute code publicInput memoryLog fuel = .ok machine)
    (heights : ∀ op, (((machine.view memoryLog).witness code.program).rows op).length ≤ 2 ^ Semantics.maxLogRows)
    (writer : Writer) (bus : Result) (finalWriter : Writer)
    (success : prove code.program (inputOfMachine code.program memoryLog machine) writer = .ok (bus, finalWriter)) :
    let input := inputOfMachine code.program memoryLog machine
    let w := (machine.view memoryLog).witness code.program
    ∃ boundaryWriter, (bus.gkr, boundaryWriter) =
      honestProveGkr (input.layout.busDepth code.program)
        (Protocol.Bus.leaves input.layout
          (fun k => (fingerprintAlpha writer).1.toArray[k.val]!.toField)
          (fingerprintAlpha writer).2.sample.1.toField (Prover.logicalStack w))
        (fingerprintAlpha writer).2.sample.2 ∧
      GrandProduct.Claim.Holds (input.layout.busDepth code.program) (input.layout.busDepth code.program)
        (Protocol.Bus.leaves input.layout
          (fun k => (fingerprintAlpha writer).1.toArray[k.val]!.toField)
          (fingerprintAlpha writer).2.sample.1.toField (Prover.logicalStack w))
        ⟨bus.gkr.point.toList.map BF64.WordExt3.toField, fun side => bus.gkr.values[side].toField⟩ := by
  obtain ⟨refines, satisfied, _⟩ := execute_input_complete code publicInput memoryLog fuel fits machine executed heights
  obtain ⟨boundaryWriter, honest⟩ := prove_gkr_honest code.program _ _ refines
    satisfied.caps.memory_shape writer bus finalWriter success
  exact ⟨boundaryWriter, honest, prove_leaf_claim code.program _ _ refines
    satisfied.caps.memory_shape writer bus finalWriter success⟩

end
end LeanVmSecurity.Prover.Bus

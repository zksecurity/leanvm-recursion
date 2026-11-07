/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.TableTerminalRefinement
/-! Native boundary-column openings on the retained logical witness. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Number of low coordinates used by one retained boundary column. -/
def boundaryHeight (prog : Semantics.Program) (layout : Layout) : BoundaryColumn → Nat
  | .memory _ | .memoryFinalize => layout.memoryLog
  | .bytecodeFinalize => prog.logSize

/-- The exact native base-word buffer used by a boundary opening. -/
def boundaryWords {prog : Semantics.Program} (input : Input prog) : BoundaryColumn → Array BF64.Word
  | .memory j => input.memory.map fun value =>
    if j.val = 0 then value.c0 else if j.val = 1 then value.c1 else value.c2
  | .memoryFinalize => input.memoryFinalize
  | .bytecodeFinalize => input.bytecodeFinalize

/-- Honest boundary buffers contain the complete power-of-two logical column. -/
theorem boundaryWords_size {prog : Semantics.Program} (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (column : BoundaryColumn) :
    (boundaryWords input column).size = 2 ^ boundaryHeight prog input.layout column := by
  cases column with
  | memory j => simpa only [boundaryWords, Array.size_map, boundaryHeight] using refines.memorySize input w shape
  | memoryFinalize =>
    have size := congrArg Array.size refines.memoryFinalize
    simpa only [Array.size_map, Prover.pieceWords, Array.size_ofFn, boundaryWords, boundaryHeight,
      refines.layout, Prover.witnessLayout] using size
  | bytecodeFinalize =>
    have size := congrArg Array.size refines.bytecodeFinalize
    simpa only [Array.size_map, Prover.pieceWords, Array.size_ofFn, boundaryWords, boundaryHeight] using size

/-- Every successful native base-column opening is the full logical multilinear extension. -/
theorem baseOpening_mle (words : Array BF64.Word) (point : Array Scalar)
    (size : words.size = 2 ^ point.size) (value : Scalar)
    (success : baseOpening words (point.map CompStark.Sumcheck.prepare) = .ok value) :
    value.toField = Protocol.mle point.size (fun i => ofK words[i]!.toField)
      (point.toList.map BF64.WordExt3.toField) := by
  rw [baseOpening_refines _ _ _ success, mleBasePrepared_eq]
  have evaluated := mleBase_protocol point.toList words (by simpa only [Array.length_toList] using size)
  rw [Array.toArray_toList] at evaluated
  exact evaluated

/-- The actual boundary-opening evaluator returns the retained witness's memory or finalization MLE. -/
theorem boundaryOpening_protocol {prog : Semantics.Program} (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (column : BoundaryColumn) (point : Array Scalar)
    (dimension : point.size = boundaryHeight prog input.layout column) (value : Scalar)
    (success : baseOpening (boundaryWords input column) (point.map CompStark.Sumcheck.prepare) = .ok value) :
    value.toField = Protocol.boundaryValue (Prover.logicalStack w) input.layout
      (point.toList.map BF64.WordExt3.toField) column := by
  rw [baseOpening_mle _ point (by rw [dimension, boundaryWords_size input w refines shape column]) value success,
    dimension]
  cases column with
  | memory j =>
    unfold boundaryHeight Protocol.boundaryValue
    simp only [Prover.logicalStack_execution]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    apply congrArg (fun v : E => v * _)
    have inside : i.val < input.memory.size := by rw [refines.memorySize input w shape]; exact i.isLt
    rw [boundaryWords, getElem!_pos (input.memory.map _) i.val (by simpa only [Array.size_map] using inside),
      Array.getElem_map, ← getElem!_pos input.memory i.val inside]
    have cell := refines.memoryCell input w shape i.val i.isLt
    rw [← cell]
    fin_cases j <;> rfl
  | memoryFinalize =>
    unfold boundaryHeight Protocol.boundaryValue
    simp only [Prover.logicalStack_execution]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [boundaryWords, refines.memoryFinalCell input w i.val i.isLt]
  | bytecodeFinalize =>
    unfold boundaryHeight Protocol.boundaryValue
    simp only [Prover.logicalStack_execution]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [boundaryWords, refines.bytecodeFinalCell input w i.val i.isLt]

/-- The retained boundary evaluator preserves the native allocation-error condition. -/
def logicalBoundaryOpening {prog : Semantics.Program} (input : Input prog) (q : Stack prog)
    (point : Array Scalar) (column : BoundaryColumn) : Except String Scalar :=
  if 8 * (boundaryWords input column).size < USize.size then
    .ok (BF64.WordExt3.ofField (Protocol.boundaryValue q input.layout
      ((point.extract 0 (boundaryHeight prog input.layout column)).toList.map BF64.WordExt3.toField) column))
  else .error "boundary column exceeds the native address space"

/-- Native boundary evaluation, including allocation failure, agrees with its retained logical value. -/
theorem boundaryOpening_eq {prog : Semantics.Program} (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (point : Array Scalar) (column : BoundaryColumn)
    (bound : boundaryHeight prog input.layout column ≤ point.size) :
    baseOpening (boundaryWords input column)
      ((point.map CompStark.Sumcheck.prepare).extract 0 (boundaryHeight prog input.layout column)) =
      logicalBoundaryOpening input (Prover.logicalStack w) point column := by
  rw [← Array.map_extract]
  unfold logicalBoundaryOpening
  split
  · rename_i addressable
    have actual : ∃ value, baseOpening (boundaryWords input column)
        ((point.extract 0 (boundaryHeight prog input.layout column)).map CompStark.Sumcheck.prepare) = .ok value := by
      unfold baseOpening
      rw [dite_eq_left addressable]
      exact ⟨_, rfl⟩
    obtain ⟨value, actual⟩ := actual
    rw [actual]
    apply congrArg Except.ok
    apply BF64.WordExt3.toField_injective
    rw [BF64.WordExt3.toField_ofField]
    exact boundaryOpening_protocol input w refines shape column _
      (by rw [Array.size_extract, Nat.min_eq_left bound, Nat.sub_zero]) value actual
  · rename_i unaddressable
    unfold baseOpening
    rw [dite_eq_right unaddressable]

/-- The native memory-column selector always chooses one canonical limb. -/
def boundaryMemoryIndex (c : Nat) : Fin 3 :=
  if c = 0 then 0 else if c = 1 then 1 else 2

/-- Native memory-column selection uses precisely the retained boundary column. -/
theorem boundaryWords_memory {prog : Semantics.Program} (input : Input prog) (c : Nat) :
    (input.memory.map fun value => if c == 0 then value.c0 else if c == 1 then value.c1 else value.c2) =
      boundaryWords input (.memory (boundaryMemoryIndex c)) := by
  by_cases zero : c = 0
  · simp only [zero, boundaryMemoryIndex, ↓reduceIte, boundaryWords, Nat.reduceBEq, Fin.val_zero]
  · by_cases one : c = 1
    · simp only [one, boundaryMemoryIndex, ↓reduceIte, boundaryWords, Nat.reduceEqDiff, Nat.reduceBEq,
        Fin.val_one, Bool.false_eq_true]
    · simp only [boundaryMemoryIndex, zero, one, ↓reduceIte, boundaryWords,
        beq_iff_eq, Fin.val_two, Nat.reduceEqDiff]

/-- Boundary messages in source order, evaluated on the retained stack with the native error policy. -/
def logicalSourceOpenings {prog : Semantics.Program} (input : Input prog) (q : Stack prog)
    (point : Array Scalar) (source : Source) (writer : Writer) (seen : Array Nat) :
    Except String (Writer × Array Nat) := do
  let mut writer := writer
  let mut seen := seen
  match source with
  | .memory push =>
    if !push && !(seen.contains 3) then
      writer := writer.write (← logicalBoundaryOpening input q point .memoryFinalize)
      seen := seen.push 3
    for c in [:3] do
      if !(seen.contains c) then
        writer := writer.write (← logicalBoundaryOpening input q point (.memory (boundaryMemoryIndex c)))
        seen := seen.push c
  | .bytecode push =>
    if !push && !(seen.contains 4) then
      writer := writer.write (← logicalBoundaryOpening input q point .bytecodeFinalize)
      seen := seen.push 4
  | _ => pure ()
  return (writer, seen)

/-- Every actual source-opening traversal transmits exactly the retained logical boundary values. -/
theorem sourceOpenings_protocol (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (point : Array Scalar) (memoryBound : input.layout.memoryLog ≤ point.size)
    (codeBound : prog.logSize ≤ point.size) (source : Source) (writer : Writer) (seen : Array Nat) :
    sourceOpenings prog input (point.map CompStark.Sumcheck.prepare) source writer seen =
      logicalSourceOpenings input (Prover.logicalStack w) point source writer seen := by
  cases source with
  | table _ _ | count _ _ | state _ => rfl
  | memory push =>
    simp only [sourceOpenings, logicalSourceOpenings, Source.height]
    have finalOpening := boundaryOpening_eq input w refines shape point .memoryFinalize memoryBound
    have memoryOpening (c : Nat) := boundaryOpening_eq input w refines shape point
      (.memory (boundaryMemoryIndex c)) memoryBound
    simp only [boundaryWords, boundaryHeight] at finalOpening
    simp only [boundaryHeight] at memoryOpening
    simp_rw [boundaryWords_memory input, finalOpening, memoryOpening]
  | bytecode push =>
    simp only [sourceOpenings, logicalSourceOpenings, Source.height]
    have opened := boundaryOpening_eq input w refines shape point .bytecodeFinalize codeBound
    simp only [boundaryWords, boundaryHeight] at opened
    rw [opened]

/-- Source collection with boundary values read solely from the retained logical stack. -/
def logicalCollectSource (prog : Semantics.Program) (input : Input prog) (q : Stack prog)
    (depth : Nat) (point : Array Scalar) (weights : Array Scalar) (beta : Scalar)
    (side : Fin 3) (state : SourceCollection) (source : Source) : Except String SourceCollection := do
  let (writer, seen) ← logicalSourceOpenings input q point source state.writer state.seen
  let height := source.height input.layout prog
  let forms := addSourceForm state.forms side (selector depth height state.offset point) weights beta source
  return ⟨writer, forms, seen, state.offset + 2 ^ height⟩

/-- One actual collected source has exactly the retained boundary-message effects. -/
theorem collectSource_protocol (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (depth : Nat) (point : Array Scalar) (memoryBound : input.layout.memoryLog ≤ point.size)
    (codeBound : prog.logSize ≤ point.size) (weights : Array Scalar) (beta : Scalar)
    (side : Fin 3) (state : SourceCollection) (source : Source) :
    collectSource prog input depth point (point.map CompStark.Sumcheck.prepare) weights beta side state source =
      logicalCollectSource prog input (Prover.logicalStack w) depth point weights beta side state source := by
  unfold collectSource logicalCollectSource
  rw [sourceOpenings_protocol prog input w refines shape point memoryBound codeBound]

/-- Retained boundary messages for one side's complete stable source schedule. -/
def logicalCollectSide (prog : Semantics.Program) (input : Input prog) (q : Stack prog)
    (depth : Nat) (point : Array Scalar) (weights : Array Scalar) (beta : Scalar)
    (state : SourceCollection) (side : Fin 3) : Except String SourceCollection :=
  (sortedSources input.layout prog side).foldlM
    (logicalCollectSource prog input q depth point
      (if side.val = 2 then #[one] ++ Array.replicate 15 zero else weights)
      (if side.val = 2 then zero else beta) side) {state with offset := 0}

/-- All actual boundary messages agree with retained values throughout one complete side traversal. -/
theorem collectSide_protocol (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (depth : Nat) (point : Array Scalar) (memoryBound : input.layout.memoryLog ≤ point.size)
    (codeBound : prog.logSize ≤ point.size) (weights : Array Scalar) (beta : Scalar)
    (state : SourceCollection) (side : Fin 3) :
    collectSide prog input depth point (point.map CompStark.Sumcheck.prepare) weights beta state side =
      logicalCollectSide prog input (Prover.logicalStack w) depth point weights beta state side := by
  unfold collectSide logicalCollectSide
  apply congrArg (fun (step : SourceCollection → Source → Except String SourceCollection) =>
    (sortedSources input.layout prog side).foldlM step {state with offset := 0})
  funext state source
  exact collectSource_protocol prog input w refines shape depth point memoryBound codeBound _ _ side state source

/-- The retained logical boundary transcript follows the same three-side source schedule. -/
def logicalCollectSources (prog : Semantics.Program) (input : Input prog) (q : Stack prog)
    (depth : Nat) (point : Array Scalar) (weights : Array Scalar) (beta : Scalar) (writer : Writer) :
    Except String SourceCollection :=
  (List.finRange 3).foldlM (logicalCollectSide prog input q depth point weights beta)
    ⟨writer, Vector.replicate 3 (Vector.replicate 6 []), #[], 0⟩

/-- The entire actual source traversal transmits retained logical boundary values, including deduplication. -/
theorem collectSources_protocol (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (depth : Nat) (point : Array Scalar) (memoryBound : input.layout.memoryLog ≤ point.size)
    (codeBound : prog.logSize ≤ point.size) (weights : Array Scalar) (beta : Scalar) (writer : Writer) :
    collectSources prog input depth point weights beta writer =
      logicalCollectSources prog input (Prover.logicalStack w) depth point weights beta writer := by
  unfold collectSources logicalCollectSources
  apply congrArg (fun (step : SourceCollection → Fin 3 → Except String SourceCollection) => (List.finRange 3).foldlM step
    ⟨writer, Vector.replicate 3 (Vector.replicate 6 []), #[], 0⟩)
  funext state side
  exact collectSide_protocol prog input w refines shape depth point memoryBound codeBound weights beta state side

/-- A successful actual bus proof is the complete honest GKR transcript followed by retained logical boundary messages. -/
theorem prove_bus_transcript (prog : Semantics.Program) (input : Input prog)
    (w : Witness prog) (refines : input.Refines w) (shape : WellShapedData w.data)
    (writer : Writer) (bus : Result) (finalWriter : Writer)
    (success : prove prog input writer = .ok (bus, finalWriter)) :
    ∃ boundaryWriter collection,
      (bus.gkr, boundaryWriter) = honestProveGkr (input.layout.busDepth prog)
        (Protocol.Bus.leaves input.layout
          (fun k => (fingerprintAlpha writer).1.toArray[k.val]!.toField)
          (fingerprintAlpha writer).2.sample.1.toField (Prover.logicalStack w))
        (fingerprintAlpha writer).2.sample.2 ∧
      logicalCollectSources prog input (Prover.logicalStack w) (input.layout.busDepth prog)
        bus.gkr.point (equalityTable (fingerprintAlpha writer).1.toArray)
        (fingerprintAlpha writer).2.sample.1 boundaryWriter = .ok collection ∧
      finalWriter = collection.writer := by
  have pointSize := prove_point_size prog input writer bus finalWriter success
  have memoryDepth : input.layout.memoryLog ≤ input.layout.busDepth prog := by
    apply Protocol.Bus.sourceHeight_le_depth input.layout prog (.memory true) 0
    change Source.memory true ∈ ([Source.state true, .memory true, .bytecode true] ++ _)
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have codeDepth : prog.logSize ≤ input.layout.busDepth prog := by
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
      refine ⟨gkrPair.2, collection, ?_, ?_, rfl⟩
      · have honest := proveGkr_honest _ _ _ _ gkrPair.1 gkrProof
        rw [nativeBusDepth] at honest
        rw [honest]
        congr 1
        funext side i
        simp only [Fin.getElem_fin, Vector.getElem_ofFn]
        exact buildLeaves_refines prog input w refines shape (fingerprintAlpha writer).1
          (fingerprintAlpha writer).2.sample.1 side i
      · rw [nativeBusDepth] at collected
        rw [collectSources_protocol prog input w refines shape _ _
          (by rw [pointSize]; exact memoryDepth) (by rw [pointSize]; exact codeDepth)] at collected
        exact collected

end
end LeanVmSecurity.Prover.Bus

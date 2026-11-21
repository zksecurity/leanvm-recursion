/-
  Recursion.NodeExtractor.Bus

  The verifier's bus balance with the bytecode's value computed, state-passing, the tables' padding
  rows as data, equal to the run of its program.
-/

module

public import Recursion.NodeExtractor.Table

/-!
# The bus balance, state-passing

The verifier's tables hold their constraints as functions; the bus reads only their padding rows,
here a function of the opcode (`paddingD`, `paddingD_eq`), and their number, `6`.

* `accumulateSideD`: one side of the leaf decomposition (`accumulateSide`, `accumulateSideD_eq`);
* `busS`: the bus balance, the bytecode's value computed from the layout's bytecode
  (`verifyBusBalance computedBytecodeValue`, `vrun_verifyBusBalance`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open VerifierProgram

@[expose] public section

/-! ## The tables' padding rows -/

/-- **A table's width** from its opcode, `0` past the tables. -/
def widthD (opcode : ℕ) : ℕ := (tablesD.getD opcode (0, 0, 0)).2.1

/-- **A table's padding row** from its opcode (`Table.padding`): zero but for `KECCAK`'s output
lanes, the lanes of `keccak_f` of the zero state. -/
def paddingD (opcode : ℕ) : List E :=
  let output := keccakF1600 (Vector.replicate 25 0)
  (List.range (widthD opcode)).map fun i ↦
    if opcode = 5 ∧ 40 ≤ i ∧ i < 65 then eOfNat (Keccak.lane output (i - 40)).toNat else 0

theorem tables_getD_opcode : ∀ o < 6, (tables.getD o default).opcode = o := by decide

theorem paddingD_eq (opcode : ℕ) : (tables.getD opcode default).padding = paddingD opcode := by
  unfold Table.padding paddingD
  have hw : (tables.getD opcode default).width = widthD opcode := by
    unfold widthD
    rw [tablesD_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h : tables[opcode]? <;> rfl
  rw [hw]
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.1 hi
  by_cases ho : opcode < 6
  · rw [tables_getD_opcode opcode ho, show opKeccak = 5 from rfl,
      show keccakOut = 40 from by decide]
  · have : widthD opcode = 0 := by
      unfold widthD; rw [List.getD_eq_default _ _ (by simp [tablesD]; omega)]
    omega

/-! ## The padding weight and the fingerprints -/

/-- **The padding weight** (`paddingWeight`), its factors bound. -/
def paddingWeightD (point : List E) (n : ℕ) : E :=
  let top := eOfNat ((n >>> point.length) % 2)
  let factor := 1 + top
  let fold := point.zipIdx.foldl (fun pad (r, k) ↦
    let b := eOfNat ((n >>> k) % 2)
    let b1 := 1 + b
    let left := b1 * r
    let br := b1 + r
    let right := br * pad
    left + right) 1
  factor * fold

theorem paddingWeightD_eq (point : List E) (n : ℕ) : paddingWeightD point n = paddingWeight point n :=
  rfl

/-- **The framework fingerprints of a side** (`fingerprints`), its parts bound. -/
def fingerprintsD (weights memory memoryLow bytecodeLow : List E) (bytecodeValue pc memoryCount
    bytecodeCount : E) : List E :=
  let w3 := weights.take 3
  let w6 := weights.take 6
  let g0 := gpow 0
  let memoryIndex := indexMle memoryLow
  let bytecodeIndex := indexMle bytecodeLow
  let bytecodeDot := dot w3 [sepBytecode, bytecodeIndex, bytecodeCount]
  [dot w3 [sepState, pc, g0], dot w6 ([sepMem, memoryIndex, memoryCount] ++ memory),
    bytecodeDot + bytecodeValue]

theorem fingerprintsD_eq (weights memory memoryLow bytecodeLow : List E)
    (bytecodeValue pc memoryCount bytecodeCount : E) :
    fingerprintsD weights memory memoryLow bytecodeLow bytecodeValue pc memoryCount bytecodeCount =
      fingerprints weights memory memoryLow bytecodeLow bytecodeValue pc memoryCount bytecodeCount :=
  rfl

/-! ## A side -/

/-- **A side's table blocks**, each block's form added to its table's form on the side at its
selector, and the padding rows' terms summed (`accumulateSide`'s fold). -/
def sideFoldD (forms : List (List Form)) (side : ℕ) (blocks : List BusBlock)
    (tableSelectors sideWeights : List E) (sideBeta : E) (point : List E) : List (List Form) × E :=
  (List.zip tableSelectors blocks).foldl
    (fun (acc : List (List Form) × E) (selector, block) ↦
      let form := blockForm block sideWeights sideBeta
      let padding := paddingD block.owner
      let weight := paddingWeightD (point.take block.logRows) block.rows
      let value := form.evaluate (padding.getD · 0)
      let value1 := value + 1
      let scaled := selector * weight
      let term := scaled * value1
      (acc.1.modify block.owner fun row ↦ row.modify side fun f ↦ f.addScaled form selector,
        acc.2 + term)) (forms, 0)

/-- **One side of the leaf decomposition** (`accumulateSide`), the padding rows from the opcode. -/
def accumulateSideD (forms : List (List Form)) (side : ℕ) (blocks : List BusBlock)
    (sideLayout : BusLayout) (frameworkFingerprints sideWeights : List E) (sideBeta : E)
    (point : List E) (treeValue : E) : List (List Form) × E :=
  let frameworkSelectors := sideLayout.framework.map (·.eqAbove point)
  let tableSelectors := sideLayout.tables.map (·.eqAbove point)
  let known := dot frameworkSelectors (frameworkFingerprints.map (sideBeta + ·))
  match sideFoldD forms side blocks tableSelectors sideWeights sideBeta point with
  | (forms', paddingRows) =>
    let onesPadding := sumE (frameworkSelectors ++ tableSelectors) + 1
    (forms', treeValue + known + onesPadding + paddingRows)

theorem accumulateSideD_eq (forms : List (List Form)) (side : ℕ) (blocks : List BusBlock)
    (sideLayout : BusLayout) (frameworkFingerprints sideWeights : List E) (sideBeta : E)
    (point : List E) (treeValue : E) :
    accumulateSideD forms side blocks sideLayout frameworkFingerprints sideWeights sideBeta point
        treeValue =
      accumulateSide forms side blocks sideLayout frameworkFingerprints sideWeights sideBeta point
        treeValue := by
  simp only [accumulateSideD, sideFoldD, accumulateSide, ← paddingD_eq, paddingWeightD_eq]

/-! ## The bus balance -/

/-- **The bus balance** (`verifyBusBalance computedBytecodeValue`) at a layout. -/
def busS (layout : Layout) (s : VerifierProgramState) :
    Option (BusResult × VerifierProgramState) :=
  let frameworkLogRows := [0, layout.logMemory, layout.logBytecode]
  let pushLayout := busLayout frameworkLogRows layout.push
  let pullLayout := busLayout frameworkLogRows layout.pull
  let countLayout := busLayout [] layout.count
  match sampleNS 4 s with
  | (alphas, s1) =>
    let weights := eqKernel alphas
    match sampleS s1 with
    | (beta, s2) =>
      match gkrS pushLayout.depth s2 with
      | none => none
      | some ((countRoot, point, treeValues), s3) =>
        if countRoot = 0 then none else
        let memoryLow := point.take layout.logMemory
        let bytecodeLow := point.take layout.logBytecode
        match readNS 3 s3 with
        | none => none
        | some (memory, s4) =>
          match readS s4 with
          | none => none
          | some (memoryFinal, s5) =>
            match readS s5 with
            | none => none
            | some (bytecodeFinal, s6) =>
              let claims : List ColumnClaim :=
                (List.zipWith (fun column value ↦ ⟨column, memoryLow, value⟩) [0, 1, 2] memory) ++
                [⟨3, memoryLow, memoryFinal⟩, ⟨4, bytecodeLow, bytecodeFinal⟩]
              let bytecodeValue := multilinearEval (layout.bytecode.map ofK) (bytecodeLow ++ alphas)
              let pcFinal := gpow (2 ^ layout.logBytecode - 1)
              let pushPrints := fingerprintsD weights memory memoryLow bytecodeLow bytecodeValue
                (gpow 0) 1 1
              let pullPrints := fingerprintsD weights memory memoryLow bytecodeLow bytecodeValue
                pcFinal memoryFinal bytecodeFinal
              let forms0 : List (List Form) := List.replicate 6 [{}, {}, {}]
              match accumulateSideD forms0 0 layout.push pushLayout pushPrints weights beta point
                  (treeValues.getD 0 0) with
              | (forms1, total0) =>
                match accumulateSideD forms1 1 layout.pull pullLayout pullPrints weights beta point
                    (treeValues.getD 1 0) with
                | (forms2, total1) =>
                  match accumulateSideD forms2 2 layout.count countLayout [] [1] 0 point
                      (treeValues.getD 2 0) with
                  | (forms3, total2) =>
                    some (⟨claims, point, forms3, [total0, total1, total2]⟩, s6)

section Eq

variable (H : Bytes → Option Digest)

theorem forms0_eq : (tables.map fun _ ↦ ([{}, {}, {}] : List Form)) = List.replicate 6 [{}, {}, {}] :=
  rfl

theorem vrun_verifyBusBalance (layout : Layout) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (verifyBusBalance computedBytecodeValue layout) s = busS layout s := by
  unfold verifyBusBalance busS
  simp only [vrun_bind', vrun_sampleChallenges, vrun_sampleChallenge, Option.bind_some,
    vrun_verifyGkrGrandProducts, vrun_require, vrun_readScalars, vrun_readScalar, vrun_pure,
    computedBytecodeValue, forms0_eq, ← accumulateSideD_eq, ← fingerprintsD_eq, show busBits = 4 from rfl,
    show memory0 = 0 from rfl, show memory1 = 1 from rfl, show memory2 = 2 from rfl,
    show memoryFinalCounters = 3 from rfl, show bytecodeFinalCounters = 4 from rfl]
  generalize sampleNS 4 s = p1
  rcases p1 with ⟨alphas, s1⟩
  generalize sampleS s1 = p2
  rcases p2 with ⟨beta, s2⟩
  simp only
  rcases gkrS (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth s2 with
    _ | ⟨⟨countRoot, point, treeValues⟩, s3⟩
  · rfl
  simp only [Option.bind_some]
  by_cases h0 : countRoot = 0
  · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, Option.bind_none]
  simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, Option.bind_some]
  rcases readNS 3 s3 with _ | ⟨memory, s4⟩
  · rfl
  simp only [Option.bind_some]
  rcases readS s4 with _ | ⟨memoryFinal, s5⟩
  · rfl
  simp only [Option.bind_some]
  rcases readS s5 with _ | ⟨bytecodeFinal, s6⟩
  · rfl
  simp only [Option.bind_some]

end Eq

end

end Recursion.NodeExtractor

/-
  Recursion.NodeExtractor.WhirC

  The WHIR opening, state-passing, compiled.
-/

module

public import Recursion.NodeExtractor.Whir
public import Recursion.NodeExtractor.MovesC

/-!
# The WHIR opening, compiled

The functions of `Recursion/NodeExtractor/Whir.lean` and the verifier arithmetic they call,
compiled to leanVM's cost machine, with the encodings of the data the opening's state holds
(`WeightD`, `GluedD`, `WhirD`, `StackD`, `WhirOut`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound

public section

cost_enc WeightD
cost_enc GluedD
cost_enc WhirD
cost_enc StackD
cost_enc WhirOut
cost_enc MidValues
cost_enc FinValues

cost_compile polyEvalC := polyEval
cost_compile eqEvalC := eqEval
cost_compile dotC := dot
cost_compile powersFromC := powersFrom
cost_compile powersC := powers
cost_compile eqKernelC := eqKernel
cost_compile foldPairsC := foldPairs
cost_compile multilinearEvalC := multilinearEval
cost_compile extRowWC := extRow
cost_compile enforcedSumC := enforcedSum
cost_compile enfOfC := enfOf
cost_compile invEC := invE
cost_compile subspaceRootsAuxDC := subspaceRootsAuxD
cost_compile subspaceRootsDC := subspaceRootsD
cost_compile inducedStepC := inducedStep
cost_compile inducedProductC := inducedProduct
cost_compile inducedSumC := inducedSum
cost_compile inducedWeightDC := inducedWeightD
cost_compile ringWeightDC := ringWeightD
cost_compile selectorPointC := selectorPoint
cost_compile eqAboveC := Placement.eqAbove
cost_compile weightEvalC := WeightD.eval
cost_compile stackWeightC := StackD.weight
cost_compile stackValueC := StackD.value
cost_compile batchedTDC := batchedTD
cost_compile batchedWDC := batchedWD
cost_compile rotDC := rotD
cost_compile runWDC := runWD
cost_compile foldRoundsSC := foldRoundsS
cost_compile tailRoundsSC := tailRoundsS
cost_compile glueTDC := glueTD
cost_compile glueMidDC := glueMidD
cost_compile glueFinDC := glueFinD
cost_compile midStepSC := midStepS
cost_compile finStepSC := finStepS
cost_compile finFinishSC := finFinishS
cost_compile levelFinSC := levelFinS
cost_compile levelMidSC := levelMidS
cost_compile levelsSC measure fun _ _ _ _ _ _ levels _ _ ↦ levels.length := levelsS
cost_compile whirSC := whirS

end

end Recursion.NodeExtractor

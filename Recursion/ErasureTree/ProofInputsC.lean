/-
  Recursion.ErasureTree.ProofInputsC

  Tree-side compilation of opening-input collection, strictly after `Normalize` and `Walk`.
-/

module

public import Recursion.ErasureTree.ProofInputsDef
public import Recursion.ErasureTree.Normalize
public import Recursion.ErasureTree.Walk

/-!
# Compiled opening-input collection (tree extractor)

Compiles `openingShapedFast`, `climbInputsAcc`, `openingInputsAcc`, `phaseInputsAcc`,
`phasesInputsAcc`, `proofInputsAcc`, and `treeProofInputsFrom` after `Normalize` and `Walk`
so their function indices follow `walkFromC` in `treeProgramOf`.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

public section

cost_compile openingOkFastC := openingOkFast
cost_compile openingsOkFastC measure fun os ↦ os.length := openingsOkFast
cost_compile phaseOkFastC := phaseOkFast
cost_compile phasesOkFastC measure fun phs ↦ phs.length := phasesOkFast
cost_compile openingShapedFastC := openingShapedFast

cost_compile climbInputsAccC measure fun _ _ _ path _ ↦ path.length := climbInputsAcc
cost_compile openingInputsAccC := openingInputsAcc
cost_compile phaseInputsAccC measure fun _ os _ ↦ os.length := phaseInputsAcc
cost_compile phasesInputsAccC measure fun _ phs _ ↦ phs.length := phasesInputsAcc
cost_compile proofInputsAccC := proofInputsAcc
cost_compile treeProofInputsFromC measure fun _ ns ↦ ns.length := treeProofInputsFrom

end
end Recursion.ErasureTree

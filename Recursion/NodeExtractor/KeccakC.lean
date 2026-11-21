/-
  Recursion.NodeExtractor.KeccakC

  The verifier's Keccak reduction, state-passing, compiled.
-/

module

public import Recursion.NodeExtractor.Keccak
public import Recursion.NodeExtractor.TableC

/-!
# The Keccak reduction, compiled

The functions of `Recursion/NodeExtractor/Keccak.lean`, compiled to leanVM's cost machine after the
table sumcheck's (`Recursion/NodeExtractor/TableC.lean`), with the encoding of the reduction's
claims (`KeccakClaim`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

public section

cost_enc LeanVM.Protocol.Verifier.KeccakClaim

cost_compile bitAtC := bitAt
cost_compile rhoPiDstC := KeccakGkr.rhoPiDst
cost_compile transposeDC := transposeD
cost_compile slotWeightsDC := slotWeightsD
cost_compile keccakAlongC := keccakAlong
cost_compile layerWeightsDC := layerWeightsD
cost_compile projectedDC := projectedD
cost_compile iotaDC := iotaD
cost_compile instanceWeightsDC := instanceWeightsD
cost_compile packRoundsSC measure fun l _ _ _ ↦ l.length := packRoundsS
cost_compile keccakLayerSC := keccakLayerS
cost_compile keccakLayersSC measure fun _ l _ _ ↦ l.length := keccakLayersS
cost_compile foldAllC := KeccakGkr.foldAll
cost_compile keccakFirstClaimC := keccakFirstClaim
cost_compile keccakOpenSC := keccakOpenS
cost_compile verifyKeccakSC := verifyKeccakS
cost_compile firstPointC := firstPoint
cost_compile keccakPhaseSC := keccakPhaseS

end

end Recursion.NodeExtractor

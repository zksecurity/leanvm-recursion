module

public import Recursion.NodeExtractor.Moves
public import Recursion.ErasureTree.Keyed

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

public section

cost_compile permKC := permK
cost_compile absorbKC := absorbK
cost_compile squeezeKC := squeezeK
cost_compile readSC := readS
cost_compile readNSC := readNS
cost_compile sampleSC := sampleS
cost_compile sampleNSC := sampleNS
cost_compile sumEC := sumE
cost_compile roundPlainSC := roundPlainS
cost_compile roundEqSC := roundEqS
cost_compile roundPolySC := roundPolyS
cost_compile powOkC := powOk

cost_compile grindSC := grindS
cost_compile commitSC := commitS
cost_compile sampleQueriesSC := sampleQueriesS
cost_compile lengthIsC := @lengthIs
cost_compile shapeOkC := shapeOk
cost_compile indicesAreC := indicesAre
cost_compile climbSC := climbS
cost_compile openOneSC := openOneS
cost_compile openAllSC := openAllS
cost_compile openPhaseSC := openPhaseS
cost_compile querySC := queryS

end

end Recursion.NodeExtractor

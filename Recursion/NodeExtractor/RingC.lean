/-
  Recursion.NodeExtractor.RingC

  The verifier's public-input phase for two digests and its ring switching, state-passing,
  compiled.
-/

module

public import Recursion.NodeExtractor.Ring
public import Recursion.NodeExtractor.KeccakC

/-!
# The public input for two digests and ring switching, compiled

The functions of `Recursion/NodeExtractor/Ring.lean`, compiled to leanVM's cost machine after the
Keccak reduction's (`Recursion/NodeExtractor/KeccakC.lean`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

public section

cost_compile pubLimbsDC := pubLimbsD
cost_compile publicPhaseSC := publicPhaseS
cost_compile phiMapDC := phiMapD
cost_compile ringCoefficientsDC := ringCoefficientsD
cost_compile ringSwitchSC := ringSwitchS

end

end Recursion.NodeExtractor

/-
  Recursion.NodeExtractor.GkrC

  The verifier's sumcheck and the bus's GKR walk, state-passing, compiled.
-/

module

public import Recursion.NodeExtractor.Gkr
public import Recursion.NodeExtractor.WhirC

/-!
# The sumcheck and the GKR walk, compiled

The functions of `Recursion/NodeExtractor/Gkr.lean`, compiled to leanVM's cost machine after the
WHIR opening's (`Recursion/NodeExtractor/WhirC.lean`), with the encoding of the walk's state
(`GkrState`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

public section

cost_enc GkrState

cost_compile prodEC := prodE
cost_compile sumcheckSC measure fun _ _ l _ ↦ l.length := sumcheckS
cost_compile gkrStepSC := gkrStepS
cost_compile gkrLayersSC := gkrLayersS
cost_compile gkrSC := gkrS

end

end Recursion.NodeExtractor

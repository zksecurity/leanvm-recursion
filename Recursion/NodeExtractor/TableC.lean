/-
  Recursion.NodeExtractor.TableC

  The verifier's table sumcheck, state-passing, compiled.
-/

module

public import Recursion.NodeExtractor.Table
public import Recursion.NodeExtractor.GkrC

/-!
# The table sumcheck, compiled

The functions of `Recursion/NodeExtractor/Table.lean` and the verifier functions they call,
compiled to leanVM's cost machine after the GKR walk's (`Recursion/NodeExtractor/GkrC.lean`), with
the encodings of the bus's result and the claims (`ColumnClaim`, `BusResult`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

public section

cost_enc LeanVM.Protocol.Verifier.ColumnClaim
cost_enc LeanVM.Protocol.Verifier.BusResult

cost_compile tableWeightsC := tableWeights
cost_compile formEvaluateC := Form.evaluate
cost_compile jumpConstraintsDC := jumpConstraintsD
cost_compile constraintsOfC := constraintsOf
cost_compile tableTermsSC measure fun _ _ _ rows _ _ _ _ ↦ rows.length := tableTermsS
cost_compile tableSumcheckSC := tableSumcheckS
cost_compile tablePhaseSC := tablePhaseS

end

end Recursion.NodeExtractor

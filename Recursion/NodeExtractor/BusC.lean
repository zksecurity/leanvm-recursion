/-
  Recursion.NodeExtractor.BusC

  The verifier's bus balance, state-passing, compiled.
-/

module

public import Recursion.NodeExtractor.Bus
public import Recursion.NodeExtractor.RingC

/-!
# The bus balance, compiled

The functions of `Recursion/NodeExtractor/Bus.lean` and the verifier functions they call, compiled
to leanVM's cost machine after ring switching's (`Recursion/NodeExtractor/RingC.lean`), with the
encoding of a side's placements (`BusLayout`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

public section

cost_enc LeanVM.Protocol.Verifier.BusLayout

cost_compile widthDC := widthD
cost_compile paddingDC := paddingD
cost_compile busLayoutC := busLayout
cost_compile paddingWeightDC := paddingWeightD
cost_compile addTermC measure fun l _ _ ↦ l.length := addTerm
cost_compile formAddScaledC := Form.addScaled
cost_compile blockFormC := blockForm
cost_compile sideFoldDC := sideFoldD
cost_compile accumulateSideDC := accumulateSideD
cost_compile indexMleFromC measure fun _ l _ ↦ l.length := indexMleFrom
cost_compile gpowC := gpow
cost_compile fingerprintsDC := fingerprintsD
cost_compile busSC := busS

end

end Recursion.NodeExtractor

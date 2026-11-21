/-
  Recursion.NodeExtractor.LayoutC

  The verifier's announced sizes, layout and stack commitment, state-passing, compiled.
-/

module

public import Recursion.NodeExtractor.Layout
public import Recursion.NodeExtractor.BusC

/-!
# The layout and the stack's commitment, compiled

The functions of `Recursion/NodeExtractor/Layout.lean` and the verifier functions they call,
compiled to leanVM's cost machine after the bus balance's (`Recursion/NodeExtractor/BusC.lean`),
the bus blocks compiled through their data form (`busBlocks_eq_D`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

public section

cost_enc LeanVM.Protocol.Verifier.Flushes

cost_rewrite busBlocks_eq_D

cost_compile formSumC := Form.sum
cost_compile layoutLimbCoreC := layoutLimbCore
cost_compile layoutLimbDC := layoutLimbD
cost_compile flushesArithDC := flushesArithD
cost_compile flushesSetDC := flushesSetD
cost_compile flushesDerefDC := flushesDerefD
cost_compile flushesJumpDC := flushesJumpD
cost_compile cellValuesDC := cellValuesD
cost_compile flushesKeccakDC := flushesKeccakD
cost_compile tableBusDC := tableBusD
cost_compile busBlocksDC := busBlocksD
cost_compile buildLayoutC := buildLayout
cost_compile readSizesSC := readSizesS
cost_compile commitStackSC := commitStackS

end

end Recursion.NodeExtractor

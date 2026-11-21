/-
  Recursion.NodeExtractor.FrontC

  The verifier's front with a second public digest, the phases composed, state-passing, compiled.
-/

module

public import Recursion.NodeExtractor.Front
public import Recursion.NodeExtractor.LayoutC

/-!
# The front, compiled

The cuts of `Recursion/NodeExtractor/Front.lean` and the composed front, compiled to leanVM's cost
machine after the layout's (`Recursion/NodeExtractor/LayoutC.lean`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

public section

cost_compile columnDC := columnD
cost_compile afterKeccakSC := afterKeccakS
cost_compile afterPublicSC := afterPublicS
cost_compile afterTablesSC := afterTablesS
cost_compile afterBusSC := afterBusS
cost_compile afterCommitSC := afterCommitS
cost_compile afterSizesSC := afterSizesS
cost_compile frontSC := frontS

end

end Recursion.NodeExtractor

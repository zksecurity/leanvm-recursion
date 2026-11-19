import Recursion.Count.WhirShapes

/-! **The WHIR levels' shape checks read numbers alone.** `Recursion/Count/WhirShapes.lean`'s `60`
kernel evaluations are rebuilt whenever anything they import changes. So they import only the
functions they evaluate (the certificates and the ladder, `LeanVM.Protocol.Whir.Params.Deployed`;
the extractor's parameter search), the prices as definitions (`RecursionStatement/Count/WhirPrice.lean`,
`Recursion/Count/WhirShapeDefs.lean`) and leanVM's bounds as definitions (the modules its own
shape checks import), none of this library's proofs or leanVM's cost proofs: an edit there
rebuilds no check. This module, which imports the checks alone, fails to build if their imports
reach any other module of this library or of `LeanVM.Cost`. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let allowed := [`LeanVM.Cost.Bounds.Decoder.ShapeDefs, `LeanVM.Cost.Bounds.PMBasis.Defs,
    `LeanVM.Cost.Bounds.PMBasis.LaneDefs, `LeanVM.Cost.Bounds.PMBasis.Values,
    `LeanVM.Cost.Bounds.PMLane.InterpDefs, `LeanVM.Cost.Bounds.PMLane.ShapeDefs,
    `LeanVM.Cost.Prices, `RecursionStatement.Count.WhirPrice, `Recursion.Count.WhirShapeDefs,
    `Recursion.Count.WhirShapes]
  let reached := (← getEnv).header.moduleNames.filter fun m ↦
    ((`LeanVM.Cost).isPrefixOf m || (`Recursion).isPrefixOf m ||
      (`RecursionStatement).isPrefixOf m) && !allowed.contains m
  unless reached.isEmpty do
    throwError m!"the WHIR levels' shape checks import {reached.toList}: keep the definitions they \
      evaluate in modules that do not (see `Recursion/Count/WhirShapesFirewall.lean`)"

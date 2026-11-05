# LeanVmSecurity

Lean 4 formalization of the binary-field, Keccak leanVM, targeting end-to-end knowledge soundness with recursive aggregation through the ArkLib and VCVio standard-model interfaces.

The VM specification is leanMultisig revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Field arithmetic uses CompPoly’s binary field and cubic extension. Pure VM semantics are adapted from leanerVM under Apache-2.0; see `NOTICE`.

Build with `systemd-run --user --scope -p MemoryMax=12G -- lake build`. Dependencies and Lean 4.35.0 are pinned in `lakefile.lean`, `lake-manifest.json`, and `lean-toolchain`.

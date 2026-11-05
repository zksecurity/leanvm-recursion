# LeanVmSecurity

Lean 4 formalization of the binary-field, Keccak leanVM, targeting end-to-end knowledge soundness with recursive aggregation through the ArkLib and VCVio standard-model interfaces.

The VM specification is leanMultisig revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Field arithmetic uses CompPoly’s binary field and cubic extension. Pure VM semantics are adapted from leanerVM under Apache-2.0; see `NOTICE`.

Build with `systemd-run --user --scope -p MemoryMax=12G -- lake build`. Dependencies and Lean 4.35.0 are pinned in `lakefile.lean`, `lake-manifest.json`, and `lean-toolchain`.

`LeanVmSecurity/Field/` provides the field-limb interface and the kernel-checked generator-order certificate. `LeanVmSecurity/Semantics/` defines typed instructions, bounded exponent addressing, Keccak lane/cell/byte mappings, exact runs, relational traces, and executable fixed-image checkers with equivalence proofs.

The stopping test compares the complete final register pair before fetching, including at step zero. A state at the final program counter with a different frame pointer may continue executing. Registers need not themselves index memory; every memory access must do so.

Run regressions with `systemd-run --user --scope -p MemoryMax=12G -- lake test`. The tests cover Keccak’s zero-state answer and cell layouts, canonical padding, address bounds, and the complete halting pair.

`LeanVmSecurity/Keccak/Embedding.lean` proves the exact sixteen-coordinate RMFE, its CRT correspondence, irreducibility and coprimality certificates, degree bounds, and characteristic-two coefficient extension. `LeanVmSecurity/Keccak/Gkr.lean` specifies the two-segment, twelve-layer public-coin reduction, its terminal word and bit-slice claims, and the knowledge-certificate and soundness theorem statements with the annex C bound `(37*kbatch+902)/|E|`.

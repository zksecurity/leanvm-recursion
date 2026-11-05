# LeanVmSecurity

Lean 4 formalization of the binary-field, Keccak leanVM, targeting end-to-end knowledge soundness with recursive aggregation through the ArkLib and VCVio standard-model interfaces.

The VM specification is leanMultisig revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Field arithmetic uses CompPoly’s binary field and cubic extension. Pure VM semantics are adapted from leanerVM under Apache-2.0; see `NOTICE`.

Build with `systemd-run --user --scope -p MemoryMax=12G -- lake build`. Dependencies and Lean 4.35.0 are pinned in `lakefile.lean`, `lake-manifest.json`, and `lean-toolchain`.

`LeanVmSecurity/Field/` provides the field-limb interface and the kernel-checked generator-order certificate. `LeanVmSecurity/Semantics/` defines typed instructions, bounded exponent addressing, Keccak lane/cell/byte mappings, exact runs, relational traces, and executable fixed-image checkers with equivalence proofs.

The stopping test compares the complete final register pair before fetching, including at step zero. A state at the final program counter with a different frame pointer may continue executing. Registers need not themselves index memory; every memory access must do so.

Run regressions with `systemd-run --user --scope -p MemoryMax=12G -- lake test`. The tests cover Keccak’s zero-state answer and cell layouts, canonical padding, address bounds, and the complete halting pair.

`LeanVmSecurity/Arithmetization/` defines the six instruction tables, the 11-coordinate canonical bytecode entry, and memory, bytecode and state buses balanced with natural-number multiplicities. The reusable five tables retain their local Clean soundness/completeness proofs. Keccak has 115 logical columns (90 committed and 25 virtual), with the 12-round middle state and complete permutation checked by a separate relation. `SatisfiedBy` includes the actual row constraints, canonical seed/finalize values, nonzero counts, public size/read caps, Keccak correctness and public boundaries. `constraints_to_execution` proves recovery of a valid halting execution using the identical committed memory. The generic `balanced_walk_decomposition` selects a simple initial-to-final path and leaves balanced closed-walk padding. `lookup_sound` binds every counted read to its seeded array under the strict generator-order cap. `WellFormedBytecode` is the sole program-side assumption: canonical typed instructions and a non-JUMP final slot. All proofs are kernel-checked.

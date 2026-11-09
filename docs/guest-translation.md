# Aggregation guest translation validation

`LeanVmSecurity.Recursion.Translation` validates the compiler-exported aggregation bytecode at leanMultisig revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Its [function inventory](guest-function-inventory.md) covers all 120 source functions, all compiler builtin stubs, 992 compiled function/helper ranges and 2,314 compiler call edges. `Pinned.program` contains every emitted instruction and the compiler's padding. It is available for constructing the deployed aggregation setup; this development supplies no `GuestCorrect` proof or replacement headline statement.

## Reference semantics and contracts

[VC.lean](../LeanVmSecurity/Recursion/Guest/Translation/VC.lean) defines `instructionVC` for all six ISA operations. Reads generate universally quantified values, and an instruction's checked relation becomes an implication. Failed reads and failed assertions admit no successful execution and impose no partial-correctness obligation. Advice is arbitrary committed memory throughout; no hint implementation supplies a premise.

`instructionVC_iff` proves that each generated instruction condition is exactly a weakest liberal condition for `Semantics.executeWith`. This retains all dereference source modes, the base-field checks on all three jump operands, both branch successors, independent Keccak message addresses, layout flags and the full `KeccakCells` relation. In particular, an untaken `JUMP` still checks its destination and frame operands. The compiler uses this fact to implement `assert_in_k`.

`vc` recursively generates conditions for a successful run of an exact length, using the reference machine's complete final-register halting test. `vc_sound` proves those conditions imply the postcondition of `Semantics.run`. `vc_step` unfolds only the known instruction, keeping unknown control flow out of eager simplification. `vc_of_invariant` supplies conditions for every length from a preserved cutpoint invariant. `validExecution_segment` obtains an exact subrun over the identical committed memory image from any chosen interval of a `ValidExecution`.

`Contract` quantifies over every committed image, start and result at an exact segment length. `Contract.then` composes a callee and continuation through `Semantics.run_prefix`; `Contract.consequence` transports assertions. `FunctionContract` summarizes all successful segment lengths that reach a specified return cutpoint. `functionContract_of_vc` certifies that summary, and `FunctionContract.call` applies it across an actual exact-run split and a verified continuation. Reaching the return cutpoint must be established by the caller's control-flow argument. Neither termination nor existence of a successful execution is asserted. The fixed memory image preserves write-once aliasing across calls.

## Packing slice

[Packing.lean](../LeanVmSecurity/Recursion/Guest/Translation/Packing.lean) gives functional mirrors with the hinted low limb as an explicit arbitrary argument. `canonicalLimbs_sound` proves the returned lanes equal `ofK (word.limb 0)` and `ofK (word.limb 1)`, and the top limb is zero. `assertCanonical_sound` proves canonicality and a zero result. `pack64x2_sound` proves equality with `E.ofLimbs` and a zero top limb. The tower constants and their cancellation are proved in the kernel.

[Bindings.lean](../LeanVmSecurity/Recursion/Guest/Translation/Bindings.lean) checks the actual instructions at all selected PCs against the full `Pinned.program`. [Slice.lean](../LeanVmSecurity/Recursion/Guest/Translation/Slice.lean) discharges their VCs and applies `vc_sound` through both proof layers:

| Guest helper | Deployed instruction interval | End-to-end theorem | Result |
| --- | --- | --- | --- |
| `assert_canonical` | `[17401, 17409)` | `assert_correct` | Input is canonical, output cell is zero, and the compiler ABI return PC/frame are restored |
| `canonical_limbs` | `[23420, 23423)` | `canonical_correct` | First inline occurrence in `verify_tables`; exposes exactly the two input limbs and falls through to PC 23423 |
| `pack64x2` | `[58056, 58061)` | `pack_correct` | First inline occurrence in `verify_sub`; writes the exact canonical two-limb cell and falls through to PC 58061 |

The intermediate bytecode-to-mirror results are `assert_vc`, `canonical_vc` and `pack_vc`; `assert_contract` packages the complete standalone checker as a call contract. `canonical_correct` requires its caller's cached zero at frame offset 285 and inverse constant at offset 2139, as well as the input read at offset 8. The inline result cells are 5957 and 5959. The complete `verify_tables` caller must establish those cached constants. The pack result is frame cell 21, from argument cells 60 and 61. Only the selected inline occurrences are certified; their other expansions remain inventory obligations.

`verify_merkle_path` has no emitted instructions in the deployed program, so it cannot supply a deployed-bytecode slice. The actual Merkle paths use `walk_window`, `walk_path` and opening helpers. `g_power_of_word` has a standalone 48-instruction body and remains an arithmetic bridge obligation.

[GuestTranslation.lean](../tests/LeanVmSecurityTests/GuestTranslation.lean) runs the complete standalone checker in the existing executable semantics against the full pinned program. It accepts a canonical input and rejects wrong low-limb advice, a nonzero top limb, non-base-field advice and insufficient fuel. The executable semantics already has a kernel-checked equivalence with the reference semantics. These tests demonstrate a successful concrete checker execution in addition to the universal partial-correctness proofs.

## Artifact generation and native trust

Run `python3 tests/rust/generate-guest-translation.py /path/to/leanMultisig-9d8bce8`. The input must be a clean checkout at the exact revision. The generator copies it to a fresh `/tmp` directory and deletes that copy on exit. Compiler instrumentation exports function ranges, source lines, function-entry references and shared jump-table dispatch targets; it does not change lowering or assembled instructions. The source call graph retains inline calls. The compiled graph includes specializations and recursive loop helpers; edges are compiler entry references and possible dispatch targets, rather than a dynamic execution profile.

The generator compares all 67,108,864 production tensor bytes with the existing aggregation fixture. It independently re-encodes every exported raw instruction, including all sixteen tensor slots and padding, and compares that complete byte image again. The tensor's SHA-256 is `eed1c0a1d9dc19909b2a8069813b9e0ad17a9084ecd56aa0918894f0bc4b7305`; the raw instruction text's SHA-256 is recorded in [manifest.json](../tests/fixtures/guest-translation/manifest.json). These are artifact provenance checks. The Lean proof uses the complete imported instruction constant, without a hypothesis asserting that its slices match.

`native_decide` is confined to `Pinned.parsed_checked` (the complete export parses and has 488,806 instructions) and `bindings_checked` (all sixteen selected instructions equal the full program at their resolved PCs). The VC soundness, contract composition and mirror-to-specification proofs use ordinary kernel-checked reasoning. Concrete-program slice theorems inherit the two native checks.

Lean 4.35 records these native checks as the two private axioms ending in `Pinned.parsed_checked._native.native_decide.ax_1_1` and `bindings_checked._native.native_decide.ax_1_1`, rather than as a global `Lean.ofReduceBool`. [The axiom audit](../tests/LeanVmSecurityTests/Axioms.lean) lists both exact axiom names and all 19 permitted dependent declarations, including generated proof artifacts and the native axiom declarations themselves. Its public dependent declarations are `Pinned.parsed_checked`, `Pinned.program`, `bindings_checked`, `fetch_assert`, `fetch_canonical`, `fetch_pack`, `canonical_vc`, `pack_vc`, `assert_vc`, `canonical_correct`, `pack_correct`, `assert_correct` and `assert_contract`. Every other imported library declaration must use only `propext`, `Classical.choice` and `Quot.sound`; the audit also rejects stale allowances. No existing application theorem acquires a native dependency merely by importing this development.

## Statement and specification boundaries

The execution-to-application target is the statement actually decoded from guest memory: its public input must equal the VM input, and `GuestChecks` must refer to that decoded statement. Universal assertions about other typed preimages of the same hash cannot establish positional coverage. The definition of `GuestCorrect` and the headline theorem statements are outside this translation slice.

Two source-level discrepancies require resolution before the decoded-statement hash obligation can be proved with the current `Statement` and reader. These observations identify proof blockers; they are not a formally constructed full-execution counterexample.

- **Claim order:** guest `claim_list_digest` (source line 4039) hashes claims in memory order. `main` explicitly leaves strict ordering of published claims to the outer verifier (line 4460). `Recursion.claimListBytes` sorts its input before hashing. A decoded list with unrestricted guest order therefore does not automatically hash to `Statement.publicInput`, and `GuestReader.decodeEvents` recomputes the sorted digest. The semantic statement must preserve the actual ordered preimage, or an appropriate boundary must establish ordering; permutation invariance of the current Lean digest cannot justify the guest's ordered-byte hash.
- **Program IV:** `main` obtains `fs_seed` from advice (lines 4453–4455), propagates those words into child and own statement hashes, and compares the own hash to public memory (lines 4578–4581). There is no guest equality check against the pinned program IV. `Statement.preimage` instead uses `Transcript.programIV setup.bytecode`; `GuestReader.decodeEvents` rejects an advised seed differing from that IV. A statement decoded from arbitrary valid executions must account for the actual advised IV, or the execution domain must justify its equality with the fixed IV. Root acceptance and collision resistance concern a separate binding argument.

Other correspondences remain explicit proof obligations:

- Statement serialization must include the production even-scalar padding of deferred point/value words. The guest's `statement_digest` zero-pairs its final scalar, matching the modeled Rust padding; this still needs a mirror proof through Keccak cells.
- Signature advice is expanded field data. XMSS/SPHINCS proofs must show every reconstruction guard in the reader follows from the guest's constraints, with exact little-endian index/counter bytes, hash domains, address fields and bottom-first layer order. Host hint generation alone cannot prove this. The already ported `Signatures.{Xmss,Sphincs}.Scheme` and `Signatures.Verify` definitions are reusable; the upstream SUF-CMA game proofs are separate from deterministic verifier correspondence.
- Range and bit-decomposition helpers must use polynomial-basis `K.ofBits` constants. Characteristic-two natural-number casts do not represent integer weights. Merkle selection helpers need the bit/range preconditions actually proved by their callers; a raw helper does not establish Booleanity merely by selecting an address.
- Coverage must retain every supporting occurrence, its distinct matching slot, both scheme regions and all published/extra slots. Source count/range checks and write-once memory must justify this independently of digest binding.
- The leaf's hinted bytecode value is not checked by the guest. The leaf obligation is its zero carried point; native root checking and recursive debt discharge supply truth of its value. A nonleaf must replay the exact fresh-before-carried batching transcript.
- Nonempty direct DA needs a concrete specification bridge for the dual-code membership check. `GuestReader.interface.DaChecked` is a decoding predicate for the exposed claim, not an independent leanDA soundness theorem. Inherited DA exposes an unchanged digest and can lack a root preimage.

The upstream `formal/lean_xmss/LeanXmss/{Scheme,Bytes,Statement}.lean` and `formal/lean_sphincs/FORS/{Scheme,Statement}.lean` are useful sources for deterministic address/byte lemmas and already ported scheme definitions. The larger upstream security developments reason about random-oracle unforgeability; they do not certify this guest's expanded-advice ISA implementation. The inventory's per-helper person-day estimates cover deterministic correspondence, not a new signature-security proof.

## Checking costs

On server `main`, 2026-11-09, each module was checked afresh with cached imported dependencies using `systemd-run --user --scope -p MemoryMax=12G -- /usr/bin/time lake env lean FILE`. The single-run wall times include Lake startup, elaboration, kernel checking and the concrete native checks where applicable. The host had competing workloads; these are checking costs, not optimization benchmarks.

| Module | Seconds | Peak RSS (KiB) |
| --- | ---: | ---: |
| `VC` | 7.92 | 1,440,716 |
| `Packing` | 7.79 | 1,437,468 |
| `Program` | 11.02 | 1,515,072 |
| `Bindings` | 13.35 | 1,540,636 |
| `Slice` | 11.24 | 1,502,544 |

Routine validation uses `systemd-run --user --scope -p MemoryMax=12G -- lake build` and `systemd-run --user --scope -p MemoryMax=12G -- lake build LeanVmSecurityTests`. The latter includes the full axiom audit and the deployed-bytecode rejection regressions. Artifact regeneration additionally checks the entire compiler bytecode twice as described above.

The validation worktree has the pre-existing local dependency edit `CompStark/Pcs/TiledInduction.lean` at pinned CompStark HEAD `1e4ccdc1be152ec0334ac79fe7e3c1bf5a08f9fe`. Validation used that existing dependency state; the translation changes do not edit it.

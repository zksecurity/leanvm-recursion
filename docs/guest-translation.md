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

[guest-certificate-export.rs](../tests/rust/guest-certificate-export.rs) instruments the pinned compiler's lowering in that disposable copy. Its deterministic [certificate.jsonl.gz](../tests/fixtures/guest-translation/certificate.jsonl.gz) records specialized/generated function bodies and argument/return widths, statement entry/exit cutpoints with unique identities and enclosing statements, inline entry/exit identities and name stacks, exact `Const` substitutions, runtime-loop helper names and capture order, frame-map deltas, final function ranges, backpatched IR instructions and jump-table targets. Bindings retain scalar/stack offsets, constant limbs, symbolic address bases/exponents/runs and independent integer readings. Each fixed-point compilation resets the export, leaving the final instance graph. The serializer supplies untrusted data; these records are not Lean translation certificates accepted by `validate`.

[certificate-summary.json](../tests/fixtures/guest-translation/certificate-summary.json) records export consistency checks: every range and instruction position, nested statement/inline identities, ABI argument offsets, frame bounds, contiguous dispatcher slots and the main bindings at the concrete reader offsets. The manifest pins both compressed events and summary. These checks establish extraction accounting only; whole-function translation coverage remains **0/992**. The scalar validator's soundness theorem does not acquire premises from the exporter.

`native_decide` is confined to the full-corpus diagnostic described below and the Phase 1 checks `Pinned.parsed_checked` (the complete export parses and has 488,806 instructions) and `bindings_checked` (all sixteen selected instructions equal the full program at their resolved PCs). The VC soundness, contract composition and mirror-to-specification proofs use ordinary kernel-checked reasoning. Concrete-program slice theorems inherit the two native checks.

Lean 4.35 records the Phase 1 native checks as the two private axioms ending in `Pinned.parsed_checked._native.native_decide.ax_1_1` and `bindings_checked._native.native_decide.ax_1_1`, rather than as a global `Lean.ofReduceBool`. [The axiom audit](../tests/LeanVmSecurityTests/Axioms.lean) lists both exact axiom names and all 19 permitted dependent declarations, including generated proof artifacts and the native axiom declarations themselves. Its public dependent declarations are `Pinned.parsed_checked`, `Pinned.program`, `bindings_checked`, `fetch_assert`, `fetch_canonical`, `fetch_pack`, `canonical_vc`, `pack_vc`, `assert_vc`, `canonical_correct`, `pack_correct`, `assert_correct` and `assert_contract`. The source diagnostic certificate adds its exact generated axiom and `Dsl.Pinned.diagnostics_checked` to these permissions; it certifies corpus accounting and unsupported-control diagnostics, not source translation. Every other imported library declaration must use only `propext`, `Classical.choice` and `Quot.sound`; the audit also rejects stale allowances. No existing application theorem acquires a native dependency merely by importing this development.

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
| `Dsl.Pinned` (full-corpus diagnostics and kernel rejection theorem) | 11.72 | 1,552,688 |

Routine validation uses `systemd-run --user --scope -p MemoryMax=12G -- lake build` and `systemd-run --user --scope -p MemoryMax=12G -- lake build LeanVmSecurityTests`. The latter includes the full axiom audit and the deployed-bytecode rejection regressions. Artifact regeneration additionally checks the entire compiler bytecode twice as described above.

The validation worktree has the pre-existing local dependency edit `CompStark/Pcs/TiledInduction.lean` at pinned CompStark HEAD `1e4ccdc1be152ec0334ac79fe7e3c1bf5a08f9fe`. Validation used that existing dependency state; the translation changes do not edit it.

## Source syntax and scalar validation

[Dsl/Ast.lean](../LeanVmSecurity/Recursion/Guest/Translation/Dsl/Ast.lean) represents the pinned parser's expressions, statements, source lines, parameter shapes, `Const` templates, inline annotations and top-level arrays. [Dsl/Source.lean](../LeanVmSecurity/Recursion/Guest/Translation/Dsl/Source.lean) contains all 120 functions and 85 constant arrays before specialization, inlining and loop lowering. The generator instruments `compile` to export the AST after production placeholder substitution; fixed-point compilation exports the final AST. `tests/rust/guest-source-export.rs` is an untrusted serializer. The manifest includes the generated source AST's SHA-256. Importing this syntax supplies no compiler-correctness claim.

[Dsl/Semantics.lean](../LeanVmSecurity/Recursion/Guest/Translation/Dsl/Semantics.lean) defines mutually inductive `Eval`, `Args`, `Scalars`, `Parameters`, `Invoke`, `Statement`, `Block`, `Loop` and `Unroll` judgments. `Main ast read` means invocation of the actual named `main` with no arguments and no results. Functions execute their bodies, including inline calls; ordinary stack-buffer parameters transfer all contents, while inline parameters preserve buffer aliases. Static integer readings are separate from field values. Runtime loops advance by multiplication by `g` with iteration-local bindings; static unrolls retain body bindings. Buffers use the same immutable image as the VM. Allocation supplies advice without a freshness assumption, stores assert existing contents, and hint implementations assert no correctness of their values. Keccak calls use the full permutation, ordinary byte padding or overwrite duplexing, with concrete output-cell constraints.

[Dsl/Substitution.lean](../LeanVmSecurity/Recursion/Guest/Translation/Dsl/Substitution.lean) substitutes `Const` arguments, unroll counters and comprehension counters in the syntax. Substitution processes a rebinding's initializer and then stops at that binding; match variable targets remain binders, indexed targets retain their substituted uses, and nested counters shadow outer substitutions in their bodies. `specializeBody` resolves arguments from the caller's environment and substitutes constants in parameter order. Unroll counters do not create persistent environment bindings. The regression target covers each of these scope boundaries. Semantics for constructs outside the checked fragment still need correspondence proofs against their compiler lowering.

[Dsl/Constraints.lean](../LeanVmSecurity/Recursion/Guest/Translation/Dsl/Constraints.lean) checks finite equality derivations from instruction premises. `Equation.Holds` requires successful evaluations of both operands with the same value. `EqualityProof.check_sound` proves congruence, transitivity, symmetry and constant evaluation sound; unreadable operands cannot prove equality. `instructionEquation_sound` extracts equalities from successful XOR, multiplication, constant-write and cell-dereference instructions. Register-write dereferences, jumps and Keccak instructions supply no equality through this extraction function; they require their own source rules.

[Dsl/Assertions.lean](../LeanVmSecurity/Recursion/Guest/Translation/Dsl/Assertions.lean) encodes scalar source literals, variables, generator powers, addition and multiplication. `encode_sound` connects defined symbolic terms to source expression evaluation. `validateAssertion_sound` proves an accepted equality assertion actually executes successfully in the source semantics, provided the source-variable interpretation and executed-instruction premises hold.

[Dsl/Validator.lean](../LeanVmSecurity/Recursion/Guest/Translation/Dsl/Validator.lean) defines the computable `validate : Ast → Program → Certificate → Bool`. Its supported source body consists of scalar advice, scalar lets, equality assertions and a final bare return. A certificate supplies a nonjump instruction prefix and a derivation for each source clause. `checkPrefix` binds every supplied instruction to its actual program slot and excludes early halting. `prefixEquations_sound` proves that every successful reference run to the final pair executes the prefix and establishes all its extracted equalities. `checkBlock_sound` executes every supported source statement; `checkMain_sound` invokes the checked source main.

The kernel-checked soundness theorem is:

```lean
validate_sound (ast : Ast) (prog : Program) (cert : Certificate)
    (checked : validate ast prog cert = true) (input : PublicInput) (trace : Trace prog)
    (valid : ValidExecution prog input trace) : Main ast trace.image.read
```

This is a conservative scalar fragment. It does not implement the requested whole-guest translation validator. Buffer bindings, integer specialization, inline-instance maps, control-flow joins, calls and returns, loop cutpoints, jump-table dispatch, range/membership assertions and source-precompile lowering need further checking rules and soundness proofs. The semantic definitions for these source constructs are not translation proofs. The certificate does not contain the requested compiler-extracted variable, inline or loop maps.

## Full-corpus diagnostics and unsupported cases

[Dsl/Pinned.lean](../LeanVmSecurity/Recursion/Guest/Translation/Dsl/Pinned.lean) imports every compiled range from [ranges.txt](../tests/fixtures/guest-translation/ranges.txt). Its single `diagnostics_checked` native check verifies all 488,806 emitted instructions are covered by exactly 992 contiguous, nonempty ranges, imports all 120 source functions and 85 arrays, and scans every range for jumps. Exactly 991 ranges contain jumps. The sole range without a jump is `__jump_tables`, the 16,555-instruction initializer at PC zero; binding its writes to source dispatch remains an obligation. Names, entries, sizes, jump counts and the first jump PC for every unsupported range are in [validator-coverage.json](../tests/fixtures/guest-translation/validator-coverage.json); none is counted as validated. This report classifies unsupported features and does not assert per-range source simulation.

`main_lookup` identifies the imported source main. `main_unsupported` proves, in the kernel and for every program and certificate, that the scalar validator rejects that main: its first statement allocates `StackBuf(8)`, which the scalar encoder rejects. **Whole-guest translation coverage is therefore 0/992 ranges.** The native result is exhaustive corpus diagnostics, not an acceptance certificate, and supplies no execution-to-source theorem for the pinned guest. The Phase 1 occurrence proofs remain necessary.

The native audit admits exactly the private axiom generated for `Dsl.Pinned.diagnostics_checked` and that theorem itself, in addition to the two Phase 1 axioms and their 19 declaration permissions. The resulting exact allowlist has three generated native axioms and 21 permitted dependent declarations. `validate_sound`, `checkBlock_sound`, `encode_sound`, `EqualityProof.check_sound`, the source semantics and `main_unsupported` have no native dependency.

[GuestDsl.lean](../tests/LeanVmSecurityTests/GuestDsl.lean) exercises a nontrivial accepted scalar program and rejects missing premises, changed advice bindings, reversed equalities, mismatched transitivity, unsupported division, overflowing literals and unbound source variables. Its scalar-program correctness theorem applies the universal validator soundness theorem using a kernel-computed acceptance proof.

The full `LeanVmSecurityTests` target, including the exact axiom audit, builds successfully with all 5,015 jobs. This establishes the implemented fragment's regressions and proof checking; it does not turn the corpus diagnostics into source translation acceptance.

## Semantic obligations for extending validation

Field division requires particular care. The source semantics requires a nonzero denominator. The pinned compiler's `FieldDiv` lowering emits only `quotient * denominator = numerator`; `0 / 0` therefore admits arbitrary quotients in VM constraints. Its AST comment claims rejection of `0 / 0`, while the lowering comment describes the actual weaker relation. A division translation rule must establish nonzeroness from available constraints rather than rely on witness-generation inversion. This observation is not a counterexample to a complete valid aggregation execution.

`GuestDsl.division_constraint_zero` and `GuestDsl.division_zero_rejected` kernel-prove the local distinction: quotient one satisfies the multiplication constraint with zero numerator and denominator, while strict source division has no evaluation there. Thus a rule translating that multiplication instruction directly to strict division would be unsound.

Source Keccak with a partial final cell also requires proof that unused bytes are zero: the source byte hash truncates at the declared length, whereas the compiler absorbs the complete cell after XORing padding. The pinned compiler documents that this zero-tail condition is not enforced by the precompile alone. Canonical top limbs and the exact even/odd layout transitions must also be derived from the executed Keccak constraints.

A full validator needs a source-control continuation at each bytecode cutpoint, with a proved simulation that preserves source environments on both branch successors, restores the correct call frame at returns and threads runtime-loop captures. The untrusted certificate must record source statement identities, complete inline stacks, `Const` substitutions, variable bindings, loop cutpoints and all dispatcher targets. Certificate checks must establish source coverage as well as actual instruction bindings. Neither line metadata nor matching instruction counts establishes that correspondence.

The source `Main` judgment existentially selects buffer allocations in the shared image. The whole-program result must additionally preserve the checked allocation and ABI interpretation, including the public-input run and every reader-visible allocation. Existence of a source execution somewhere in that image does not by itself identify those runs with `GuestReader`'s offsets. These bindings belong in the simulation invariant and its exported execution witness before the layer-2 reader composition can use it.

## Empty-allocation reader boundary

The pinned guest leaves unused heap-pointer advice unconstrained when its logical region is empty. `GuestReader.decodeMemory` nevertheless calls `Memory.pointer` for both claim tables, coverage and child transports before checking whether any record uses them. That requires a bounded base-field generator power even for an empty region. Allocation hints supply no such VM constraint, and the source `Eval.heap` and `Eval.heapDyn` rules correctly permit arbitrary scalar pointers.

[GuestAllocation.lean](../tests/LeanVmSecurityTests/GuestAllocation.lean) reproduces this discrepancy on the existing aggregation `left` fixture. Its accepted baseline has two published XMSS claims and no SPHINCS claims. A checked replay identifies the copy-equivalence component of the main SPHINCS table pointer: cells `[54, 17846, 17942, 20629, 30587, 30601]`. Replacing all six by `E.ofLimbs 0 1 0` leaves the public-input cells unchanged. `GuestReader.events` accepts the complete changed program replay and returns 317 advice events, while decoding those events with `GuestReader.decodeMemory` rejects with `non-base-field generator power`. The original replay executes 19,845 cycles. This is an executable fixed-image counterexample using the existing checked replay, not a new kernel theorem constructing `ValidExecution`.

Run `systemd-run --user --scope -p MemoryMax=12G -- lake build guestAllocationFixture`, then `systemd-run --user --scope -p MemoryMax=12G -- .lake/build/bin/guestAllocationFixture`. The executable checks baseline decoding, successful changed-image replay, unchanged public input and the exact reader error. It adds no native proof axiom.

The reader composition requires count-aware region decoding: return an empty claim/coverage/child region at zero logical capacity without resolving its unused pointer, and resolve pointers for actual nonempty reads. The simulation witness must still bind the exact frame offsets, scalar pointer values and public-input run; bounded-address facts belong to used regions. Requiring all allocation hints to yield bounded pointers would strengthen the execution hypothesis beyond VM constraints. With unconditional empty-region pointer checks, the requested universal reader binding cannot follow from valid execution; the reader boundary needs this design change before the whole-program invariant can target it.

## Specification proof areas after full translation validation

The specification endpoint is `(guest.read stack).statement.publicInput = input ∧ GuestChecks guest stack`, using ordered claim lists and the advised IV carried by the decoded statement. The following estimates are person-days for deterministic source-semantics-to-specification proofs, assuming a completed whole-guest translation checker. Shared arithmetic, memory and encoding lemmas are accounted for once; the estimates do not include signature-security or leanDA-availability theorems.

| Specification area | Main obligations | Person-days |
| --- | --- | ---: |
| Field and exponent encodings | Canonical limbs, bit/digit reconstruction, bounded pointers and integer/field readings | 5–10 |
| Keccak and transcript | Byte padding, cell layouts, overwrite duplex, scalar packing and cursor order | 8–15 |
| Merkle, PCS and deferred verifier | Query/cap authentication, WHIR configuration, openings, terminal claims and exact emitted bytecode value | 35–60 |
| Bus, instruction tables, Keccak GKR and ring switching | Compressed rounds, selector placement, algebraic claims and verifier composition | 25–45 |
| XMSS | Expanded advice to exact bytes, WOTS/address/Merkle reconstruction and the ported byte verifier | 10–18 |
| SPHINCS | Expanded advice to exact bytes, FORS/WOTS/hypertree reconstruction and the ported byte verifier | 12–22 |
| Coverage | Every supporting occurrence, distinct matching slots, both regions and every published/extra slot | 8–14 |
| Ordered statement hashing | Exact claim bytes in given order, advised IV, DA digest, even-scalar padding and equality to public memory | 6–10 |
| Batching and leaf | Fresh-before-carried transcript, compressed sumcheck, output claim and the leaf zero-point arm | 8–14 |
| DA | Direct dual-code membership bridge and unchanged inherited digest | 10–18 |
| Decoding and main composition | All reader reconstruction guards and assembly of decoded-statement `GuestChecks` | 8–14 |

The unfinished layer-1 work precedes these proofs: consuming the extracted compiler certificates, scalar/buffer environment interpretation, verified specialization and unrolling, call/return and loop simulation, precompile lowering, and one successful acceptance check over the complete pinned program. Whole-program acceptance is a separate deliverable from the diagnostic certificate. The empty-allocation reader boundary must also be resolved for the exported execution witness to compose with the reader.

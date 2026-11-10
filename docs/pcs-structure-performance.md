# Occupied induction and survivor loops

The comparison uses LeanVM main `35331e931c8ace47181edb20479a9b8c26908705` and the full-native, one-worker Rust reference at `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Rust phase denominators come from the [counter audit](prover-counter-audit.md), including its independent thread-coverage check. The [phase capture](pcs-structure-phases.json) records three complete proofs per fixture with inherited counters installed before exec, acknowledged phase boundaries, CPU 5, executable hashes and dependency manifests. Every measured proof checks complete Rust-byte identity and certified acceptance. PCS includes its child intervals; parent and child rows must not be added. The main phase column reuses the audit’s Lean capture at `d218d08`: Lean production sources and CompStark library sources are identical to `35331e9`; the intervening changes concern reference tooling and documentation. The gate comparison independently measures every entry against the fetched main baseline.

## Changes and generated C

Occupied sparse butterflies retain their physical byte array inside each block. Bounded native word reads and writes replace generic packed-buffer accesses, and fixed block bases and spans use machine addresses. The compact normalized rows, occupied windows and high strips are retained. Scalar CLMUL products replace per-block prepared multiplication tables and indirect multiplier callbacks. Replica collapse uses the same native buffer accessors to materialize its sums. Each compiler substitution has a kernel-checked equality with the existing packed-buffer definition, including unrestricted query duplication and non-machine-addressable specification inputs.

Tensor survivor preparation scatters each point contribution into its low-pattern accumulator once per high block. The filtered-sum definition scans every point for every pattern; keyed scatter removes that repeated work. Its refinement proves every pattern's complete field sum, including duplicate keys. Introduction accumulation maps directly over the retained array, removing two input vector materializations while preserving default-padded input reads. Later fold/message rounds share challenge preparation and reuse the survivor loop's twelve unreduced scalar accumulators; polynomial reduction occurs at the message boundary.

Packed extension-weight storage alone increased the dense mixed-dot kernel from 22.694M to 27.740M instructions across SET/Fibonacci. Native word loads reduced that to 23.207M, still above main. The published candidate retains main's extension-weight representation. The [native-weight experiment](pcs-structure-native-functions.json) and [packed experiment](pcs-structure-packed-functions.json) retain the measured counts; neither representation change is included in the implementation.

The [function capture](pcs-structure-final-functions.json) counts inclusive hardware instructions on the calling thread at GDB entry/return for the synchronous selected kernels. Complete-proof phase counters independently include all process threads. Raw Lean records cover four proofs; tables divide them by two for one SET/Fibonacci pair. Caller stacks exclude the separate dense-lane differential replay from production later-round counts. Recursive `windowRunCached` totals count nested invocations and are omitted from additive breakdowns. Historical native Callgrind rows are explicitly identified; their simulated instruction attribution is separate from the audited hardware phase counters. [The C census](pcs-structure-census.json) joins emitted loop sites to measured functions, follows the generated call graph and excludes return-only constructors. Site counts are static, not a count of dynamic allocations.

## Remaining instruction mix

Rust's `transpose_window` switches from occupied blocks to complete local stages when its frontier becomes dense. Lean's cached path still filters complete-domain block lists separately for each window/stage. `windowStripInput` and final strip materialization traverse each coordinate through generic buffer construction and address decomposition. Both implementations visit three base-word pairs per cubic-extension element. Rust skips multiplication for a zero block twiddle; the retained scalar Lean sweep still executes that product. Lean assembles each packed word through two approved 32-bit native accesses, while Rust uses direct 64-bit loads and stores. These costs remain after removing butterfly callbacks and boxed loop state; the measured sparse phase remains above the five-times target.

Survivor materialization retains boxed output extension values and repeatedly reconstructs point and ring weights. Rust's `fold_all_lanes` streams cache-resident blocks into packed outputs and uses its shared point tables. Coefficient scatter removes repeated preparation sums, while the per-survivor weight reconstruction retains its existing implementation. The phase table separates that improvement from Basis projection itself.

Bus implementation is unchanged. Basis stack decoding uses `Commit.readWordPacked`, whose equality proof preserves complete and partial words. A complete word is read through two bounded approved 32-bit native loads instead of eight byte-fold steps. The projected matrix itself is unchanged. The function capture includes bus quartic messages, child folds, endpoint messages and the Basis point matrix. Bus messages already retain scalar accumulators and packed input planes; branch-returned field products and folds still cross boxed extension-record boundaries. The point-matrix loop already uses machine input loads and deferred scalar reduction; the complete Basis interval also includes binary projection, materialization and preparation. The census ranks these residuals without assigning an unmeasured callee its caller's instruction count. No retained change raises those phase ceilings. A concrete-zero compiler substitution increased the small shared survivor fixture above its 0.5% tolerance and was removed; the small fixture and complete production proofs are checked independently. A separate branch-local point-loop experiment also failed to improve that fixture and is not retained.

## Validation

The candidate pins published CompStark `1e4ccdc1be152ec0334ac79fe7e3c1bf5a08f9fe` and retains CompPoly `14330de845bfeea480f865b5fb71c5e728ccee98`. Shared and LeanVM full `lake test` pass, including the axiom audits, complete proof-byte identity and certified acceptance on SET and Fibonacci. The shared three-run baseline and clean push hook cover 116 entries; the [shared gate capture](pcs-structure-shared-gates.json) also records a rejected 0.54% small-fixture sample, its three unchanged focused rechecks and the passing full hook. The [LeanVM capture](pcs-structure-gates.json) retains three full suites and compares actual medians against all 49 main entries before baseline clamping. No existing ceiling or tolerance increases. The [source and test record](pcs-structure-validation.json) joins the final phase, function and gate executable hashes. Every retained compiler substitution has a kernel equality; no externs are added.

## Reproduction

Run `python3 scripts/profile-pcs-structure-phases.py docs/pcs-structure-phases.json` for three inherited-counter complete-proof samples. Run `python3 scripts/profile-pcs-structure.py docs/pcs-structure-final-functions.json` with GDB available for the inclusive function capture, then `python3 scripts/census-gkr-c.py docs/pcs-structure-final-functions.json docs/pcs-structure-census.json`. The profilers build through the required 12 GiB systemd scope; source changes during a function capture fail the run. Raw debugger output, FIFOs and temporary phase directories are deleted after counters and conformance output are recorded. `scripts/perf-gate --update` validates every entry against fetched main before ratcheting; `lake test` runs the complete conformance, proof and final gate checks under the same systemd scope.

## Complete production phases

Millions of inherited hardware instructions. Each fixture uses three complete proofs. Rust uses the audited full-native one-worker intervals; OOD and grinding use the audit’s explicit spans. The PCS row includes its child phases.

### SET

| Phase | Main M | Candidate M | Change | Native Rust M | Candidate / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 684.246 | 684.259 | +0.0% | 155.400 | 4.40× |
| Bus | 677.111 | 677.180 | +0.0% | 80.956 | 8.36× |
| Tables | 40.446 | 40.446 | +0.0% | 5.482 | 7.38× |
| Keccak GKR | 1059.895 | 1059.902 | +0.0% | 217.592 | 4.87× |
| PCS inclusive | 2826.819 | 2549.981 | -9.8% | 502.253 | 5.08× |
| Ring switch | 2.467 | 2.467 | -0.0% | 0.851 | 2.90× |
| Basis | 720.684 | 607.926 | -15.6% | 88.819 | 6.84× |
| Initial lanes | 236.508 | 178.613 | -24.5% | 12.520 | 14.27× |
| WHIR commitments | 390.674 | 390.714 | +0.0% | 101.024 | 3.87× |
| OOD | 5.767 | 5.767 | +0.0% | 1.036 | 5.57× |
| Grinding | 1151.759 | 1151.759 | +0.0% | 235.418 | 4.89× |
| Authentication | 26.679 | 26.678 | -0.0% | 50.615 | 0.53× |
| Induction | 239.807 | 145.161 | -39.5% | 5.362 | 27.07× |
| Introductions | 18.367 | 10.890 | -40.7% | 1.090 | 9.99× |
| Later rounds | 14.802 | 10.644 | -28.1% | 1.149 | 9.26× |
| Final | 3.712 | 3.683 | -0.8% | 3.306 | 1.11× |

### Fibonacci

| Phase | Main M | Candidate M | Change | Native Rust M | Candidate / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 684.698 | 684.721 | +0.0% | 155.465 | 4.40× |
| Bus | 748.626 | 748.615 | -0.0% | 94.156 | 7.95× |
| Tables | 58.345 | 58.353 | +0.0% | 8.230 | 7.09× |
| Keccak GKR | 1059.712 | 1059.713 | +0.0% | 217.817 | 4.87× |
| PCS inclusive | 3042.869 | 2773.271 | -8.9% | 532.047 | 5.21× |
| Ring switch | 2.467 | 2.467 | +0.0% | 0.850 | 2.90× |
| Basis | 752.868 | 634.047 | -15.8% | 88.670 | 7.15× |
| Initial lanes | 238.269 | 192.496 | -19.2% | 12.320 | 15.62× |
| WHIR commitments | 390.695 | 390.722 | +0.0% | 101.024 | 3.87× |
| OOD | 5.733 | 5.734 | +0.0% | 1.036 | 5.54× |
| Grinding | 1332.873 | 1332.874 | +0.0% | 264.270 | 5.04× |
| Authentication | 26.737 | 26.738 | +0.0% | 52.054 | 0.51× |
| Induction | 241.677 | 146.952 | -39.2% | 5.329 | 27.57× |
| Introductions | 18.341 | 10.867 | -40.8% | 1.090 | 9.97× |
| Later rounds | 13.904 | 11.089 | -20.2% | 1.149 | 9.65× |
| Final | 3.709 | 3.688 | -0.6% | 3.197 | 1.15× |

## Inclusive functions

Millions of instructions for one SET/Fibonacci pair. Rows overlap and must not be added. Lane preparation baselines use the unchanged lane sources in the scalar-induction experiment; its provenance caveat is retained in that artifact. Bus baselines use the unchanged bus sources in `gkr-packed-functions.json`, whose raw two proofs already form one fixture pair. The [final source check](pcs-structure-validation.json) verifies that gate, phase and function executables agree and every measured code source matches the final checkout; publishing the gated dependency changes only the function capture’s two package pins. A dash means no matching native function interval was captured. Native function denominators are diagnostic historical counters with the scopes below, separate from the audited phase counters.

| Function | Main M | Candidate M | Change | Native Rust M / scope | Candidate / Rust |
| --- | ---: | ---: | ---: | --- | ---: |
| Sparse induction entry | 445.739 | 256.391 | -42.5% | 7.430; occupied window/strip closures, excludes setup | — |
| Occupied low windows | 242.947 | 128.362 | -47.2% | — | — |
| High strips | 135.767 | 23.698 | -82.5% | — | — |
| Dense induction entry | 35.647 | 35.644 | -0.0% | 1.372; Rust induce_basis | 25.98× |
| Dense mixed dot | 22.694 | 22.692 | -0.0% | — | — |
| Prepare survivor weights | 162.726 | 59.040 | -63.7% | — | — |
| Materialize survivors | 150.455 | 150.454 | -0.0% | 20.264; Callgrind fold_all_lanes survivor closure, differs in setup scope | — |
| Finish initial lanes | 342.258 | 238.562 | -30.3% | — | — |
| All initial lanes | 409.715 | 306.036 | -25.3% | — | — |
| Fused later fold/message | 13.831 | 6.828 | -50.6% | 2.212; fold_and_msg_lsb closure | 3.09× |
| Production later rounds | 26.307 | 19.311 | -26.6% | — | — |
| Standalone lane folds | 27.546 | 27.619 | +0.3% | 2.545; Callgrind fold_blocks | 10.85× |
| Standalone lane messages | 6.759 | 6.759 | -0.0% | 2.158; Callgrind round_msg_blocks | 3.13× |
| Bus quartic messages | 159.753 | 159.751 | -0.0% | 33.482; quartic messages | 4.77× |
| Bus child folds | 156.453 | 156.453 | -0.0% | 57.775; broader fused native fold+message | — |
| Bus GKR | 663.815 | 663.719 | -0.0% | 95.317; prove_product_triple | 6.96× |

Basis decomposition is captured on the candidate:

- Preparation: 1242.007M.
- Combination: 1159.421M.
- Projected matrix: 738.770M.
- Point matrix: 260.628M.

The projected-matrix native Callgrind scope is 170.465M for the fixture pair. The main phase table is the authoritative comparison for Basis, including decoding and materialization.

## Generated C loop census

Static call sites inside cyclic control flow, excluding exit-only constructors. These are emitted-site counts, not dynamic allocations. The generic byte-addressing reference and its machine-addressed replacement are both emitted by the same build, allowing direct comparison.

| Loop | Boxed UInt64 | Constructors | Indirect apply | Nat | Boxed array |
| --- | ---: | ---: | ---: | ---: | ---: |
| Butterfly, generic byte addressing | 0 | 0 | 0 | 9 | 0 |
| Butterfly, native byte addressing | 0 | 0 | 0 | 2 | 0 |
| Replica collapse | 0 | 0 | 0 | 4 | 0 |
| Later fused fold/message | 0 | 0 | 0 | 4 | 4 |
| Point-pattern scatter | 0 | 1 | 1 | 2 | 3 |
| Point-matrix inner dot | 0 | 0 | 0 | 2 | 6 |
| Bus child-fold output | 0 | 4 | 0 | 0 | 0 |

## Every gate entry against main

Main revision: `35331e931c8ace47181edb20479a9b8c26908705`. Actual medians are compared before baseline clamping. All 49 entries pass their existing main tolerance; the committed baseline never increases a ceiling or tolerance.

| Entry | Main M | Actual candidate M | Change | Main tolerance | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| verifier/proof | 500.268 | 500.290 | +0.004% | 0.50% | Pass |
| verifier/merkle-sibling | 498.432 | 498.470 | +0.008% | 0.50% | Pass |
| verifier/zero-count-root | 174.772 | 174.788 | +0.009% | 0.50% | Pass |
| verifier-fibonacci/proof | 556.319 | 556.335 | +0.003% | 0.50% | Pass |
| verifier-fibonacci/merkle-sibling | 554.494 | 554.508 | +0.003% | 0.50% | Pass |
| verifier-fibonacci/zero-count-root | 190.626 | 190.655 | +0.015% | 0.50% | Pass |
| pcs-set/initial-commit | 684.250 | 684.250 | +0.000% | 0.50% | Pass |
| pcs-set/bus | 677.057 | 677.069 | +0.002% | 0.50% | Pass |
| pcs-set/tables | 40.446 | 40.446 | +0.000% | 0.50% | Pass |
| pcs-set/keccak | 1059.910 | 1059.941 | +0.003% | 0.50% | Pass |
| pcs-set/ring | 2.468 | 2.468 | +0.000% | 0.50% | Pass |
| pcs-set/basis | 720.603 | 607.998 | -15.626% | 0.50% | Pass |
| pcs-set/lanes | 236.511 | 178.615 | -24.479% | 0.50% | Pass |
| pcs-set/commit | 390.668 | 390.682 | +0.004% | 0.50% | Pass |
| pcs-set/ood | 5.770 | 5.770 | +0.006% | 0.50% | Pass |
| pcs-set/grind | 1151.760 | 1151.758 | -0.000% | 0.50% | Pass |
| pcs-set/open | 26.682 | 26.685 | +0.010% | 0.50% | Pass |
| pcs-set/induce | 239.541 | 145.153 | -39.404% | 0.50% | Pass |
| pcs-set/introduce | 18.366 | 10.892 | -40.692% | 0.50% | Pass |
| pcs-set/folds | 14.807 | 10.654 | -28.051% | 0.50% | Pass |
| pcs-set/final | 3.713 | 3.685 | -0.769% | 0.50% | Pass |
| pcs-fibonacci/initial-commit | 684.690 | 684.693 | +0.001% | 0.50% | Pass |
| pcs-fibonacci/bus | 748.565 | 748.570 | +0.001% | 0.50% | Pass |
| pcs-fibonacci/tables | 58.343 | 58.343 | +0.000% | 0.50% | Pass |
| pcs-fibonacci/keccak | 1059.729 | 1059.796 | +0.006% | 0.50% | Pass |
| pcs-fibonacci/ring | 2.468 | 2.468 | -0.002% | 0.50% | Pass |
| pcs-fibonacci/basis | 752.832 | 634.081 | -15.774% | 0.50% | Pass |
| pcs-fibonacci/lanes | 238.275 | 192.482 | -19.219% | 0.50% | Pass |
| pcs-fibonacci/commit | 390.702 | 390.700 | -0.001% | 0.50% | Pass |
| pcs-fibonacci/ood | 5.736 | 5.736 | -0.012% | 0.50% | Pass |
| pcs-fibonacci/grind | 1332.862 | 1332.869 | +0.000% | 0.50% | Pass |
| pcs-fibonacci/open | 26.749 | 26.788 | +0.146% | 0.50% | Pass |
| pcs-fibonacci/induce | 241.419 | 146.950 | -39.131% | 0.50% | Pass |
| pcs-fibonacci/introduce | 18.343 | 10.872 | -40.731% | 0.50% | Pass |
| pcs-fibonacci/folds | 13.908 | 11.100 | -20.192% | 0.50% | Pass |
| pcs-fibonacci/final | 3.710 | 3.689 | -0.567% | 0.50% | Pass |
| commit-setup/load | 1002.017 | 1001.941 | -0.008% | 0.50% | Pass |
| commit-setup/program | 225.124 | 225.124 | +0.000% | 0.50% | Pass |
| commit-setup/hash | 2884.613 | 2884.620 | +0.000% | 0.50% | Pass |
| extraction/inverse | 2420.816 | 2420.848 | +0.001% | 0.50% | Pass |
| extraction/candidate-image | 1914.458 | 1914.485 | +0.001% | 0.50% | Pass |
| extraction/generic-agreement | 40301.491 | 40301.860 | +0.001% | 0.50% | Pass |
| extraction/packed-agreement | 6845.010 | 6845.091 | +0.001% | 0.50% | Pass |
| extraction/dense-tensor | 233566.818 | 233569.232 | +0.001% | 0.50% | Pass |
| extraction/compressed-tensor | 2306.716 | 2306.855 | +0.006% | 0.50% | Pass |
| extraction/field-inner-product | 7154.907 | 7154.943 | +0.000% | 0.50% | Pass |
| extraction/word-inner-product | 1753.894 | 1753.894 | +0.000% | 0.50% | Pass |
| extraction/index-list | 6298.308 | 6298.315 | +0.000% | 0.50% | Pass |
| extraction/index-loop | 3512.776 | 3512.776 | +0.000% | 0.50% | Pass |

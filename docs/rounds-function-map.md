# Production rounds function map

The counters in [the baseline capture](rounds-function-baseline.json) measure the complete checked SET and Fibonacci drivers at leanvm `f364c67`, using pinned, unchanged leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Counts are millions of single-worker user-space instructions, summed across both fixtures. Linux hardware counters surround emitted functions at GDB entry and return breakpoints; unavailable or multiplexed counters reject the capture. Inclusive rows overlap and must not be added. Every measured Lean execution checks complete Rust proof bytes and certified native verifier acceptance; every Rust execution checks acceptance and its generated fixture files are compared with the repository fixtures.

Reproduce with `python3 scripts/profile-round-functions.py OUTPUT.json` after preparing `.lake/prover-reference` through the ordinary test driver. This requires Linux perf permissions, GDB with Python support, and `nm`. Every Lake invocation uses a 12 GiB systemd scope. The capture retains binary hashes, fixture metadata, emitted symbols, caller stacks and conformance output. The profiler measures instructions, not debugger wall time.

The production driver also checks dense versus factored initial lane rounds outside PCS. The PCS round/fold rows must be restricted to caller stacks containing `openBasisM`; the extra reference calls otherwise dominate their counts. Initial lanes and Basis are outside this pass. Rust's fused fold/message function includes both jobs; its inner closure is a subset, rather than an additional cost.

| Work | Lean function | Rust function | Lean M | Rust M | Ratio |
| --- | --- | --- | ---: | ---: | ---: |
| Sparse twiddle/plan setup | `sparseInductionPlan` | `AdditiveNttF64::standard (all transforms)` | 213.143 | 1.637 | 130.21× |
| Sparse transpose | `occupiedStage` | `sparse window + strip passes` | 385.968 | 7.423 | 51.99× |
| Complete sparse induction | `induceSparse` | `sparse window + strip passes (setup excluded)` | 675.202 | 7.423 | 90.96× |
| Complete dense induction | `induceDense` | `induce_basis` | 76.938 | 1.372 | 56.08× |
| Dense reconstruction subset | `splitDotRowsNative` | `induce_basis (inclusive)` | 54.711 | 1.372 | 39.88× |
| WHIR later messages + folds | `round + fold (production; lanes/OOD excluded)` | `SumcheckProver::fold (fused)` | 118.045 | 2.248 | 52.52× |
| Bus GKR | `proveGkr` | `prove_product_triple` | 3,099.849 | 95.318 | 32.52× |
| Bus message subset | `roundTailWordLoop` | `round_message_scalar + fold_and_message_scalar closures` | 1,916.119 | 91.257 | 21.00× |
| Table constraints | `proveTables` | `constraints::prove` | 211.811 | 13.547 | 15.63× |
| Keccak layers | `proveLayerM (specialized)` | `prove_layer` | 7,127.810 | 400.173 | 17.81× |
| Keccak early tensor/cofactor subset | `earlyValues` | `prove_layer (inclusive)` | 1,171.498 | 400.173 | 2.93× |

The sparse setup map is `sparseInductionPlan` against `AdditiveNttF64::standard`; Rust also uses the latter for other transforms, so its all-call total is a conservative denominator. Lean retains full-domain twiddle and multiplier arrays. Rust retains compact normalized subspace rows and three byte subset-sum tables per row. Lean's occupied stages use full-domain storage and per-stage occupied block lists; Rust's two sparse passes use occupied 1024-element windows and 16-column strips. Both use the same density dispatch criterion.

Dense induction maps to Rust's `induce_basis`. Both use split low/high tensors. Rust transposes low tensors, pads queries to eight, packs high-scaled extension weights in `Weights8`, and defers dot-product reduction. Lean's `splitDotRowsNative` computes separate base-field limb dots with query-major low tensors. `inductionFactors` evaluates cached polynomial prefixes separately; Rust's `normalized_sks_at` advances the subspace recurrence once per query.

Bus GKR maps `proveGkr` to `prove_product_triple`; Lean's `roundTailWordLoop` maps to the scalar message and fused fold/message closures. Rust additionally tracks identity-row runs and packs eight lanes. Table constraints map `proveTables` to `constraints::prove`; both group columns, delay joins, and transmit endpoint-compressed messages. Keccak maps the specialized native `proveLayerM` to `prove_layer`; the native `earlyValues` subset constructs the early ternary tensors and cofactors. Function inlining prevents assigning every Rust source helper an independent instruction count; the emitted enclosing symbols are the comparison boundaries.

## Phase baseline

These existing repeated or counter-marked phase captures give the production-workload context. PCS uses complete SET/Fibonacci proofs; bus uses Fibonacci N=50,000; Keccak uses the active fixture. Their sizes differ from the combined SET/Fibonacci function capture above. Counts are millions of user instructions.

| Phase | Lean M | Rust M | Lean / Rust | Evidence |
| --- | ---: | ---: | ---: | --- |
| SET WHIR induction | 372.400 | 5.354 | 69.56× | PCS gate; [Rust comparison](pcs-frontier-induction.json) |
| Fibonacci WHIR induction | 373.893 | 5.327 | 70.19× | PCS gate; [Rust comparison](pcs-frontier-induction.json) |
| SET later WHIR rounds | 36.463 | 1.136 | 32.10× | PCS gate; [Rust comparison](pcs-production.json) |
| Fibonacci later WHIR rounds | 39.914 | 1.136 | 35.14× | PCS gate; [Rust comparison](pcs-production.json) |
| Bus GKR N=50,000 | 6,826.148 | 279.554 | 24.42× | [Repeated bus comparison](../bench/bus-word-table.json) |
| Table constraints N=50,000 | 1,963.328 | 124.249 | 15.80× | [Repeated bus comparison](../bench/bus-word-table.json) |
| Active Keccak GKR | 4,027.690 | 291.411 | 13.82× | [Marked Keccak capture](keccak-gkr-phases-rounds-baseline.json); [Rust comparison](keccak-gkr-benchmark.json) |

## Query-local induction and challenge-fold capture

The [function capture](rounds-function-results.json) measures the source hashes recorded in that file, with CompStark `cb421fac0be4c3449418163a0f5df8ccab99f1f4`. Both complete Lean proofs and both complete Rust proofs are accepted and byte-identical to the pinned fixtures. The Rust executable hash equals the function baseline's hash. Counts below are millions of single-worker user instructions; inclusive rows overlap. The before column is the committed `f364c67` function baseline above.

| Work | Lean before M | Lean captured M | Rust captured M | Lean / Rust |
| --- | ---: | ---: | ---: | ---: |
| Sparse multiplier setup | 213.143 | 92.392 | 1.636 | 56.47× |
| Occupied transpose | 385.968 | 238.521 | 7.423 | 32.13× |
| Complete sparse induction | 675.202 | 400.917 | 7.423 | 54.01× |
| Complete dense induction | 76.938 | 77.008 | 1.372 | 56.13× |
| Dense dot subset | 54.711 | 54.711 | 1.372 | 39.88× |
| Later WHIR messages + folds | 118.045 | 99.225 | 2.246 | 44.18× |
| Bus GKR | 3,099.849 | 3,099.864 | 95.319 | 32.52× |
| Bus message subset | 1,916.119 | 1,916.116 | 91.249 | 21.00× |
| Table constraints | 211.811 | 211.810 | 13.567 | 15.61× |
| Keccak layers | 7,127.810 | 7,127.774 | 400.274 | 17.81× |
| Keccak early subset | 1,171.498 | 1,171.499 | 400.274 | 2.93× |

The occupied transpose count subtracts nested `occupiedMultipliers` from `occupiedStageCompact`; the sweep wrapper is inlined into its emitted loops. Multiplier setup includes the compact normalized subspace rows and all selected multiplier preparation. Rust's setup still includes all eight NTT constructions, and its sparse denominator still excludes setup/scatter/collapse. Dense-dot and Keccak-early Rust denominators remain enclosing inclusive functions. These boundaries are unchanged from the baseline map.

`induceOccupiedCompactRows` prepares only occupied stage multipliers and traverses each block's columns with one cached multiplier and address base. `foldPairChallenge` uses direct products through 256 output elements and shares prepared maps above that size. The production adapters have kernel-checked complete-array equality theorems. The shared 12-bit fixture gates compact induction including preparation at 135,164,595 instructions; the retained full plan plus prepared transform uses about 262.3M. This shared fixture is smaller than the complete production induction phases.

The [production phase capture](rounds-pcs-phases.json) repeats induction and later folds three times in each engine. Each run checks complete Rust proof bytes and native acceptance. The gate values below are independent three-run medians, compared with merged main `b995d91`; the Rust columns are fresh phase-capture medians. Bus, table and active-Keccak phase figures retain their cited baseline captures: their implementations are unchanged, and the fresh complete-driver function capture above confirms that their instruction costs are unchanged.

| Phase | Lean before M | Lean gate M | Rust M | Lean / Rust | Change |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET WHIR induction | 372.414 | 235.265 | 5.354 | 43.94× | -36.83% |
| SET later WHIR folds | 36.468 | 32.743 | 1.136 | 28.81× | -10.21% |
| Fibonacci WHIR induction | 373.914 | 236.641 | 5.332 | 44.38× | -36.71% |
| Fibonacci later WHIR folds | 39.915 | 36.386 | 1.136 | 32.03× | -8.84% |
| Bus GKR N=50,000 (unchanged baseline) | 6,826.148 | 6,826.148 | 279.554 | 24.42× | — |
| Table constraints N=50,000 (unchanged baseline) | 1,963.328 | 1,963.328 | 124.249 | 15.80× | — |
| Active Keccak GKR (unchanged baseline) | 4,027.690 | 4,027.690 | 291.411 | 13.82× | — |

The final four restrictions also benefit from direct challenge products: the SET final gate changes from 12,139,186 to 6,356,718 instructions, and Fibonacci from 12,146,171 to 6,369,122. Initial Basis and lane improvements belong to merged main and are excluded from this comparison.

The measured implementations retain full-domain induction data storage and separate later-round message and fold passes. Occupied 1,024-element windows and 16-column strips, eight-query dense dots, fused fold/message passes, bus identity-run tracking/coarsening, and the remaining table and Keccak layout ports are not provided by these kernels. The structural-parity brief and its ≤5× target therefore remain unmet.

## Carry-less multiplication experiment

The pinned Rust prover can be measured with the same complete-proof harness after compiling with `-C target-cpu=native -C target-feature=-avx512f,-vpclmulqdq,-pclmulqdq`. The resulting software-field build retains the protocol algorithms, proves the same SET and Fibonacci instances, and produces identical fixture bytes. The native and software function counts below combine both instances; inclusive rows overlap. Raw counts, compiler flags, binary hashes, acceptance results and phase counts are in [rounds-hardware-experiment.json](rounds-hardware-experiment.json).

| Function | Lean baseline (M) | Rust native (M) | Rust software field (M) | Software / native |
|---|---:|---:|---:|---:|
| Dense induction | 77.008 | 1.372 | 211.991 | 154.50× |
| Later WHIR fold and message | 99.225 | 2.212 | 465.457 | 210.41× |
| Bus GKR | 3099.864 | 95.293 | 16557.022 | 173.75× |
| Table constraints | 211.810 | 13.571 | 2485.566 | 183.16× |
| Keccak layers | 7127.774 | 400.269 | 34535.798 | 86.28× |

On the Ryzen 7 3700X measurement host, disabling only AVX-512 and VPCLMULQDQ leaves the counts essentially unchanged: these features are absent, and Rust already uses its scalar PCLMULQDQ path. Disabling PCLMULQDQ raises SET induction from 5.353M to 361.941M instructions and its later WHIR phase from 1.135M to 232.042M. This isolates hardware carry-less multiplication from the window/strip, tensor and round-fusion choices.

The software-field experiment isolates the multiplication cost and does not establish a lower bound on pure-Lean implementations. Reported ratios use Rust's full native build. The separately authorized CompPoly carry-less multiplication primitive has a pure-Lean specification; structural ports retain their equality proofs independently of that compiled kernel.

## Occupied window and strip induction

[Function counts](rounds-structural-functions.json) and [production phases](rounds-structural-phases.json) measure the compact three-byte-table rows with occupied 1,024-element low windows and 16-column high strips. `induceSparseStripRows` directly invokes the certified occupied-strip implementation. The production adapters prove equality of every output coordinate with the encoder transpose. Every measured complete proof is accepted and byte-identical to Rust. Counts are millions of single-worker user instructions against the full native Rust executable.

| Function | Lean M | Rust M | Ratio |
| --- | ---: | ---: | ---: |
| Compact normalized row preparation | 3.903 | 1.637 | 2.38× |
| Occupied window pass | 259.395 | 4.989 | 51.99× |
| Occupied high-strip continuation | 136.955 | 2.434 | 56.26× |
| Complete sparse induction | 464.200 | 7.424 | 62.53× |

The row-preparation Rust denominator includes setup for other transforms. Inclusive recursive strip counts overlap; they are not exclusive phase totals. Compared with the compact full-domain implementation, the occupied storage layout increases the SET induction phase from 235.265M to 266.463M and Fibonacci from 236.641M to 268.628M, as recorded by the three-run performance gate. These costs are retained explicitly in the baseline; the storage port does not meet the ≤5× instruction target. The shared 12-bit, 137-query, three-limb fixture uses 154.305M including window/strip setup, against 135.165M for compact full-domain storage and 100.397M for byte rows with a full-domain working buffer.

## Transposed eight-query dense induction

[The dense capture](rounds-dense-functions.json) measures the complete checked SET and Fibonacci drivers with transposed low tensors, zero padding to multiples of eight, paired `ExtensionWeights8` high-scaled weights and deferred base-field polynomial reduction. The direct `induceSplitRowsPacked` entry has complete-buffer and encoder-transpose refinement theorems; production does not depend on compiler rewrites propagating into an already compiled upstream definition.

| Function | Lean compact M | Lean packed M | Rust native M | Packed / Rust |
| --- | ---: | ---: | ---: | ---: |
| Complete dense induction | 76.938 | 86.297 | 1.372 | 62.89× |
| Dense dot subset | 54.711 | 64.074 | 1.372 | 46.70× |

The three-run gate records complete SET/Fibonacci induction at 270.660M/272.825M, against Rust's native 5.354M/5.332M. These include both sparse and dense calls. The paired storage and delayed reduction add instructions with the software multiplication kernel; the gate retains that cost explicitly. Shared shape tests cover empty queries, duplicate indices, zero lanes, partial eight-query groups, and the 137-query Rust fixture.

## Fused later WHIR folds and messages

[The fused capture](rounds-fused-functions.json) checks complete SET/Fibonacci proofs while one pass restricts both tables and accumulates the following message. `foldMessage_table`, `foldMessage_weight` and `foldMessage_coefficients` identify the complete outputs; `foldRoundNative_eq` and `advanceM_code` certify the production monadic driver, including its phase marks and boundary continuation. Prepared challenges are created once outside the row loop.

| Function | Lean separate M | Lean fused M | Rust native M | Fused / Rust |
| --- | ---: | ---: | ---: | ---: |
| Later messages and folds | 99.225 | 87.731 | 2.245 | 39.08× |

The same caller-stack exclusions remove initial lanes, the extra dense regression, and OOD messages. The three-run phase gate records SET/Fibonacci later folds at 26.825M/30.837M, against native Rust's 1.136M/1.136M. The capture records the exact shared source hash; the preparation-hoisting implementation is committed in CompStark `20b065d3f80a50fea7eb98e540347965212691e9`.

## Bus identity runs and packed closures

[The Bus function capture](rounds-bus-functions.json) measures certified half-open identity intervals, eager coarsening across each layer's restrictions, and transposed eight-lane message/fold closures. Interval lookup uses a binary search over the retained pair-run array. All identity children are omitted before source loads. `Scalar8` holds three consecutive eight-word coefficient planes in one object with 24 native word fields; its fixed loader is inlined. Complete message vectors, packed fold bytes, round states and transcripts have kernel-checked equality theorems.

| Function | Lean M | Rust native M | Lean / Rust |
| --- | ---: | ---: | ---: |
| Complete Bus GKR | 4,019.453 | 95.317 | 42.17× |
| Message accumulation | 2,291.771 | 91.254 | 25.11× |
| Message plus child restrictions | 2,927.410 | 91.254 | 32.08× |

The Rust closure denominator combines its scalar message and fused fold/message closures. It includes restriction work, making the message-only row a conservative comparison. Lean's standalone restriction subset is 635.640M; inclusive round-state work is 3,233.035M. Complete GKR increases from the 3,099.849M function baseline by 29.67%. The packed layout does not meet the ≤5× target under the pinned field kernel; this measurement is not a Lean limitation claim.

Boundary regressions cover empty and partial blocks, long interior identity intervals, alternating singleton runs, exact run-index classification, and zero/unit/general restriction challenges. Both complete SET/Fibonacci proofs remain byte-identical to native Rust and certified-accepted. The complete-proof gate includes separate `bus` and `constraints` spans for each fixture.

[The three-run phase capture](rounds-bus-phases.json) independently checks the generated Fibonacci N=50,000 transcript in each engine. Counts are millions of user instructions; medians use one worker on CPU 5. GKR is included in the full Bus span. The before figures come from [the packed-word baseline](../bench/bus-word-table.json).

| N=50,000 phase | Lean before M | Lean packed M | Rust native M | Packed / Rust | Change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full Bus | 10,463.916 | 12,758.988 | 556.380 | 22.93× | +21.93% |
| Product-tree GKR | 6,826.148 | 9,122.579 | 279.539 | 32.63× | +33.64% |
| Table constraints (unchanged) | 1,963.328 | 1,963.274 | 124.258 | 15.80× | -0.00% |


## Eight-row table factor traversal

[The table function capture](rounds-table8-functions.json) measures factor groups outside eight retained endpoint/slope lanes, zero-left-factor rejection before right-column loads, and eight-lane packed column restrictions. `endpointRoundEightWith_eq` proves the complete message vector, and `bindHighEightWith_eq` proves every packed factor-column byte. Fixed lane calls expose the 24 native word fields directly to compilation. The emitted production C calls both packed kernels. Regressions include empty and ragged blocks, heights through 34, and zero left factors.

| Function, combined complete SET/Fibonacci | Lean before M | Lean packed M | Rust native M | Packed / Rust |
| --- | ---: | ---: | ---: | ---: |
| Complete table constraints | 211.801 | 240.238 | 13.568 | 17.71× |
| Selected table endpoints | — | 35.498 | included above | — |
| Factor-column restrictions | — | 8.314 | included above | — |
| Complete Bus GKR after fixed-lane unrolling | 4019.453 | 3967.657 | 95.292 | 41.64× |

The table layout increases complete table-prover instructions by 13.43% under the software-field dependency. Bus restrictions fall from 635.640M to 552.726M, while message accumulation is 2322.967M. These inclusive subsets overlap their callers. The three-run gate retains the measured cost; full `lake test`, byte identity, certified acceptance and the axiom audit pass. The grouping compiler still chooses a frequent column independently for each term; Rust's greedy cover of remaining product edges is a separate structural difference. These measurements do not establish a Lean limitation.

[The three-run table phase capture](rounds-table8-phases.json) checks every complete Fibonacci N=50,000 transcript. Single-worker medians compare the published Bus port with the eight-row table and fixed-lane traversal. The full Bus span includes GKR; table constraints are measured separately.

| N=50,000 phase | Lean before M | Lean packed M | Rust native M | Packed / Rust | Change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full Bus | 12758.988 | 12666.926 | 556.405 | 22.77× | -0.72% |
| Product-tree GKR | 9122.579 | 9030.098 | 279.534 | 32.30× | -1.01% |
| Table constraints | 1963.274 | 2993.758 | 124.249 | 24.09× | +52.49% |

## Hardware field integration

[The complete function capture](rounds-clmul-functions.json) uses CompPoly `50601b6b96059a29b16c35d8129c959d0ff533b9` and CompStark `2b79a57235d429f8e1c6bccf83d1f48902644636`, compiled with `-march=native`. The published carry-less multiply has a pure-Lean specification; this integration adds no extern. All function counts combine the complete SET and Fibonacci proofs, with one worker and byte identity plus certified acceptance in both engines. Rust uses its full native build. Inclusive rows overlap.

| Function | Lean M | Rust native M | Ratio |
| --- | ---: | ---: | ---: |
| Complete sparse induction | 445.841 | 7.424 | 60.05× |
| Complete dense induction | 40.241 | 1.372 | 29.33× |
| Later WHIR messages and folds | 42.402 | 2.246 | 18.88× |
| Bus GKR | 1,736.330 | 95.308 | 18.22× |
| Table constraints | 128.829 | 13.548 | 9.51× |
| Keccak layers | 4,664.178 | 400.116 | 11.66× |

The separate dense lane regression and initial Basis/lane rounds are excluded from the later-WHIR row through their recorded caller stacks. The three-run gate records SET/Fibonacci induction at 239.769M/241.738M instructions and later folds at 15.215M/14.163M. These phase counts have different boundaries from the combined function rows. Full `lake test`, including the axiom audit, byte conformance and the final instruction gate, passes on this dependency capture.

[The repeated Bus capture](rounds-clmul-bus-phases.json) measures three single-worker repeats with the hardware field kernels. All complete coefficient streams match the pinned native Rust fixtures. Counts below are N=50,000 medians in millions of user instructions.

| Phase | Lean M | Rust native M | Ratio |
| --- | ---: | ---: | ---: |
| bus | 7,173.472 | 556.407 | 12.89× |
| gkr | 4,003.466 | 279.568 | 14.32× |
| constraints | 2,350.542 | 124.252 | 18.92× |

## Greedy table grouping

[The complete function capture](rounds-greedy-functions.json) uses canonical quadratic edges, removes duplicate cancellations, and greedily covers remaining edges with the highest numbered maximum-degree column. Square edges contribute once to the shared degree array. Full polynomial equality and source-term bounds are kernel-checked; regressions cover squares, reversed cancellations, stars and independent degree counts.

| Function, complete SET/Fibonacci | Lean before M | Lean greedy M | Rust native M | Ratio |
| --- | ---: | ---: | ---: | ---: |
| Table constraints | 128.829 | 127.522 | 13.548 | 9.41× |

Complete table instructions fall 1.01%; the endpoint subset remains 28.386M because these fixtures retain the same factor workload. Full `lake test`, byte identity, certified acceptance, the axiom audit, the three-run gate update and final gate pass.

[The repeated greedy-table capture](rounds-greedy-table-phases.json) snapshots both executables before waiting for the shared benchmark lock and records their hashes. All three complete Fibonacci N=50,000 transcripts match the native Rust fixture.

| N=50,000 phase | Lean M | Rust native M | Ratio |
| --- | ---: | ---: | ---: |
| Table constraints | 2,349.979 | 124.255 | 18.91× |


## Shared-row Keccak restrictions and messages

[The complete function capture](rounds-keccak-functions.json) measures transposed eight-position endpoint and position closures, shared physical retained rows, consecutive repeated-endpoint runs, and local quartet restrictions that retain the next message endpoints. `proveLayerFusedM_eq` and `proveFusedM_eq` identify every output field and observer effect with the native protocol. `prove_code` selects the fused reduction in the retained prover; the complete-proof fixture driver calls `proveFused` directly, and its emitted C confirms that call. Complete-buffer projection theorems cover shared row generation, every restriction byte, and every following message.

| Function, combined complete SET/Fibonacci | Lean before CLMUL M | Lean shared M | Rust native M | Ratio |
| --- | ---: | ---: | ---: | ---: |
| Complete Keccak layers | 4,664.178 | 6,692.854 | 400.370 | 16.72× |
| Early tensor/cofactor subset | — | 1,079.435 | included above | — |

The physical sharing and eight-position scratch increase the layer-function count by 43.49% relative to the preceding hardware-field capture. This is a measured layout cost, and does not establish a Lean limitation. Inclusive function rows overlap and must not be added. All complete SET/Fibonacci proofs retain byte identity and certified acceptance. Empty and ragged retained rows, repeated padding rows, odd row counts, and zero/unit/general challenges have separate complete-buffer and endpoint regressions. Full `lake test`, the axiom audit, the three-run gate update and the final gate pass.

[The phase capture](rounds-keccak-phases.json) uses independent active/heavy Keccak fixtures and records every scalar, challenge, layer, claim and opening against Rust. These workload boundaries differ from the combined complete-proof function capture. Counts are millions of single-worker instructions; native Rust totals use the single-worker non-warmup medians in [the Rust comparison](keccak-gkr-benchmark.json). Child spans overlap their enclosing pack span.

| Keccak phase | Active Lean M | Heavy Lean M |
| --- | ---: | ---: |
| Complete reduction | 3,710.936 | 11,668.377 |
| RMFE and retained row generation | 1,048.607 | 4,074.003 |
| Layer products | 500.271 | 1,986.963 |
| Pack rounds | 1,757.918 | 4,740.119 |
| Pack challenge maps | 817.701 | 817.421 |
| Early tensors | 551.372 | 2,203.800 |
| Retained message coefficients | 11.721 | 21.877 |
| Fused row restrictions and endpoints | 285.248 | 1,604.888 |
| Position rounds | 152.223 | 152.148 |
| Openings | 191.568 | 592.106 |
| Native Rust complete reduction | 291.411 | 796.304 |
| Complete Lean / Rust | 12.73× | 14.65× |

The active complete phase falls 7.86% from the 4,027.690M rounds baseline. The complete function capture and independent phase capture expose different costs; neither result implies the ≤5× target has been met.

## Integrated structural ports

[The integrated report](rounds-integrated-performance.md) records the production kernel choices, exact dependency pins, final function and phase counts, and every gate entry against main. [The current function capture](rounds-main-functions.json) checks both complete proofs, [the main comparison](rounds-main-comparison.json) checks all 48 entries with main's tolerances, and [the terminal experiment](rounds-terminal-dispatch.json) isolates the dense-induction dispatch on the terminal level.

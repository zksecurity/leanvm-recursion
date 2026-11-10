# Native bus and table prover measurements

The compiled Lean bus/table prover and the unchanged leanMultisig prover at `9d8bce818aa7c7e18e67026e522a9b1539d0a57d` consume the same bytecode, public input, advice, statement seed and initial PCS commitment prefix. Fibonacci N=1,000 executes 1,035 cycles at bus depth 17. Fibonacci N=50,000 executes 51,016 cycles at bus depth 19; this is the largest workload exported by this harness. The Lean path constructs its own execution and logical witness; Rust private leaves are used only by the separate isolated conformance regression.

Every measured run checks the complete bus/table coefficient stream after timing. The native conformance gate additionally checks all three leaf prefixes, private bus shares, recycled and table points, every sampled challenge, xi and terminal column evaluations. SET and Fibonacci fixtures are versioned under `tests/fixtures/bus/` with SHA-256 manifests; N=50,000 buffers are generated under `.lake/`. Negative regressions cover oversized prefixes, unbalanced roots and empty implicit-identity trees at even and odd depths.

## Method

`scripts/bench-bus.py` takes the shared `/tmp/compstark-bench.lock`, runs three interleaved repetitions for each workload and phase with one worker, and uses acknowledged FIFO marks around actual work to enable `perf stat` user-space instruction and cycle counters. It rejects missing or multiplexed counters. Runs use CPU 5. The baseline report also includes sixteen-worker measurements using the host scheduler. Lean uses `LEAN_NUM_THREADS` and Rust uses `LEANVM_NUM_THREADS`; the Lean bus/table algorithms are serial. Rust is built with native CPU targeting. The host is an AMD Ryzen 7 3700X, with Lean 4.35.0 and Rust 1.99.1.

Execution, logical-row setup, statement seeding and the initial commitment prefix lie outside the phase spans. `Prove bus` includes the product-tree GKR; the separately replayed `Bus GKR` measurement isolates that subset and must not be added to it. `Prove constraints` includes sampling xi, preparing the six batched forms, the compressed sumcheck and terminal openings. Output checks and diagnostic dumps lie outside the counted spans.

All values below are medians of three runs. Host loads started at `16.81/25.55/40.98` and ended at `8.98/17.57/34.62`; the JSON retains each run’s before/after load, exact counters, toolchains, affinity, timed stdout and process RSS. Wall times are loaded-host diagnostics. The performance gap does not meet the survey’s proposed comparability target.

## 1 worker

| Workload | Rust span | Lean ms | Rust ms | Lean instructions | Rust instructions | Instruction ratio |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| N=1,000 | Prove bus | 961.100 | 18.701 | 8,614,863,660 | 94,150,027 | 91.50× |
| N=1,000 | Bus GKR | 826.258 | 9.230 | 6,569,763,619 | 50,684,667 | 129.62× |
| N=1,000 | Prove constraints | 116.823 | 1.147 | 1,335,502,325 | 8,222,240 | 162.43× |
| N=50,000 | Prove bus | 3,479.891 | 93.624 | 38,444,283,981 | 556,406,303 | 69.09× |
| N=50,000 | Bus GKR | 3,119.067 | 57.621 | 24,202,101,421 | 279,547,045 | 86.58× |
| N=50,000 | Prove constraints | 2,742.818 | 27.885 | 23,750,243,535 | 124,251,537 | 191.15× |

## 16 workers

| Workload | Rust span | Lean ms | Rust ms | Lean instructions | Rust instructions | Instruction ratio |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| N=1,000 | Prove bus | 740.011 | 14.781 | 8,614,759,206 | 104,005,528 | 82.83× |
| N=1,000 | Bus GKR | 573.629 | 10.844 | 6,569,610,591 | 58,189,070 | 112.90× |
| N=1,000 | Prove constraints | 107.800 | 4.540 | 1,335,502,390 | 11,161,251 | 119.66× |
| N=50,000 | Prove bus | 3,557.475 | 33.656 | 38,444,280,967 | 577,866,298 | 66.53× |
| N=50,000 | Bus GKR | 2,391.710 | 37.164 | 24,202,046,998 | 300,203,926 | 80.62× |
| N=50,000 | Prove constraints | 1,924.708 | 8.043 | 23,750,145,065 | 131,956,036 | 179.99× |

## Memory and retained data

`/usr/bin/time` records process peak RSS, including module startup, execution/setup, retained buffers, diagnostics and checks. These are driver totals rather than per-phase allocation measurements; the Rust driver also computes the initial PCS commitment. The table shows the range of median process peaks across the three phase drivers. Allocated-byte counts are not instrumented.

| Workload | Workers | Lean peak RSS MiB | Rust peak RSS MiB |
| --- | ---: | ---: | ---: |
| N=1,000 | 1 | 93.6–96.2 | 24.6–24.7 |
| N=1,000 | 16 | 93.9–94.9 | 27.4–28.6 |
| N=50,000 | 1 | 168.7–184.8 | 85.2–85.3 |
| N=50,000 | 16 | 166.9–183.1 | 95.6–95.9 |

## Proof contracts

`LeanVmSecurity/Prover/Bus/Tree.lean` proves the mutable level-construction loop, every populated even level and the even/odd root against `Protocol.GrandProduct.level`, with implicit identity padding. `LeanVmSecurity/Prover/Bus/Honest.lean` proves the equality-table loop’s Boolean basis weights, row-local fingerprint compilation and normalization, the coordinatewise prepared child/table restrictions, the entire weighted quartic-tail accumulator’s agreement with `Protocol.GrandProduct.encode`, the complete MLE evaluator and base-column openings against `Protocol.mle`, the quadratic sparse-form restriction and complete weighted table-round accumulator, compressed cubic coefficients and updates through `Protocol.TableSumcheck.messageOps`, and restriction of zero Boolean riders. The writer’s scalar, block absorption and challenge transitions agree with the production duplex. CompStark’s generic fold has a coordinatewise affine refinement and passes its own library/native/performance gates at pinned commit `2932d36b6c82848127344967cdb4bc8726a76b92`. Shared-challenge map preparation uses the certified masked word multiplier; its CompStark gate median is 8,965,331 instructions, down from 14,865,628 (39.7%), while fold counts are unchanged.

The complete GKR transcript/descent, late-join column/weight/scalar invariants, logical-input/witness bridge, source assembly and accepting bus/table parser paths are proved in the refinement modules described below. The composition assumes successful native execution and both proving calls; it discharges the constraints, bus-form degrees, private shares, shared-root and nonzero-count checks from the execution witness. Native prover totality is a separate obligation.

## Reproduction

Build the pinned, clean, read-only Rust source with `python3 tests/rust/generate-witness.py /path/to/leanMultisig` and `python3 tests/rust/generate-bus.py /path/to/leanMultisig`. The generators use disposable harness crates, leave production Rust sources unchanged, and retain `.lake/witness-reference` and `.lake/bus-reference`. Then run `python3 scripts/bench-bus.py bench/bus-native-optimized.json`; it builds the native executables under the 12 GiB memory cap, generates the large workload, runs conformance before measuring, and writes the selected output report. The baseline is [retained separately](../bench/bus-native.json). Delete the temporary source clone after reproduction. Routine validation is `systemd-run --user --scope -p MemoryMax=12G -- lake test`.

## Counter-marked kernel profile

`python3 scripts/profile-bus.py fibonacci-50000 bench/bus-profile-baseline.json` replays the native source, GKR and table schedules using the production arithmetic kernels. Every replay checks the complete leaf prefixes, stream, challenges and table openings against Rust. The driver marks one selected kernel across all its calls, with acknowledged FIFO boundaries, one worker pinned to CPU 5, nonmultiplexed counters and the shared benchmark lock. Each row below is one diagnostic replay; boundary overhead is included and dominates the smallest upper-tree layers. The raw file records the source hash, call counts and host load.

| Kernel | Instructions | Calls |
| --- | ---: | ---: |
| fingerprint-setup | 8,897,005 | 153 |
| fingerprinting | 6,360,136,521 | 153 |
| leaf-build | 45,842,869 | 153 |
| tree-2 | 1,391,846,843 | 3 |
| tree-4 | 348,050,125 | 3 |
| tree-6 | 87,044,131 | 3 |
| tree-8 | 21,779,672 | 3 |
| tree-10 | 5,470,756 | 3 |
| tree-12 | 1,392,112 | 3 |
| tree-14 | 373,324 | 3 |
| tree-16 | 122,021 | 3 |
| tree-18 | 56,556 | 3 |
| tree-binary | 28,011 | 3 |
| gkr-equality | 573,239,329 | 81 |
| gkr-messages | 17,717,082,378 | 81 |
| gkr-prepare | 1,202,793,582 | 81 |
| gkr-folds | 2,716,760,719 | 81 |
| xi-batching | 7,734,739 | 1 |
| table-equality | 214,638,635 | 16 |
| table-join | 97,010,752 | 6 |
| table-summands | 19,981,737,710 | 53 |
| table-prepare | 237,598,824 | 16 |
| table-folds | 899,569,172 | 53 |
| table-openings | 2,155,468,967 | 1 |

The summand counters dominate their phases: GKR messages use 17.72 billion instructions and table messages 19.98 billion. Leaf assembly and xi batching are small. Fingerprinting includes row-local form evaluation and public-boundary tuple construction; leaf assembly measures appending the evaluated blocks. These kernel counters omit bus boundary-opening evaluation, private bus-share accumulation and transcript/control work outside the selected calls.

## Shared-factor and GKR kernels

The single-worker optimized report is [bus-native-optimized.json](../bench/bus-native-optimized.json). Table joins evaluate the affine part and shared linear factors once on base rows; subsequent rounds fold those compact factor columns. GKR skips constant child pairs and reconstructs the weighted quartic coefficients with fourteen extension products instead of twenty. Full SET and Fibonacci N=1,000/N=50,000 streams, all challenges, private shares and terminal openings match Rust.

| Workload | Span | Baseline Lean instructions | Optimized Lean instructions | Rust instructions | Ratio | Reduction |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| N=1,000 | Prove bus | 8,614,863,660 | 5,229,763,745 | 94,164,991 | 55.54× | 39.3% |
| N=1,000 | Bus GKR | 6,569,763,619 | 3,184,630,481 | 50,682,037 | 62.84× | 51.5% |
| N=1,000 | Prove constraints | 1,335,502,325 | 424,270,956 | 8,221,799 | 51.60× | 68.2% |
| N=50,000 | Prove bus | 38,444,283,981 | 26,516,266,714 | 556,386,363 | 47.66× | 31.0% |
| N=50,000 | Bus GKR | 24,202,101,421 | 12,273,935,168 | 279,558,316 | 43.90× | 49.3% |
| N=50,000 | Prove constraints | 23,750,243,535 | 7,439,180,441 | 124,251,810 | 59.87× | 68.7% |

`GroupedRefinement.lean` proves source factoring, affine right-factor bounds, mixed base-row joining, preservation of all factor columns through high-variable folds, and equality of each complete weighted compact round with the original quadratic form. `weightedQuarticTail_eq` and `pairTail_eq` prove both GKR arithmetic optimizations exactly in the word carrier, so the retained quartic accumulator theorem applies. The full library, tests and bus namespace axiom audit pass with warnings treated as errors. These improvements leave the five-times target open. Packed factor storage, machine-size row loops, shared preparation for terminal openings, and the complete GKR/table/logical-input completeness invariants remain work.

The [optimized marked replay](../bench/bus-profile-optimized.json) identifies the next costs. Its complete output and every challenge match Rust after every replay.

| Kernel | Baseline instructions | Optimized instructions |
| --- | ---: | ---: |
| fingerprinting | 6,360,136,521 | 6,360,148,900 |
| gkr-messages | 17,717,082,378 | 6,264,869,053 |
| gkr-prepare | 1,202,793,582 | 725,018,425 |
| gkr-folds | 2,716,760,719 | 2,716,827,888 |
| table-join | 97,010,752 | 2,605,611,005 |
| table-summands | 19,981,737,710 | 1,689,159,339 |
| table-prepare | 237,598,824 | 143,217,833 |
| table-folds | 899,569,172 | 525,329,966 |
| table-openings | 2,155,468,967 | 2,156,129,166 |

Grouping moves row-local expression work into the join: joining plus all summand rounds uses 4.29 billion instructions, down from 20.08 billion. Terminal openings still use 2.16 billion. The GKR message kernel uses 6.26 billion, down from 17.72 billion, while its folds still use 2.72 billion.

## Shared terminal-opening preparation

Terminal columns share one prepared map set per point coordinate. The CompStark pin is `b8db3b822bed89f9e43daa4f5fbb1a1d99c5422d`, whose machine-size map reads passed the full performance gate. Both complete fixture streams and N=50,000 match Rust, including every sampled challenge. The [single-worker report](../bench/bus-native-prepared-openings.json) contains three interleaved repetitions.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 5,215,086,204 | 94,172,912 | 55.38× |
| N=1,000 | Bus GKR | 3,169,952,480 | 50,676,016 | 62.55× |
| N=1,000 | Prove constraints | 452,501,291 | 8,226,928 | 55.00× |
| N=50,000 | Prove bus | 26,457,622,789 | 556,337,700 | 47.56× |
| N=50,000 | Bus GKR | 12,215,218,335 | 279,537,374 | 43.70× |
| N=50,000 | Prove constraints | 6,543,902,450 | 124,252,164 | 52.67× |

Preparation reduces N=50,000 constraint instructions by 12.0% relative to the shared-factor report, but increases N=1,000 by 6.7%. Map construction remains a material fixed cost. The five-times target and the full completeness invariants remain open.

## Prepared base-row coefficients

Base-row joins and fingerprint forms prepare fixed extension coefficients outside their row loops. Constants and unit coefficients have direct representations. Blocks shorter than 4,096 rows use scalar mixed products: constructing maps for those short blocks regressed SET and N=1,000 in the measured native conformance driver. Arithmetic wrappers inline into scalar expressions, and row monomials specialize their column lookup. `evalPreparedBase_eq` proves exact word equality for every form, row assignment and block size; the grouped join proof carries it to the factor-column interpretation.

The [report](../bench/bus-native-prepared-forms.json) contains three interleaved single-worker repetitions and full SET/N=1,000/N=50,000 byte checks.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 4,880,818,507 | 94,165,116 | 51.83× |
| N=1,000 | Bus GKR | 3,070,054,527 | 50,687,252 | 60.57× |
| N=1,000 | Prove constraints | 409,360,524 | 8,221,914 | 49.79× |
| N=50,000 | Prove bus | 19,030,025,468 | 556,346,911 | 34.21× |
| N=50,000 | Bus GKR | 11,752,012,052 | 279,535,544 | 42.04× |
| N=50,000 | Prove constraints | 4,711,953,508 | 124,251,462 | 37.92× |

Relative to shared terminal-opening preparation, N=50,000 bus instructions fall 28.1% and constraint instructions 28.0%. Both workloads remain above the five-times target.

The [prepared-row marked replay](../bench/bus-profile-prepared-forms.json) measures 259.8M instructions for fingerprint setup, 2.920B for fingerprinting, 5.861B for GKR messages, 2.658B for GKR folds, 840.4M for table joins, 1.624B for table summands, 510.4M for table folds, 143.0M for terminal-opening preparation and 1.133B for terminal-opening evaluation. Every replay checks the complete Rust stream, leaf prefixes, challenges and table openings.

## Prepared boundary fingerprints

Memory and bytecode boundary tuples use the same prepared affine evaluator as table sources. `fingerprintForm_eq` proves equality to the complete ordered fingerprint accumulator, `boundaryTuple_size` fixes each source width across rows, and `preparedBoundary_eq` proves every resulting boundary fingerprint. The [single-worker report](../bench/bus-native-prepared-boundaries.json) checks all SET and Fibonacci bytes and retains three interleaved repetitions.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 4,499,883,668 | 94,161,821 | 47.79× |
| N=1,000 | Bus GKR | 3,070,054,022 | 50,686,230 | 60.57× |
| N=1,000 | Prove constraints | 409,349,804 | 8,224,081 | 49.77× |
| N=50,000 | Prove bus | 18,612,124,818 | 556,381,956 | 33.45× |
| N=50,000 | Bus GKR | 11,752,009,778 | 279,579,963 | 42.03× |
| N=50,000 | Prove constraints | 4,711,952,578 | 124,255,083 | 37.92× |

## Packed map preparation

The CompStark pin is `1c464489e2e5ff114e8695f1952bedc565d8e443`. Nibble products are shared while constructing the packed byte maps with bounded machine-size stores. The CompStark performance gate measures 4.37M instructions per prepared extension challenge, compared with 8.27M for the earlier construction. The [single-worker comparison](../bench/bus-native-fast-preparation.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 Rust byte checks.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 4,178,155,804 | 94,167,174 | 44.37× |
| N=1,000 | Bus GKR | 2,776,074,349 | 50,702,905 | 54.75× |
| N=1,000 | Prove constraints | 317,506,490 | 8,222,426 | 38.61× |
| N=50,000 | Prove bus | 17,950,029,008 | 556,350,648 | 32.26× |
| N=50,000 | Bus GKR | 11,379,695,122 | 279,555,031 | 40.71× |
| N=50,000 | Prove constraints | 4,502,746,642 | 124,266,205 | 36.23× |

## Scalar quartic inlining

The word equality, weighted quartic and constant-pair dispatch kernels inline into the row accumulator. The [single-worker report](../bench/bus-native-inline-quartics.json) retains three repetitions and all fixture bytes. The N=50,000 GKR instruction reduction is 0.5%, so representation changes remain the main performance work.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 4,166,930,445 | 94,180,590 | 44.24× |
| N=1,000 | Bus GKR | 2,764,842,566 | 50,694,075 | 54.54× |
| N=1,000 | Prove constraints | 317,501,817 | 8,223,347 | 38.61× |
| N=50,000 | Prove bus | 17,893,894,851 | 556,413,740 | 32.16× |
| N=50,000 | Bus GKR | 11,323,428,383 | 279,570,376 | 40.50× |
| N=50,000 | Prove constraints | 4,502,741,911 | 124,257,893 | 36.24× |

## Packed GKR descent

GKR children remain in three packed word planes throughout each layer. Machine-indexed quartic accumulation and packed shared-challenge folds have exact array-equivalence proofs. Packing occurs once per layer, with equality weights packed separately each round; only terminal tails are unpacked. The [single-worker comparison](../bench/bus-packed-gkr.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 Rust byte checks.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 3,810,569,002 | 94,173,468 | 40.46× |
| N=1,000 | Bus GKR | 2,407,837,587 | 50,678,481 | 47.51× |
| N=1,000 | Prove constraints | 317,513,409 | 8,223,463 | 38.61× |
| N=50,000 | Prove bus | 16,455,198,050 | 556,410,996 | 29.57× |
| N=50,000 | Bus GKR | 9,883,732,175 | 279,573,329 | 35.35× |
| N=50,000 | Prove constraints | 4,504,865,440 | 124,253,045 | 36.26× |

## Native-indexed shared challenge preparation

The CompStark pin is `9dd2738e90f68d11a50556e3a73ad7a639ba70f2`, accepted through its performance gate. Byte-map construction uses a specialized native fill loop and shares the polynomial basis shifts. Its preparation workload costs 2.38M instructions. The [single-worker comparison](../bench/bus-native-indexed-preparation.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 Rust byte checks.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 3,671,640,632 | 94,155,652 | 39.00× |
| N=1,000 | Bus GKR | 2,280,813,851 | 50,676,436 | 45.01× |
| N=1,000 | Prove constraints | 277,815,529 | 8,224,781 | 33.78× |
| N=50,000 | Prove bus | 16,169,461,864 | 556,340,736 | 29.06× |
| N=50,000 | Bus GKR | 9,722,994,417 | 279,604,864 | 34.77× |
| N=50,000 | Prove constraints | 4,414,664,311 | 124,252,415 | 35.53× |

## Packed GKR marked replay

The [N=50,000 marked replay](../bench/bus-profile-packed-gkr.json) checks complete Rust leaves, coefficients, challenges and terminal openings after each counter-selected replay. Counter boundaries surround eager production kernel calls; sub-phase counts include boundary overhead and are diagnostic rather than an additive replacement for the whole-phase comparison.

| Sub-phase | Instructions | Calls |
| --- | ---: | ---: |
| fingerprint-setup | 90,410,321 | 153 |
| fingerprinting | 2,447,621,848 | 153 |
| leaf-build | 45,843,326 | 153 |
| tree-2 | 1,355,154,454 | 3 |
| tree-4 | 338,881,700 | 3 |
| tree-6 | 84,748,517 | 3 |
| tree-8 | 21,205,648 | 3 |
| tree-10 | 5,326,286 | 3 |
| tree-12 | 1,353,211 | 3 |
| tree-14 | 364,039 | 3 |
| tree-16 | 119,427 | 3 |
| tree-18 | 50,589 | 3 |
| tree-binary | 26,724 | 3 |
| gkr-equality | 565,381,525 | 81 |
| gkr-pack | 469,915,799 | 90 |
| gkr-messages | 5,538,201,932 | 81 |
| gkr-prepare | 191,763,933 | 81 |
| gkr-folds | 1,015,163,729 | 81 |
| xi-batching | 9,609,986 | 1 |
| table-equality | 211,818,840 | 16 |
| table-join | 751,575,514 | 6 |
| table-summands | 1,624,407,215 | 53 |
| table-prepare | 37,924,549 | 16 |
| table-folds | 510,689,762 | 53 |
| table-opening-prepare | 37,801,651 | 1 |
| table-openings | 1,134,806,895 | 1 |

## Packed constraint factor columns

`PackedColumns` retains the constraint factors in column-oriented packed word planes. Native-indexed group and row accumulation and shared-challenge high-variable folds have exact row-kernel refinements. The witness pin includes its universal capped-witness completeness merge and cached public instruction reads. The [single-worker comparison](../bench/bus-packed-tables.json) retains three interleaved repetitions, complete SET/N=1,000/N=50,000 Rust bytes and empty/odd/full-height packed-state regressions. Packing alone leaves the constraints instruction count slightly higher; cached polynomial values and terminal-opening work remain performance targets.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 3,594,162,580 | 94,170,741 | 38.17× |
| N=1,000 | Bus GKR | 2,280,823,015 | 50,675,475 | 45.01× |
| N=1,000 | Prove constraints | 278,735,746 | 8,219,526 | 33.91× |
| N=50,000 | Prove bus | 16,090,378,435 | 556,362,217 | 28.92× |
| N=50,000 | Bus GKR | 9,722,917,286 | 279,575,802 | 34.78× |
| N=50,000 | Prove constraints | 4,442,213,506 | 124,253,532 | 35.75× |

## Packed terminal openings

Terminal columns enter packed word planes directly and retain that storage throughout every low-variable fold. The existing gated CompStark packed fold supplies the arithmetic. `packedOpening_refines` proves the full fold sequence equals `mlePrepared`, and `columnOpening_refines` includes extraction from the logical row table. Empty and odd row counts, missing columns and points longer than the column depth are covered by native regressions. The [single-worker report](../bench/bus-packed-openings.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 byte checks.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 3,594,151,601 | 94,179,120 | 38.16× |
| N=1,000 | Bus GKR | 2,280,822,528 | 50,679,331 | 45.00× |
| N=1,000 | Prove constraints | 257,912,278 | 8,221,920 | 31.37× |
| N=50,000 | Prove bus | 16,090,376,219 | 556,373,452 | 28.92× |
| N=50,000 | Bus GKR | 9,722,869,262 | 279,583,502 | 34.78× |
| N=50,000 | Prove constraints | 4,062,532,968 | 124,257,593 | 32.69× |

N=50,000 constraints use 8.5% fewer instructions than the packed-factor report; N=1,000 uses 7.5% fewer. The five-times target remains open. The [packed-factor marked replay](../bench/bus-profile-packed-tables.json) records every individual table summand round: rounds 15 and 14 account for 875.7M and 437.9M instructions, respectively, of the 1.774B summand total.

## Subfield-factor dispatch

The native bus product dispatch handles zero and one directly and uses three base-word products when either factor lies in the base field. General extension factors use the six-product kernel. The compiler substitution is justified by `mulDispatched_eq`; the reference arithmetic definition is retained for the protocol proofs. The [single-worker report](../bench/bus-dispatched-products.json) contains complete fixture bytes and three interleaved repetitions.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 3,604,664,293 | 94,158,815 | 38.28× |
| N=1,000 | Bus GKR | 2,299,835,244 | 50,685,547 | 45.37× |
| N=1,000 | Prove constraints | 237,277,006 | 8,221,445 | 28.86× |
| N=50,000 | Prove bus | 15,856,754,843 | 556,403,769 | 28.50× |
| N=50,000 | Bus GKR | 9,528,186,248 | 279,568,045 | 34.08× |
| N=50,000 | Prove constraints | 3,348,970,894 | 124,250,288 | 26.95× |

N=50,000 constraint instructions fall another 17.6% relative to packed openings. GKR benefits less because its restricted children generally lie in the full extension field. The five-times target remains open.

## Shared packed boundary openings

The bus memory and bytecode boundary columns share prepared maps for the recycled GKR point and retain packed storage through every fold. `baseOpening_refines` proves the complete boundary evaluator equals `mleBasePrepared`. This report uses the consolidated CompPoly `9e0e342` and CompStark `9dd2738e` pins from `main`; its instruction changes include those dependency updates. The [single-worker report](../bench/bus-packed-boundary-openings.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 Rust bytes.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 3,080,225,253 | 94,187,536 | 32.70× |
| N=1,000 | Bus GKR | 2,129,562,556 | 50,674,627 | 42.02× |
| N=1,000 | Prove constraints | 200,244,999 | 8,219,177 | 24.36× |
| N=50,000 | Prove bus | 14,964,899,580 | 556,387,436 | 26.90× |
| N=50,000 | Bus GKR | 9,055,669,330 | 279,567,495 | 32.39× |
| N=50,000 | Prove constraints | 3,005,625,507 | 124,270,495 | 24.19× |

## Consolidated-pin kernel profile

The [counter-marked N=50,000 replay](../bench/bus-profile-consolidated.json) covers every tree layer and every table summand round on CompPoly `9e0e342` and CompStark `9dd2738e`. Each replay checks the complete Rust transcript after the counted kernel calls. Hardware counters are not multiplexed; boundary overhead is included, so separately measured sub-phases need not add exactly to a whole-span measurement.

| Kernel | Instructions |
| --- | ---: |
| fingerprint-setup | 47,006,772 |
| fingerprinting | 2,369,609,646 |
| leaf-build | 45,786,714 |
| tree-2 | 958,481,771 |
| tree-4 | 239,671,336 |
| tree-6 | 59,971,258 |
| tree-8 | 15,018,185 |
| tree-10 | 3,782,009 |
| tree-12 | 964,001 |
| tree-14 | 256,998 |
| tree-16 | 97,011 |
| tree-18 | 42,904 |
| tree-binary | 24,769 |
| gkr-equality | 555,396,913 |
| gkr-pack | 274,564,323 |
| gkr-messages | 5,885,873,725 |
| gkr-prepare | 95,287,329 |
| gkr-folds | 834,639,897 |
| xi-batching | 9,595,660 |
| table-equality | 208,024,466 |
| table-pack | 118,221,830 |
| table-join | 735,180,280 |
| table-summands | 1,064,806,122 |
| table-prepare | 18,832,752 |
| table-folds | 237,449,677 |
| table-opening-prepare | 18,736,193 |
| table-openings | 575,805,605 |
| table-summands-0 | 111,574 |
| table-summands-1 | 225,041 |
| table-summands-2 | 393,377 |
| table-summands-3 | 723,786 |
| table-summands-4 | 1,420,696 |
| table-summands-5 | 2,358,527 |
| table-summands-6 | 3,509,224 |
| table-summands-7 | 5,901,710 |
| table-summands-8 | 6,331,735 |
| table-summands-9 | 9,696,237 |
| table-summands-10 | 19,383,900 |
| table-summands-11 | 38,759,396 |
| table-summands-12 | 77,509,960 |
| table-summands-13 | 155,018,226 |
| table-summands-14 | 310,014,766 |
| table-summands-15 | 433,468,617 |

An endpoint-and-slope cache was measured and rejected: constraints used 214,270,129 median instructions at N=1,000 and 3,020,980,555 at N=50,000, versus 200,244,999 and 3,005,625,507 for direct packed evaluation. Complete SET and both Fibonacci byte checks passed, but extra packed-cache traffic and correction folds outweighed the saved products. The production path uses direct packed evaluation.

## Endpoint-and-slope constraint rounds

Each active table evaluates one quadratic endpoint and its homogeneous slope on the packed factor columns. `endpointCubic_refines` reconstructs the other endpoint from the running claim and waiting-table debt, including the zero equality-coordinate case; `endpointRound_refines` proves that omitting the unused products preserves the selected endpoint and slope. `evaluateCubic_refines` relates the claim update to the retained protocol's compressed message evaluator. The [single-worker report](../bench/bus-endpoint-rounds.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 Rust byte checks.

| Workload | Span | Lean ms | Rust ms | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| N=1,000 | Prove bus | 314.141 | 15.244 | 3,080,228,126 | 94,154,282 | 32.71× |
| N=1,000 | Bus GKR | 242.070 | 7.381 | 2,129,564,832 | 50,676,735 | 42.02× |
| N=1,000 | Prove constraints | 18.374 | 1.124 | 205,449,529 | 8,222,475 | 24.99× |
| N=50,000 | Prove bus | 1,678.966 | 92.139 | 14,964,894,469 | 556,393,138 | 26.90× |
| N=50,000 | Bus GKR | 1,097.736 | 40.540 | 9,055,700,355 | 279,565,714 | 32.39× |
| N=50,000 | Prove constraints | 433.070 | 21.353 | 2,761,288,019 | 124,252,148 | 22.22× |

Relative to the packed-boundary report, N=50,000 constraints use 8.1% fewer instructions; N=1,000 uses 2.6% more. Endpoint reconstruction pays one extension inverse per round, so its fixed cost matters on smaller tables. Loaded-host times are diagnostic; the report records each run's load. The [square-dispatch experiment](../bench/bus-square-dispatch.json) also regresses instructions and is excluded from the arithmetic kernel. The [quadratic-cache experiment](../bench/bus-cached-quadratics.json) records the rejected cache measurements described above.

`InputRefinement.execute_input_complete` supplies the logical-input bridge from successful capped native execution to a satisfied witness and the extractor-side logical table rows. The full GKR descent and table late-join invariants connecting the executable loops to the protocol remain outside these local contracts. The five-times instruction target is unmet.

## Shared equality-table products

`equalityStep` computes each high Boolean weight once and obtains the low weight by XOR with the input. `equalityTableShared_eq` proves complete array equality with the two-product reference construction, and a compiler substitution selects the shared implementation. The [single-worker report](../bench/bus-shared-equality.json) retains complete fixture checks and three interleaved repetitions.

| Workload | Span | Lean ms | Rust ms | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| N=1,000 | Prove bus | 400.509 | 19.870 | 3,011,964,915 | 94,174,762 | 31.98× |
| N=1,000 | Bus GKR | 268.868 | 9.388 | 2,067,809,471 | 50,671,882 | 40.81× |
| N=1,000 | Prove constraints | 27.254 | 1.509 | 204,062,641 | 8,220,792 | 24.82× |
| N=50,000 | Prove bus | 2,055.128 | 116.988 | 14,439,401,633 | 556,354,666 | 25.95× |
| N=50,000 | Bus GKR | 1,170.238 | 58.412 | 8,808,043,569 | 279,571,838 | 31.51× |
| N=50,000 | Prove constraints | 489.226 | 27.874 | 2,670,056,624 | 124,248,298 | 21.49× |

The N=50,000 reductions relative to endpoint rounds are 3.5% for the bus, 2.7% for GKR and 3.3% for constraints. Wall times reflect a loaded host and are not a release-speed comparison.

`DescentRefinement.ChildRestriction` describes every coordinate of the four interleaved child tables after a sampled parent prefix. Identity padding establishes this invariant; `childRestriction_foldPacked` advances it through one production packed fold; `childRestriction_folds` proves preservation through a complete ordered challenge sequence; `childRestriction_interpolate` identifies the terminal four-child interpolation with the source-table MLE at the recycled physical point. These kernel-sequence contracts still require connection to the executable transcript loops and the retained honest-message strategy.

## Marked endpoint and shared-equality replay

The [complete N=50,000 replay](../bench/bus-profile-shared-equality.json), at source commit `1475070`, includes fingerprint preparation and evaluation, leaf construction, every binary/radix-four product layer, GKR messages and folds, xi batching, and every individual constraint summand round. All replayed leaves, transcript coefficients, challenges and openings match Rust. The raw record preserves nonmultiplexed counters, call counts, affinity and loaded-host timing.

| Kernel | Consolidated-pin instructions | Endpoint/shared-equality instructions |
| --- | ---: | ---: |
| fingerprinting | 2,369,609,646 | 2,369,512,484 |
| gkr-equality | 555,396,913 | 312,793,642 |
| gkr-messages | 5,885,873,725 | 5,881,085,325 |
| table-equality | 208,024,466 | 116,852,729 |
| table-summands | 1,064,806,122 | 805,228,243 |
| xi-batching | 9,595,660 | 9,595,340 |

`gkrRound` and `gkrRounds` expose the production parent-coordinate loop's state. `gkrRounds_restricts` proves its successful executions retain all three child-table restrictions at the full sampled point. `gkrRounds_complete` turns its terminal interpolation into a true claim for the protocol's next product-tree level. `productTree_children_restricts` establishes the initial invariant from the actual even product level and identity padding; `productTree_even_size` proves that every bounded leaf prefix fits this construction. The outer layer loop and its complete honest-message trace, plus the table late-join loop, require further refinement.

The [executable-round-state report](../bench/bus-round-state.json) verifies that exposing the production loop state preserves complete SET and both Fibonacci streams and leaves instruction counts unchanged within measurement variation. The full library build, native tests and bus-namespace axiom audit pass with warnings treated as errors.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 3,011,962,359 | 94,179,811 | 31.98× |
| N=1,000 | Bus GKR | 2,067,806,942 | 50,685,322 | 40.80× |
| N=1,000 | Prove constraints | 204,062,488 | 8,222,002 | 24.82× |
| N=50,000 | Prove bus | 14,439,412,684 | 556,388,459 | 25.95× |
| N=50,000 | Bus GKR | 8,808,060,187 | 279,567,644 | 31.51× |
| N=50,000 | Prove constraints | 2,670,059,679 | 124,261,011 | 21.49× |

## Outer descent and direct quartic products

`GkrLayerState` carries the recycled point, three values and writer across the odd binary head and even radix-four layers. `gkrLayers_complete` proves the complete layer schedule reaches a true leaf claim, and `proveGkr_complete` applies that result to every successful native descent, deriving prefix bounds from the executable admission check. `childRestriction_suffix` identifies evaluation of every remaining child suffix with the corresponding full source-table MLE. These statements establish the terminal claims; equality of the complete emitted trace with the retained honest-message strategy and the table late-join invariant remain required for end-to-end completeness.

The quartic row kernel uses general extension multiplication directly, avoiding repeated subfield tests among its fourteen products. `weightedQuarticTail_code` proves exact equality with the reference kernel. The [single-worker report](../bench/bus-general-quartics.json) retains complete SET/N=1,000/N=50,000 byte checks and three interleaved repetitions. Relative to the executable-round-state report, GKR uses 3.9% fewer instructions at both sizes. Constraints are unchanged within counter variation. The five-times target is unmet.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,930,782,487 | 94,191,770 | 31.12× |
| N=1,000 | Bus GKR | 1,986,593,661 | 50,675,232 | 39.20× |
| N=1,000 | Prove constraints | 204,062,525 | 8,220,525 | 24.82× |
| N=50,000 | Prove bus | 14,098,814,765 | 556,393,854 | 25.34× |
| N=50,000 | Bus GKR | 8,466,672,311 | 279,542,433 | 30.29× |
| N=50,000 | Prove constraints | 2,670,084,243 | 124,254,114 | 21.49× |

## Prepared equality-table challenges

Equality-table halves of at least 4,096 entries share one prepared challenge map; smaller halves use scalar multiplication. `equalityStepPrepared_eq` proves complete array equality with the reference step. The [single-worker report](../bench/bus-prepared-equality.json) retains three interleaved repetitions with complete fixture bytes. The [marked N=50,000 replay](../bench/bus-profile-prepared-equality.json) checks every replay against Rust and records every requested kernel and each individual table summand round.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,915,964,977 | 94,159,512 | 30.97× |
| N=1,000 | Bus GKR | 1,971,773,738 | 50,691,287 | 38.90× |
| N=1,000 | Prove constraints | 204,062,641 | 8,222,016 | 24.82× |
| N=50,000 | Prove bus | 13,787,636,234 | 556,367,815 | 24.78× |
| N=50,000 | Bus GKR | 8,345,159,450 | 279,538,504 | 29.85× |
| N=50,000 | Prove constraints | 2,627,280,156 | 124,271,244 | 21.14× |

The GKR equality kernel uses 192,369,772 instructions, down from 312,793,642 in the shared-equality replay; the table equality kernel uses 74,136,599, down from 116,852,729. The remaining dominant messages cost 5,539,165,406 instructions in GKR and 805,224,363 in table summands. Fingerprint evaluation and table joining also remain material. The five-times instruction target is unmet.

`TableRefinement.TableRestriction` records each compact factor column as the original joined source restricted on the sampled high suffix. `groupedJoin_restricts` establishes it from production packing; `tableRestriction_bindHigh` preserves it through one production prepared fold; `tableRestriction_folds` handles an entire descending challenge sequence; and `tableRestriction_terminal` identifies the final packed factors with their full source-column MLEs. These contracts are part of the library and bus-namespace axiom audit. The executable late-join schedule and running-claim invariant still require connection to these column contracts.

## Executable late-join column and weight invariants

`TableRoundState` exposes the production descending schedule, including joins, packed columns, scalar weights, cubic claim updates and writer state. `lateTable_step` proves a waiting table joins at its exact height and every later prepared fold preserves its original factor columns. `tableRoundStep_restricts` and `tableRounds_restricts` carry that invariant through the actual executable schedule; `tableRounds_complete_columns` starts from the production initial state and proves every positive-height terminal factor evaluation. `tableRoundStep_weights` and `tableRounds_complete_weights` prove that each active table accumulates equality factors, each waiting table accumulates unused high challenges, and the waiting-debt multiplier is the exact product of the sampled high suffix.

The [single-worker report](../bench/bus-table-state.json) retains complete fixture bytes and three interleaved repetitions. Exposing the schedule adds 0.06% constraint instructions at N=1,000 and 0.01% at N=50,000; bus and GKR kernels are unchanged within counter variation. The full library, native tests and bus namespace axiom audit pass with warnings treated as errors. The scalar running claim, identification of the emitted messages with the retained honest-message strategy, and end-to-end completeness remain open, as does the five-times performance target.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,915,965,585 | 94,153,828 | 30.97× |
| N=1,000 | Bus GKR | 1,971,773,816 | 50,676,878 | 38.91× |
| N=1,000 | Prove constraints | 204,175,061 | 8,221,225 | 24.84× |
| N=50,000 | Prove bus | 13,787,662,122 | 556,376,401 | 24.78× |
| N=50,000 | Bus GKR | 8,345,109,111 | 279,600,975 | 29.85× |
| N=50,000 | Prove constraints | 2,627,567,543 | 124,268,799 | 21.14× |

## Zero and unit base-row monomials

Prepared base-row terms handle zero and unit monomials directly. Short blocks use the existing mixed-product dispatch; prepared blocks retain their original coefficient for unit monomials and avoid map reads for zero. `prepareBaseTerm_eval` proves exact equality with the original mixed evaluator for every form and row. The [single-worker comparison](../bench/bus-unit-monomials.json) retains complete SET/N=1,000/N=50,000 Rust bytes and three interleaved repetitions.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,675,300,211 | 94,175,857 | 28.41× |
| N=1,000 | Bus GKR | 1,971,777,139 | 50,676,819 | 38.91× |
| N=1,000 | Prove constraints | 160,713,452 | 8,223,412 | 19.54× |
| N=50,000 | Prove bus | 13,113,270,435 | 556,353,381 | 23.57× |
| N=50,000 | Bus GKR | 8,345,135,874 | 279,568,502 | 29.85× |
| N=50,000 | Prove constraints | 2,454,887,429 | 124,265,493 | 19.76× |

Relative to the executable late-join report, bus instructions fall 8.3% at N=1,000 and 4.9% at N=50,000; constraints fall 21.3% and 6.6%. GKR instruction counts are unchanged within variation. The five-times target and the end-to-end honest-message completeness theorem remain open.

## Honest normalized GKR round transcripts

`MessageRefinement.childRestriction_endpoint` identifies every packed low/high child endpoint with the original product-level MLE at the sampled prefix and its Boolean suffix. `roundPolynomial_honest` identifies the complete three-sided, equality-weighted polynomial with `GrandProduct.partialPolynomial`; `roundTailPacked_honest` identifies every transmitted coefficient with `GrandProduct.partialMessage`. `gkrRound_honest` proves the exact message, sampled challenge and writer transition. `gkrRounds_honest` carries that equality through the complete executable parent-coordinate loop, including the retained message and challenge arrays. The reference strategy uses the retained protocol's message constructor rather than a second arithmetic implementation.

The branch includes the merge of `origin/main` at `ee0141a`, retaining CompPoly `9e0e342` and CompStark `9dd2738e` and taking main's ArkLib `14ea6fc` and VCVio `c6dd01e` pins. The changed dependencies are rebuilt in the bus worktree's independent package copy. Outer-layer transcript composition, the table scalar-claim invariant and the end-to-end completeness theorem remain required; the five-times performance target remains unmet.

## Complete honest GKR descent

`LayerMessageRefinement.proveGkr_honest` identifies the successful native GKR result and complete writer with the retained protocol's honest strategy. The theorem includes the announced roots, odd binary head, every normalized radix-four round, all child openings, every sampled challenge, and the terminal leaf claims. `gkrLayer_even_honest`, `gkrLayer_odd_honest` and `gkrLayers_honest` compose exact state equality across the production schedule. The proof uses `GrandProduct.partialMessage`, `childValue`, `level` and `mle` directly. The table scalar-claim invariant, full bus source assembly bridge, end-to-end completeness and the five-times performance target remain open. This proof change leaves executable kernels unchanged; the zero/unit-monomial table above remains the latest performance measurement.

## Original-column table cofactor and cubic claims

`TableMessageRefinement.tableRestriction_round_evaluate` identifies the packed cofactor polynomial at every round point with the equality-weighted sum of the original factor columns restricted on the sampled high suffix. `tableRestriction_cubic_evaluate` derives the exact compressed message and next scalar claim from the original-column Boolean sum and waiting debt, including the zero equality-coordinate branch. The six-table aggregate claim, its preservation across late joins and the full bus source assembly bridge remain required for end-to-end completeness. Executable kernels are unchanged by these proofs.

## Six-table cofactor aggregation

`TableAggregateRefinement.tableCoefficients_refines` identifies the production effectful endpoint accumulator with the selected endpoint and slope of the weighted sum of all six active table quadratics. `tableQuadraticCoefficients_evaluate` identifies that sum at every challenge with the original factor-column restrictions. `tableAggregate_cubic_evaluate` derives the exact compressed cubic and next scalar claim from the aggregate running-claim equation, including the waiting-table debt. These identities take the current aggregate claim as a premise; `TableClaimRefinement.tableRounds_claim` carries that equation across the executable schedule. Benchmark and profile provenance includes `lakefile.lean`, so compiler-setting changes affect the runtime-source digest.

## Certified zero-slope folds

CompStark `cd460cbbf8c86a98b063ff7cea57b05ea9817cff` skips zero-slope prepared interpolation using direct word comparisons. The shared six-map plan includes a kernel-checked agreement certificate, so the shortcut preserves interpolation for every constructible plan. CompStark’s full build, native tests and performance gate pass, including ordinary and constant-pair folds. The consolidated CompPoly, ArkLib and VCVio pins are unchanged. The [single-worker comparison](../bench/bus-equal-fold.json) checks complete SET/N=1,000/N=50,000 transcript bytes and records three interleaved repetitions.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,521,754,338 | 94,162,990 | 26.78× |
| N=1,000 | Bus GKR | 1,882,737,961 | 50,689,436 | 37.14× |
| N=1,000 | Prove constraints | 144,706,718 | 8,222,040 | 17.60× |
| N=50,000 | Prove bus | 12,721,945,017 | 556,379,865 | 22.87× |
| N=50,000 | Bus GKR | 8,007,958,349 | 279,576,863 | 28.64× |
| N=50,000 | Prove constraints | 2,196,692,188 | 124,247,543 | 17.68× |

Against the zero/unit-monomial measurement, instructions fall 5.7%/3.0% for bus, 4.5%/4.0% for GKR, and 10.0%/10.5% for constraints at N=1,000/N=50,000. The measured ratios in this report range from 17.60× to 37.14×, above the five-times target. Compiler CPU targeting does not improve the aggregate bus or GKR spans on these inputs; the production build uses the default target.

## Scalar claims through the actual late-join loop

`TableClaimRefinement.tableRoundStep_claim` and `tableRounds_claim` preserve the full six-table Boolean-cube scalar invariant through the actual executable transitions, including the endpoint reconstruction, shared challenge, column folds, late joins and waiting-sigma monomial. `tableInitial_claim` establishes the actual prover’s initial claim; `tableRounds_complete_claim` composes the complete schedule. `TableSigmasCorrect` states the remaining initial-debt obligation against the original joined factor-column cubes. `TableSigmasCorrect` is an explicit premise against the original factor-column cubes, separate from witness satisfaction and the source-assembly protocol correspondence. The full build, native tests and bus namespace axiom audit pass with warnings treated as errors.

## Marked profile with zero-slope folds

The [N=50,000 replay](../bench/bus-profile-equal-fold.json) measures each requested subphase, every product-tree layer and each table summand round; every replay checks complete Rust bytes. Relative to the prepared-equality profile, GKR folds fall from 834.6M to 497.5M instructions. GKR messages remain the dominant kernel at 5.54B, followed by fingerprinting at 2.10B and the first product layer at 958.5M. Table summands use 805.2M, joins 562.4M, terminal openings 384.1M and folds 171.1M instructions. Xi batching uses 9.6M. These individual replays include mark overhead and are diagnostic rather than additive phase totals.

| Kernel | Instructions |
| --- | ---: |
| Fingerprinting | 2,097,985,238 |
| Leaf build | 45,778,561 |
| First product layer | 958,481,866 |
| GKR messages | 5,539,165,485 |
| GKR folds | 497,515,430 |
| Table joins | 562,427,203 |
| Table summands | 805,224,471 |
| Table folds | 171,061,965 |
| Terminal openings | 384,099,198 |
| Xi batching | 9,596,489 |

## Selector factors inside base-row monomials

`baseMonomialFast_eq` proves that zero-selector short-circuiting and unit-factor dispatch preserve every complete base-row monomial. The [single-worker comparison](../bench/bus-selector-monomials.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 Rust byte checks. Bus instructions fall 1.2% at N=1,000 and 5.8% at N=50,000 relative to the zero-slope-fold report. GKR and constraint counts are unchanged within variation.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,492,428,636 | 94,190,114 | 26.46× |
| N=1,000 | Bus GKR | 1,882,737,938 | 50,675,416 | 37.15× |
| N=1,000 | Prove constraints | 144,706,657 | 8,222,344 | 17.60× |
| N=50,000 | Prove bus | 11,984,896,912 | 556,415,351 | 21.54× |
| N=50,000 | Bus GKR | 8,007,750,167 | 279,574,545 | 28.64× |
| N=50,000 | Prove constraints | 2,196,702,142 | 124,261,430 | 17.68× |

## Honest initial debts and source dimensions

`SourceRefinement.buildLeaves_size`, `nativeBusDepth` and `prove_point_size` identify the production source lengths, common GKR depth and recycled-point dimension with the retained bus layout. `logicalStack_fits` supplies the full padded logical-stack shape from witness caps and constraints. `TableSigmaRefinement.prove_sigmas` follows the actual successful bus result to its original-row accumulators; `formSigma_refines` identifies their Boolean cubes. `paddingRow_constraints`, `Input.Refines.constraints` and `logicalStack_ridersZero` establish vanishing AIR residuals on executed and padded rows. `tableRowCube_ofForm` and `tableForms_cube` carry those cubes through grouping, normalization and xi batching. `prove_tableSigmas_correct` discharges `TableSigmasCorrect` for actual successful honest bus inputs, including the recycled-point bound. `tableRounds_honest_claim` therefore proves the complete actual late-join scalar invariant without an initial-debt premise, and `execute_tableRounds_honest_claim` composes it with successful capped native execution.

The operational sigma loops are shared definitions; the marked xi span includes both form construction and side-debt batching. The [single-worker report](../bench/bus-honest-sigmas.json) checks complete SET/N=1,000/N=50,000 bytes and retains three interleaved repetitions. Full source assembly, exact table-transcript correspondence with the retained protocol and their end-to-end completeness composition are separate obligations.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,491,487,789 | 94,174,502 | 26.46× |
| N=1,000 | Bus GKR | 1,882,742,998 | 50,678,819 | 37.15× |
| N=1,000 | Prove constraints | 144,706,656 | 8,222,377 | 17.60× |
| N=50,000 | Prove bus | 11,955,073,101 | 556,408,429 | 21.49× |
| N=50,000 | Bus GKR | 8,007,999,159 | 279,590,072 | 28.64× |
| N=50,000 | Prove constraints | 2,196,700,574 | 124,270,779 | 17.68× |

## Five-point GKR cofactor multiplication

The native weighted quartic evaluates its two quadratic cofactors at zero, one, infinity, the cubic generator y, and y+1. The relation y³=y+1 makes both interpolation maps coordinate moves and XORs, reducing general extension products per row from fourteen to thirteen. `quarticShift_toField` and `weightedQuarticTailGeneral_eq` prove exact agreement with the reference quartic for every input. The [single-worker report](../bench/bus-fivepoint-quartic.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 Rust byte checks. GKR instructions fall 2.8%/2.9% at N=1,000/N=50,000 relative to the honest-sigma report; bus instructions fall 2.1%/2.0%. The five-times target is unmet.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,439,239,516 | 94,158,843 | 25.91× |
| N=1,000 | Bus GKR | 1,830,494,223 | 50,677,022 | 36.12× |
| N=1,000 | Prove constraints | 144,706,749 | 8,223,454 | 17.60× |
| N=50,000 | Prove bus | 11,720,480,512 | 556,390,634 | 21.07× |
| N=50,000 | Bus GKR | 7,773,339,371 | 279,567,608 | 27.80× |
| N=50,000 | Prove constraints | 2,196,703,558 | 124,252,662 | 17.68× |

## Five-point marked replay

The [N=50,000 counter-marked replay](../bench/bus-profile-fivepoint.json) checks complete leaves, coefficients, challenges and terminal openings against Rust after each of its 43 replays. The source hash matches the five-point implementation above. The GKR message accumulator remains the largest measured kernel; selector dispatch reduces fingerprinting to 1.811B instructions. The largest three table-summand rounds account for 84.8% of all table-summand instructions, so their packed extension arithmetic dominates that phase.

| Kernel | Instructions | Calls |
| --- | ---: | ---: |
| fingerprint-setup | 46,992,978 | 153 |
| fingerprinting | 1,811,239,293 | 153 |
| leaf-build | 45,779,146 | 153 |
| tree-2 | 958,532,895 | 3 |
| tree-4 | 239,670,091 | 3 |
| tree-6 | 59,971,399 | 3 |
| tree-8 | 15,018,262 | 3 |
| tree-10 | 3,782,092 | 3 |
| tree-12 | 964,083 | 3 |
| tree-14 | 257,078 | 3 |
| tree-16 | 97,011 | 3 |
| tree-18 | 42,904 | 3 |
| tree-binary | 24,770 | 3 |
| gkr-equality | 192,359,033 | 81 |
| gkr-pack | 274,563,605 | 90 |
| gkr-messages | 5,304,552,624 | 81 |
| gkr-prepare | 95,284,589 | 81 |
| gkr-folds | 497,449,730 | 81 |
| xi-batching | 9,636,416 | 1 |
| table-equality | 74,140,523 | 16 |
| table-pack | 118,080,843 | 22 |
| table-join | 562,423,375 | 6 |
| table-summands | 805,224,615 | 53 |
| table-prepare | 18,831,867 | 16 |
| table-folds | 170,952,512 | 53 |
| table-opening-prepare | 18,735,619 | 1 |
| table-openings | 384,077,648 | 1 |

Per-round table-summand counters, from remaining coordinate 15 down to 0, are 343,639,467; 226,368,989; 113,188,971; 56,600,651; 28,304,322; 14,154,272; 7,082,211; 4,896,388; 4,501,348; 2,611,431; 1,754,804; 1,043,778; 532,920; 294,829; 175,754; and 94,052 instructions. Mark overhead is included; these diagnostic counts are separate from the three-repetition whole-phase table.

## Retained source selectors

`SourceRefinement.selector_refines` identifies the native selector accumulator with `Protocol.Bus.selectorWeight` for every depth, block height, offset and point, including defaulted point coordinates. The proof follows the actual native multiplication order and the block-offset bit decomposition. The full library build, tests and bus namespace axiom audit pass with warnings treated as errors. Executable kernels and the five-point measurement table are unchanged.

## Inactive packed factors

Packed endpoint accumulation tests both endpoints of a shared left factor before reading its right-column pair. Zero left factors leave the ordered endpoint and quadratic-slope state unchanged. `rowNonzeroWith_eq`, `endpointZeroStep_zero`, `endpointOneStep_zero` and `endpointRoundNonzero_eq` prove exact agreement for every packed input, including both selected-endpoint branches. The [single-worker report](../bench/bus-inactive-factors.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 Rust byte checks. Constraint instructions fall 1.6% at N=1,000 and 3.9% at N=50,000 relative to the five-point report; bus and GKR counts are unchanged within variation. The full library, tests and bus namespace axiom audit pass with warnings treated as errors. The five-times target and end-to-end completeness remain open.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,439,246,693 | 94,169,164 | 25.90× |
| N=1,000 | Bus GKR | 1,830,494,611 | 50,683,067 | 36.12× |
| N=1,000 | Prove constraints | 142,363,576 | 8,223,091 | 17.31× |
| N=50,000 | Prove bus | 11,720,480,472 | 556,369,209 | 21.07× |
| N=50,000 | Bus GKR | 7,773,238,891 | 279,577,978 | 27.80× |
| N=50,000 | Prove constraints | 2,110,162,354 | 124,251,102 | 16.98× |

## Actual source-collection degree bounds

`SourceCollection` carries the native writer, side/table forms, opening deduplication and aligned source offset. `sourceOpenings`, `collectSource`, `collectSide` and `collectSources` are the production source traversal. Successful opening effects preserve the exact pure form update and advance the offset once. `FormDegreeRefinement` proves expression compilation, coefficient merging and normalization preserve monomial degrees; real scheduled sources and AIR constraints are quadratic. `collectSources_quadratic`, `prove_forms_quadratic`, `prove_tableForms_quadratic` and `prove_tableFactors_linear` discharge the actual production degree and affine-factor premises without assumed bus-form bounds. The full library, tests and bus namespace axiom audit pass with warnings treated as errors.

The [single-worker comparison](../bench/bus-source-collection.json) retains complete SET/N=1,000/N=50,000 Rust byte checks and three interleaved repetitions. The source traversal leaves instruction counts unchanged within variation. Full source-value correspondence, exact retained table transcripts, their end-to-end completeness composition and the five-times performance target remain open.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,439,339,264 | 94,180,321 | 25.90× |
| N=1,000 | Bus GKR | 1,830,494,198 | 50,667,851 | 36.13× |
| N=1,000 | Prove constraints | 142,369,054 | 8,223,578 | 17.31× |
| N=50,000 | Prove bus | 11,720,582,710 | 556,374,327 | 21.07× |
| N=50,000 | Bus GKR | 7,773,321,212 | 279,541,302 | 27.81× |
| N=50,000 | Prove constraints | 2,110,100,265 | 124,247,958 | 16.98× |

## Shape-certified packed GKR reads

`readPackedChild` and `roundTailExactLoop` use a shared full-row shape certificate for all nine packed scalar reads in each GKR summand. `roundTailExactLoop_eq` proves the complete machine-indexed loop equal to the ordered padded accumulator; `roundTailPackedExact_eq` covers every input shape. The full-shape native path avoids per-child padding branches and temporary input scalar allocations. The [single-worker comparison](../bench/bus-direct-gkr-reads.json) retains complete SET/N=1,000/N=50,000 Rust byte checks and three interleaved repetitions. Relative to the source-collection report, GKR instructions fall 2.9%/2.8% at N=1,000/N=50,000; full bus instructions fall 2.2%/1.9%. The full test suite and bus namespace axiom audit pass with warnings treated as errors. The five-times target remains unmet.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,386,871,103 | 94,196,610 | 25.34× |
| N=1,000 | Bus GKR | 1,778,011,432 | 50,690,682 | 35.08× |
| N=1,000 | Prove constraints | 142,369,043 | 8,223,301 | 17.31× |
| N=50,000 | Prove bus | 11,501,880,594 | 556,373,904 | 20.67× |
| N=50,000 | Bus GKR | 7,554,462,353 | 279,533,847 | 27.03× |
| N=50,000 | Prove constraints | 2,110,211,483 | 124,263,057 | 16.98× |

## Three-map base-field folds and terminal composition

CompStark `9f4f4ef7a088aeff7ce346c35b619d97daf58cbf` certifies the three coordinate maps as well as the six-map extension product. Prepared interpolation uses three maps while its input slope lies in the base field. The upstream native tests, axiom audit, Rust interpolation comparison and 79-phase instruction gate pass. The [single-worker bus comparison](../bench/bus-base-fold.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 byte checks. The large constraint phase uses 0.24% fewer instructions than the shape-certified GKR report; the small constraint phase uses 0.40% more. These changes leave the five-times target unmet.

| Workload | Span | Lean ms | Rust ms | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| N=1,000 | Prove bus | 192.599 | 14.836 | 2,392,745,380 | 94,155,902 | 25.41× |
| N=1,000 | Bus GKR | 140.849 | 7.274 | 1,780,998,340 | 50,668,896 | 35.15× |
| N=1,000 | Prove constraints | 11.831 | 1.119 | 142,943,445 | 8,225,416 | 17.38× |
| N=50,000 | Prove bus | 948.751 | 94.158 | 11,471,665,671 | 556,377,843 | 20.62× |
| N=50,000 | Bus GKR | 589.775 | 40.589 | 7,555,914,277 | 279,580,971 | 27.03× |
| N=50,000 | Prove constraints | 238.244 | 17.068 | 2,105,068,384 | 124,265,939 | 16.94× |

`TableTerminalRefinement.eval_linear_mle` commutes every affine factor with its original logical-column extensions. `tableState_terminal_polynomial` and `tableRounds_terminal_summand` identify the complete late-join loop's final scalar with the retained table summand at the actual sampled point. `proveTables_terminal_check` proves that the actual transmitted terminal column values satisfy the verifier formula and all exported claims. `busOutput_terminal` composes the full GKR leaf claim and vanishing riders with logical boundary values. `execute_bus_table_terminal` combines these facts with successful capped native execution without assumed AIR constraints, bus-form degrees or sigma obligations. It assumes successful execution and both native proving calls. The retained bus output uses logical boundary values; exact native boundary-message traversal and parsing of the complete table stream are separate proof obligations.

## Complete native table-protocol path

`TableTranscriptRefinement.tableRounds_transcript` constructs a path of `Protocol.TableSumcheck.roundsProtocol` from every successful actual native round loop. `TablePathFollows` ties each compressed coefficient block, sampled receiver challenge and terminal table-value block to the native writer. `prove_table_target` identifies the actual initial scalar with `TableSumcheck.target` using the original-row bus shares and the complete retained bus endpoint. `proveTables_protocol_path` proves that the actual retained parser accepts the entire path, exports exactly the native terminal column claims, and satisfies its terminal relation. `execute_bus_table_protocol_path` starts table proving with the bus prover's returned writer and discharges constraints, caps and input refinement from successful capped native execution. The theorem assumes successful execution and proving calls; the retained bus endpoint still takes its boundary values from the logical stack. The full test driver, bus namespace axiom audit and verifier performance gate pass with warnings treated as errors. Executable kernels are unchanged from the three-map report.

## Native boundary transcript and composed refinement

`BoundaryOpeningRefinement` proves exact logical values for each native memory/finalization opening and the complete three-side source traversal, preserving deduplication, errors and the final writer. `Completeness.execute_bus_table_refines` combines successful capped execution with the honest full GKR transcript, that boundary traversal, the retained bus terminal predicate and the accepting actual table protocol path. It assumes successful execution and proving calls. It does not establish native prover totality or construct the full retained bus parser path. The executable kernels and measured comparison are unchanged.

## Five-product extension arithmetic

CompStark `d21d89b535826801a5a9ecb50a975e799be4a575` provides kernel-checked five-product multiplication for the cubic extension. Evaluation uses zero, one, infinity and the two adjacent base-field points X and X+1; shifts and prefix XORs implement the required inverses. Its full library/native tests, sumcheck namespace axiom audit and 80-phase instruction gate pass. The generic kernel is merged into CompStark main before this pin. General bus arithmetic and the quartic GKR messages use it; zero, unit and base-field dispatch retain their specialized paths.

The [single-worker comparison](../bench/bus-five-product.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 byte checks. Relative to the three-map report, bus instructions fall 4.9%/4.7%, GKR instructions fall 6.5%/6.8%, and constraint instructions fall 0.5%/1.8% at N=1,000/N=50,000. Wall times are loaded-host diagnostics; host scheduling varies substantially across repetitions. The five-times instruction target remains unmet.

| Workload | Span | Lean ms | Rust ms | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| N=1,000 | Prove bus | 470.785 | 16.394 | 2,274,857,990 | 94,168,321 | 24.16× |
| N=1,000 | Bus GKR | 229.719 | 7.333 | 1,664,605,076 | 50,676,771 | 32.85× |
| N=1,000 | Prove constraints | 12.072 | 1.217 | 142,197,757 | 8,221,090 | 17.30× |
| N=50,000 | Prove bus | 1,413.873 | 109.560 | 10,931,692,881 | 556,412,302 | 19.65× |
| N=50,000 | Bus GKR | 777.412 | 42.021 | 7,045,016,505 | 279,562,486 | 25.20× |
| N=50,000 | Prove constraints | 305.769 | 18.339 | 2,066,226,356 | 124,249,965 | 16.63× |

## Word-accumulator prepared forms

`evalPreparedBaseLoop_eq` proves that three unboxed word accumulators preserve the complete ordered prepared-form sum. The compiled evaluator carries those words through the term loop and constructs the output scalar once. The [single-worker report](../bench/bus-word-accumulator.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 byte checks. Relative to five-product arithmetic, full bus instructions fall 1.47%/2.28% and constraint instructions fall 2.18%/2.22% at N=1,000/N=50,000. GKR counts are unchanged within variation. The five-times instruction target remains unmet.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,241,352,807 | 94,149,015 | 23.81× |
| N=1,000 | Bus GKR | 1,664,601,397 | 50,675,257 | 32.85× |
| N=1,000 | Prove constraints | 139,099,750 | 8,223,846 | 16.91× |
| N=50,000 | Prove bus | 10,682,674,446 | 556,382,071 | 19.20× |
| N=50,000 | Bus GKR | 7,045,088,855 | 279,563,125 | 25.20× |
| N=50,000 | Prove constraints | 2,020,439,791 | 124,249,701 | 16.26× |

The [five-product marked replay](../bench/bus-profile-five-product.json) retains counter marks for fingerprinting, leaf assembly, every tree layer, GKR messages and folds, xi batching, table joining, each round's summands, folds and openings. Its large-workload dominant counters are 4,669,891,368 instructions for GKR messages, 1,811,301,485 for fingerprinting, 1,190,768,716 across product-tree layers, 682,838,076 for table summands, 562,639,728 for table joining and 521,246,864 for GKR folds. Those counters precede the word-accumulator replacement.

## Unboxed GKR coefficients

`roundTailWordLoop_eq` proves that twelve word accumulators preserve the complete shape-certified GKR row loop, including arbitrary starting indices and coefficient vectors. The native loop constructs the coefficient vector on exit. The [single-worker comparison](../bench/bus-word-gkr.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 Rust byte checks. Relative to the prepared-form word accumulator, GKR instructions fall 3.28%/3.11% and full bus instructions fall 2.43%/2.05% at N=1,000/N=50,000. Constraint counts are unchanged within variation. The five-times target remains unmet.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,186,850,077 | 94,167,558 | 23.22× |
| N=1,000 | Bus GKR | 1,610,083,057 | 50,682,070 | 31.77× |
| N=1,000 | Prove constraints | 139,099,987 | 8,223,461 | 16.92× |
| N=50,000 | Prove bus | 10,463,869,015 | 556,372,617 | 18.81× |
| N=50,000 | Bus GKR | 6,826,104,448 | 279,576,041 | 24.42× |
| N=50,000 | Prove constraints | 2,020,408,222 | 124,254,022 | 16.26× |

## Complete retained bus and table parsing

`GkrTranscriptRefinement.proveGkr_transcript` checks the entire actual binary/radix-four descent against `GrandProduct.result`: normalized cofactor tails, the combiner, child openings, interpolation challenges, every intermediate product check and the final leaf claim. `BusTranscriptRefinement.prove_bus_protocol_path` proves that the complete native bus path parses to `retainedBusOutput`, including equality of push/pull roots, the honest count root's nonzero check and the complete logical boundary traversal. The count proof covers executed rows, corrected padding and implicit identity leaves. `BusPathFollows` ties the retained path's messages and challenges to the same writer used by native proving.

`Completeness.execute_bus_table_protocol_complete` connects successful capped native execution and both proving calls to accepting paths of `Protocol.Bus.protocol` and `Protocol.TableSumcheck.protocol`, with their actual terminal claims and predicates on the committed logical witness. Its hypotheses include successful proving calls; it does not establish native prover totality. These proof modules leave executable kernels unchanged, so the unboxed-GKR comparison table above remains the measured performance result. The five-times instruction target remains unmet.

The full library build and `lake test` pass with warnings treated as errors, including the bus namespace axiom audit and verifier instruction gate. A separate compiled N=50,000 regression checks the complete bus/table stream against Rust.

## Unboxed table endpoint accumulators

`endpointRowWordLoop_eq`, `endpointRowWords_eq` and `endpointRoundWords_eq` prove that six word accumulators preserve the selected endpoint and quadratic slope of every packed factor loop, including inactive factors, arbitrary starting indices and both endpoint branches. The compiled path constructs the two row scalars on exit. The [single-worker comparison](../bench/bus-word-table.json) retains three interleaved repetitions and complete SET/N=1,000/N=50,000 Rust byte checks. Relative to the unboxed-GKR report, constraint instructions fall 0.73% at N=1,000 and 2.83% at N=50,000; bus and GKR counts are unchanged within variation. The full library build, tests, bus namespace axiom audit and verifier instruction gate pass with warnings treated as errors. The five-times target and native prover totality remain open.

| Workload | Span | Lean instructions | Rust instructions | Ratio |
| --- | --- | ---: | ---: | ---: |
| N=1,000 | Prove bus | 2,186,848,962 | 94,167,167 | 23.22× |
| N=1,000 | Bus GKR | 1,610,083,010 | 50,688,417 | 31.76× |
| N=1,000 | Prove constraints | 138,083,500 | 8,221,561 | 16.80× |
| N=50,000 | Prove bus | 10,463,916,489 | 556,384,562 | 18.81× |
| N=50,000 | Bus GKR | 6,826,147,875 | 279,554,237 | 24.42× |
| N=50,000 | Prove constraints | 1,963,328,345 | 124,249,280 | 15.80× |

The [large-workload marked profile](../bench/bus-profile-word-table.json) checks all leaves, GKR and table bytes after each replay and records every tree layer and table round. Counts include acknowledged boundary overhead.

| Sub-phase | Instructions |
| --- | ---: |
| fingerprinting | 1,684,633,116 |
| leaf-build | 45,781,518 |
| gkr-equality | 162,830,592 |
| gkr-pack | 274,556,222 |
| gkr-messages | 4,451,083,296 |
| gkr-prepare | 95,284,091 |
| gkr-folds | 521,246,133 |
| xi-batching | 9,564,854 |
| table-equality | 63,094,550 |
| table-pack | 118,084,312 |
| table-join | 516,851,898 |
| table-summands | 625,752,526 |
| table-prepare | 18,835,968 |
| table-folds | 170,648,100 |
| table-opening-prepare | 18,735,787 |
| table-openings | 387,204,818 |
| tree-2 | 892,829,489 |
| tree-4 | 223,258,175 |
| tree-6 | 55,913,661 |
| tree-8 | 13,991,306 |
| tree-10 | 3,525,106 |
| tree-12 | 899,945 |
| tree-14 | 241,683 |
| tree-16 | 93,505 |
| tree-18 | 41,549 |
| tree-binary | 23,017 |

Per-round table-summand counts, from remaining coordinate 15 down to 0, are 266,705,895; 176,201,681; 88,105,239; 44,057,868; 22,033,133; 11,020,436; 5,517,250; 3,540,562; 3,441,924; 2,009,410; 1,396,515; 841,657; 431,663; 243,898; 150,058; 85,083 instructions.

## Counter provenance

The [process-counter audit](prover-counter-audit.md) traces the bus captures to default-inherited `perf stat` FIFO intervals and confirms the complete-prover native bus denominator with independent per-TID sums. These component fixtures and their phase boundaries are distinct from the audit’s complete SET/Fibonacci proofs; their denominators must not be interchanged.

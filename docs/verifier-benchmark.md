# Native byte verifier

`Wire.verifyBytesFast` takes a `Wire.FastSetup` whose physical-column claims, WHIR query weights, and schedule retain certified multilinear evaluators. `FastSetup.setup` erases those evaluators to the specification setup. The kernel-checked theorem `verifyBytesFast_eq` proves identical decisions for every setup, statement, bytecode and proof byte string. `verifyBytesFast_acceptance` transfers successful checks directly to `Wire.verifyBytes_acceptance` for a certified parameter bundle. The SET regression also proves that its erased setup equals the existing certified fixture setup.

Physical columns evaluate one equality tensor for their aligned stack interval. Reusable setup prepares all schema-column origins, the stack dimension, and the packed region's fixed high-coordinate selector once. Ring switching shares the Frobenius tower of each point coordinate and keeps lifted points as tensors. WHIR restrictions concatenate evaluation points; batches retain scalar combinations of evaluators. Query encoders prepare their normalized subspace recurrence constants and denominator inverses once, then retain one factor pair per queried coordinate. Sampled-column folds share the prefix equality tensor. GKR and public bytecode evaluation share equality tensors; public bytecode sums skip zero entries. No dimension-19 opening-weight table is materialized.

`Field.Native` supplies exactly equal compiler replacements for base and extension arithmetic dictionaries. Products use CompPoly's word kernels, extension powers use binary word exponentiation, mixed WHIR products use three base-field products, and `Keccak.Native` replaces VCVio's permutation/hash with CompStark's certified scalar implementation. Sparse Keccak transpose rows retain integer coefficients with their indices. Every replacement has a kernel-checked equality; the library axiom audit permits only `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduction

Run all Lean commands under the repository's memory cap:

```sh
systemd-run --user --scope -p MemoryMax=12G -- lake build LeanVmSecurityTests LeanVmExtraction fastWitnessTests verifierBench
systemd-run --user --scope -p MemoryMax=12G -- lake test
.lake/build/bin/verifierBench test
scripts/perf-gate
scripts/perf-gate --profile
scripts/perf-gate --profile-fibonacci
scripts/perf-gate --profile-whir
scripts/perf-gate --profile-outer
scripts/perf-gate --profile-outer-fibonacci
perf record -e cycles:u -F 199 -g -- .lake/build/bin/verifierBench sample-gkr
perf record -e cycles:u -F 199 -g -- .lake/build/bin/verifierBench sample-outer
```

`lake test` runs the compiled verifier regressions and the instruction gate, alongside the library and witness tests. The gate measures honest proofs, corrupted Merkle siblings and corrupted GKR roots for SET and Fibonacci. Its committed baseline records three-run median user-space instructions and observed variation; allowed regression is the larger of 0.5% and four times that variation. Improvements beyond 2% also require `scripts/perf-gate --update`, recording the win in the same change. Hardware counters must be available without multiplexing. Cycles and wall time are reported separately from the instruction gate. The same suite gates the production PCS phases on both complete proof fixtures; see [the PCS comparison](pcs-production.md).

For comparison with the pinned production Rust verifier, supply a clean read-only checkout at revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`:

```sh
python3 tests/rust/generate-verifier.py /path/to/leanMultisig
python3 scripts/bench-verifier.py
```

The harness uses the original source modules and arithmetic through a temporary crate inside `.lake`, checks the source revision and tracked cleanliness before and after, regenerates Fibonacci with the pinned prover, and writes `.lake/rust-verifier`. Its manifest records file lengths, hashes, and all production verifier decisions. Rust builds with `-C target-cpu=native`, thin LTO and one codegen unit. `scripts/bench-verifier.py` alternates three Lean/Rust runs, writes raw counters and load averages to `.lake/verifier-comparison.json`, and reports medians and ratios.

Both implementations read the identical fixture bytes before counting and parse proof bytes inside the counted interval. The public bytecode image is fixed: Rust's `Bytecode` initialization and Lean's program decoding and certified program-image cache occur outside verification marks. Lean's setup erasure retains the mathematical specification only as unevaluated functions; its factored evaluators and encoder plans belong to the reusable setup. The program-image cache carries an equality proof to `Commit.programBytes`. The measurements run one thread and include each marked verification's transcript, public equations, WHIR and authentication work. They exclude process startup, file I/O, and destruction of the returned result. The separate profile partitions SET and Fibonacci into parsing, replay, grinding, opened-path preparation, outer equations, GKR, claim construction, WHIR, and Merkle checks. Preparation and authentication share their Merkle expansions with WHIR. Diagnostic authentication runs before algebra; runtime authentication remains lazy and last. End-to-end comparisons use the complete verifier gate count.

The DEREF circuit emits memory reads in pointer/target/local order, matching the pinned Rust bus flush placement; its row soundness, completeness, and honest memory-message theorem use that order.

The native regressions require honest acceptance, six production-rejected mutations, exact transport/message/public-input serialization, and rejection of truncated/trailing proofs, malformed statement lengths, mismatched bytecode, and mismatched setup. Fibonacci uses the pinned CLI's N=1000 program, dimension 19, memory log-size 16, executed row counts `[1,1009,8,13,4,0]` and derived table heights `[0,10,3,4,2,9]`, and the same production WHIR ladder as SET.

## SET reference profile

The original compiled verifier at the task base, before the native replacements, executed 5,736,073,821,209 instructions across these diagnostic phases (656.203 seconds). Load averaged `9.44/14.22/17.83` before and `8.78/11.02/13.99` after. These are single-run phase counters, not a median or a Rust comparison.

| Phase | Instructions | Wall ms |
| --- | ---: | ---: |
| parse | 151,309,072 | 20.070 |
| replay | 527,917,289 | 46.796 |
| grinding | 348,838,120 | 28.898 |
| opened-path | 1,433,465,422 | 109.841 |
| outer | 103,345,178,705 | 10,143.211 |
| gkr | 317,851,148,653 | 32,097.152 |
| claims | 1,349,266,495,252 | 149,596.132 |
| whir | 3,961,755,077,892 | 464,053.869 |
| merkle | 1,394,390,804 | 106.692 |

## Measured comparison and remaining performance work

[Raw measurements](../bench/verifier-measurements.json) retain all three alternating Lean/Rust runs, diagnostic phase counters, CPU/toolchain/affinity, load averages, peak RSS, and the original SET profile. These measurements use the AMD Ryzen 7 3700X host under concurrent load; wall times are loaded-host diagnostics. Both implementations use portable field arithmetic without new externs. Counts below are three-run medians; each row verifies one proof byte string.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 4,529,243,425 | 146,983,050 | 30.81× | 444.842 | 11.559 |
| SET / bad Merkle sibling | 4,473,652,506 | 124,644,875 | 35.89× | 434.708 | 9.103 |
| SET / bad GKR root | 399,410,575 | 2,662,887 | 149.99× | 42.311 | 0.291 |
| Fibonacci / honest | 6,290,478,338 | 153,471,589 | 40.99× | 613.642 | 12.409 |
| Fibonacci / bad Merkle sibling | 6,233,267,040 | 130,989,930 | 47.59× | 623.904 | 9.907 |
| Fibonacci / bad GKR root | 542,575,446 | 2,729,148 | 198.81× | 53.751 | 0.304 |

The approximately 5× Rust instruction target is unmet. The fast path has no remaining refinement or acceptance-transfer proof holes. Further performance work needs to keep word carriers across complete GKR/public-algebra computations, reduce closure and specification-field allocation, and reject malformed GKR roots earlier in the equivalent decision procedure. Per-operation word multiplication still converts its inputs and result through the specification field representation. A 32-check GKR sampling workload attributes substantial self time to allocation/deallocation, GMP-backed values and closure calls. Fibonacci's larger public bytecode also makes its outer equations substantially more expensive.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,244,789 | 191,993,054 | 16.107 | 19.468 |
| replay | 142,309,477 | 199,876,049 | 15.713 | 19.587 |
| grinding | 110,167,040 | 154,936,274 | 11.505 | 14.804 |
| opened-path | 204,490,208 | 232,030,226 | 19.028 | 20.844 |
| outer | 315,714,438 | 1,861,021,854 | 31.470 | 183.017 |
| gkr | 2,539,626,534 | 2,561,785,668 | 267.123 | 259.448 |
| claim-ring-weight | 7,176,510 | 7,857,764 | 0.791 | 0.883 |
| claim-ring-target | 26,328,375 | 26,592,062 | 2.355 | 2.373 |
| claim-physical | 3,911,559 | 4,530,622 | 0.442 | 0.535 |
| claim-word | 137,079 | 205,203 | 0.055 | 0.066 |
| whir | 1,045,411,643 | 1,083,125,316 | 102.871 | 108.122 |
| merkle | 182,228,207 | 194,293,573 | 16.284 | 17.079 |

The diagnostic profile loads were `4.48/5.49/6.01` before SET and `4.48/5.46/6.00` after Fibonacci. Peak process RSS was 71,820 KiB for SET and 80,636 KiB for Fibonacci. The alternating end-to-end comparison records each run's load and RSS separately in the raw measurements. Diagnostic phases repeat opened-path construction and therefore must not be summed as an end-to-end verifier measurement. The original SET phase total and the optimized phase total also measure different claim-construction implementations; their comparison establishes the removal of dense specification work, while the end-to-end table establishes the remaining Rust gap.

## Word-carrier GKR

`Keccak.Gkr.Transport.map_accepts_iff` transports complete GKR acceptance through an injective ring homomorphism. `Wire.WordGkr.decision` applies this theorem to CompPoly's certified word extension, materializes every transcript coordinate once, and retains all GKR intermediate arithmetic in the three-word carrier. Its decision type is the original specification predicate. Both the GKR and public decision procedures have kernel-checked compiler equalities. Other phases still use specification-field values; conversion at the codec boundary across the complete verifier remains performance work.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 2,648,906,350 | 146,983,028 | 18.02× | 292.415 | 17.397 |
| SET / bad Merkle sibling | 2,591,646,892 | 124,644,867 | 20.79× | 364.718 | 13.846 |
| SET / bad GKR root | 399,279,379 | 2,662,886 | 149.94× | 68.134 | 0.449 |
| Fibonacci / honest | 4,387,254,701 | 153,471,614 | 28.59× | 645.695 | 18.872 |
| Fibonacci / bad Merkle sibling | 4,329,025,352 | 130,989,936 | 33.05× | 622.065 | 15.113 |
| Fibonacci / bad GKR root | 542,519,997 | 2,729,148 | 198.79× | 79.886 | 0.513 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,246,283 | 191,993,089 | 40.303 | 20.509 |
| replay | 142,309,476 | 199,876,049 | 15.456 | 20.000 |
| grinding | 110,167,040 | 154,936,274 | 11.177 | 14.947 |
| opened-path | 204,490,238 | 232,030,266 | 18.986 | 21.560 |
| outer | 315,714,586 | 1,861,021,888 | 31.592 | 182.465 |
| gkr | 657,724,596 | 658,950,065 | 72.635 | 58.653 |
| claim-ring-weight | 7,295,580 | 7,974,740 | 1.358 | 0.930 |
| claim-ring-target | 26,303,784 | 26,241,686 | 3.353 | 2.356 |
| claim-physical | 3,912,707 | 4,530,489 | 0.565 | 0.581 |
| claim-word | 137,079 | 205,203 | 0.067 | 0.075 |
| whir | 1,046,934,472 | 1,083,265,008 | 136.788 | 113.484 |
| merkle | 182,223,608 | 194,284,565 | 18.738 | 18.589 |

GKR instructions fall by 74.1% for SET and 74.3% for Fibonacci. The 5× Rust target is unmet. WHIR is the largest SET phase; outer public equations dominate Fibonacci. GKR still constructs per-layer tensors and intermediate fold tables. The diagnostic load was `9.05/7.09/6.33` before SET and `8.73/7.09/6.34` after Fibonacci, with peak RSS 70,272 / 76,160 KiB. Raw alternating runs retain their individual loads and memory measurements in `word_gkr` of the measurement archive.

## Shared GKR interpolation buffer

`WordGkr.layersBuffered` threads one owned 2,048-cell buffer across all twelve layers. `fillLoop` overwrites its next input table and `evalBuffer` folds each active prefix in place. Each pair uses `a + x * (b - a)`, one multiplication. The coordinate theorem proves untouched cells retain their input values and folded cells equal interpolation of their original source pair; `evalBuffer_eq`, `layerBuffered_eq` and `layersBuffered_eq` transfer this to the exact GKR acceptance predicate. Generated native code passes the consumed array to `lean_array_fset` and threads the returned array through the next iteration. Sparse transpose and equality tensor construction still allocate their own per-claim images.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 2,486,332,823 | 146,983,028 | 16.92× | 247.670 | 11.957 |
| SET / bad Merkle sibling | 2,428,715,838 | 124,644,852 | 19.49× | 242.580 | 9.355 |
| SET / bad GKR root | 399,278,630 | 2,662,886 | 149.94× | 41.985 | 0.295 |
| Fibonacci / honest | 4,224,697,787 | 153,471,588 | 27.53× | 408.190 | 12.653 |
| Fibonacci / bad Merkle sibling | 4,166,304,225 | 130,989,934 | 31.81× | 412.634 | 9.963 |
| Fibonacci / bad GKR root | 542,525,556 | 2,729,146 | 198.79× | 56.902 | 0.313 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,246,264 | 191,993,085 | 19.083 | 19.479 |
| replay | 142,309,475 | 199,876,048 | 15.263 | 19.869 |
| grinding | 110,167,041 | 154,936,273 | 11.323 | 14.837 |
| opened-path | 204,490,207 | 232,030,226 | 18.142 | 20.525 |
| outer | 315,714,431 | 1,861,021,954 | 31.332 | 183.821 |
| gkr | 495,083,718 | 496,289,567 | 42.084 | 40.971 |
| claim-ring-weight | 7,295,424 | 7,974,821 | 1.026 | 0.915 |
| claim-ring-target | 26,304,182 | 26,241,761 | 2.657 | 2.344 |
| claim-physical | 3,912,559 | 4,530,135 | 0.685 | 0.525 |
| claim-word | 137,079 | 205,203 | 0.081 | 0.064 |
| whir | 1,046,944,694 | 1,083,205,698 | 108.286 | 108.897 |
| merkle | 182,223,736 | 194,288,309 | 16.211 | 17.210 |

GKR instructions fall another 24.7%. Diagnostic loads were `[11.5302734375, 9.28369140625, 7.70703125]` before SET and `[11.34326171875, 9.32275390625, 7.73681640625]` after Fibonacci; peak RSS was 69,760 / 76,416 KiB. The 5× target is unmet. Raw profiles and alternating runs are retained under `buffer_gkr` in the measurement archive.

## Word-carrier public-table accumulation

`Protocol.mleWord` prepares one word equality tensor and retains all table products and summation in the word extension. Each nonzero public input is converted once; the result is converted once at this evaluator's interface. `mleWord_eq` certifies the exact multilinear extension for every public table and point. Sparse zero entries are skipped. The surrounding public protocol still uses specification-field values.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 2,485,037,692 | 146,983,035 | 16.91× | 242.577 | 12.018 |
| SET / bad Merkle sibling | 2,427,159,910 | 124,644,860 | 19.47× | 240.698 | 10.931 |
| SET / bad GKR root | 399,282,909 | 2,662,886 | 149.94× | 40.728 | 0.458 |
| Fibonacci / honest | 3,529,682,511 | 153,471,593 | 23.00× | 343.067 | 12.609 |
| Fibonacci / bad Merkle sibling | 3,469,880,086 | 130,989,940 | 26.49× | 339.082 | 10.009 |
| Fibonacci / bad GKR root | 542,556,593 | 2,729,148 | 198.80× | 56.154 | 0.329 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,246,275 | 192,005,293 | 28.772 | 19.419 |
| replay | 142,309,482 | 199,877,151 | 22.691 | 20.036 |
| grinding | 110,167,047 | 154,937,724 | 17.163 | 15.125 |
| opened-path | 204,490,217 | 232,033,706 | 27.758 | 21.161 |
| outer | 314,360,919 | 1,165,349,390 | 48.220 | 111.691 |
| gkr | 495,083,910 | 496,081,554 | 64.949 | 41.523 |
| claim-ring-weight | 7,294,958 | 8,001,738 | 1.492 | 0.966 |
| claim-ring-target | 26,304,109 | 26,257,823 | 3.734 | 2.464 |
| claim-physical | 3,912,634 | 4,546,633 | 0.659 | 0.537 |
| claim-word | 137,079 | 205,203 | 0.069 | 0.065 |
| whir | 1,046,941,218 | 1,084,642,503 | 162.845 | 111.906 |
| merkle | 182,226,734 | 194,301,927 | 25.110 | 17.587 |

Fibonacci's outer phase uses 37.4% fewer instructions. SET's outer phase changes by less than 1%. Diagnostic loads were `[16.439453125, 11.14111328125, 8.7646484375]` before SET and `[15.59619140625, 11.13623046875, 8.7890625]` after Fibonacci; peak RSS was 71,064 / 85,020 KiB. Raw evidence is retained under `word_outer`. The 5× Rust target remains unmet.

## Word-carrier WHIR evaluators

`EvaluatedWeight.wordEvaluate` accepts and returns three-word extension values, and its mandatory refinement field transports the result to the specification MLE. Tensor factors and combination coefficients are converted once when prepared; residuals concatenate prepared word coordinates. Permuted physical weights use the same word interface. Tensor evaluation uses one multiplication per affine factor, with zero/unit branches and the mixed three-product kernel for base-field right operands. Query encoders prepare word recurrence constants and denominator inverses once per level; each normalized subspace recurrence retains base-field words throughout. Sampled-column folds share one word equality tensor and retain word products and sums until their result interface. The sumcheck decoder, public protocol and final plaintext evaluator still expose specification-field values, so the complete verifier does not yet restrict conversion to its byte codec.

`queryStage_constant`, `recurrence_eq`, `recurrenceTower_get`, `foldWordEvaluated_eq` and `acceptsEvaluated_eq` certify the recurrence, sampled folds and complete resulting WHIR decision. There are no added trust assumptions.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 2,173,763,495 | 146,983,059 | 14.79× | 206.458 | 12.080 |
| SET / bad Merkle sibling | 2,113,854,968 | 124,644,858 | 16.96× | 208.526 | 9.566 |
| SET / bad GKR root | 399,253,468 | 2,662,898 | 149.93× | 42.284 | 0.343 |
| Fibonacci / honest | 3,216,885,548 | 153,471,603 | 20.96× | 310.333 | 12.756 |
| Fibonacci / bad Merkle sibling | 3,154,064,821 | 130,989,938 | 24.08× | 314.337 | 10.112 |
| Fibonacci / bad GKR root | 542,537,091 | 2,729,148 | 198.79× | 58.602 | 0.360 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,244,671 | 191,993,056 | 16.085 | 20.007 |
| replay | 142,309,475 | 199,876,050 | 14.828 | 20.882 |
| grinding | 110,167,041 | 154,936,275 | 11.375 | 15.627 |
| opened-path | 204,490,245 | 232,030,227 | 19.333 | 22.399 |
| outer | 314,360,947 | 1,165,344,002 | 31.394 | 117.235 |
| gkr | 495,083,886 | 496,078,132 | 41.824 | 41.621 |
| claim-ring-weight | 13,550,213 | 14,500,912 | 1.496 | 1.788 |
| claim-ring-target | 26,325,234 | 26,320,876 | 2.398 | 2.473 |
| claim-physical | 11,439,785 | 11,922,831 | 1.176 | 1.320 |
| claim-word | 237,073 | 301,906 | 0.062 | 0.115 |
| whir | 721,999,756 | 756,788,369 | 72.848 | 76.542 |
| merkle | 182,226,247 | 194,289,574 | 16.308 | 17.324 |

WHIR phase instructions fall by 31.0% for SET and 30.2% for Fibonacci. Claim preparation rises by about 14 million instructions because word coefficients are retained eagerly. Diagnostic loads were `[7.27587890625, 8.2216796875, 8.2314453125]` before SET and `[6.92529296875, 8.115234375, 8.1962890625]` after Fibonacci; peak RSS was 76,832 / 85,164 KiB. Raw evidence is retained under `word_whir`. The approximately 5× target is unmet.

## Shared public bytecode tensor

`WordOuter.codeColumns` prepares a single equality tensor for all eleven public bytecode columns, retains the accumulation in the word extension and multiplies base-field entries with the mixed kernel. `codeColumns_get` certifies every column; `boundaryLeafShared_eq` certifies all bus boundaries. Exactly equal compiler replacements for the bus and outer endpoint expose the prepared evaluator at native compilation.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 2,173,222,876 | 146,983,051 | 14.79× | 205.699 | 11.760 |
| SET / bad Merkle sibling | 2,113,321,133 | 124,644,875 | 16.95× | 200.580 | 9.157 |
| SET / bad GKR root | 399,253,874 | 2,662,886 | 149.93× | 39.839 | 0.288 |
| Fibonacci / honest | 2,695,893,469 | 153,471,589 | 17.57× | 252.898 | 12.438 |
| Fibonacci / bad Merkle sibling | 2,633,553,081 | 130,989,933 | 20.11× | 250.729 | 10.024 |
| Fibonacci / bad GKR root | 542,567,704 | 2,729,136 | 198.81× | 56.840 | 0.334 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,244,788 | 191,993,088 | 14.870 | 19.201 |
| replay | 142,309,474 | 199,876,301 | 14.431 | 19.816 |
| grinding | 110,167,041 | 154,936,432 | 10.930 | 14.731 |
| opened-path | 204,490,213 | 232,030,292 | 17.872 | 21.470 |
| outer | 313,827,178 | 644,286,730 | 32.455 | 60.340 |
| gkr | 495,084,041 | 496,070,584 | 39.936 | 39.749 |
| claim-ring-weight | 13,551,627 | 14,497,818 | 1.524 | 1.781 |
| claim-ring-target | 26,326,423 | 26,309,607 | 2.338 | 2.407 |
| claim-physical | 11,440,041 | 11,925,663 | 1.197 | 1.229 |
| claim-word | 237,073 | 301,736 | 0.082 | 0.108 |
| whir | 722,034,145 | 755,368,032 | 67.532 | 71.767 |
| merkle | 182,220,733 | 194,290,598 | 15.648 | 16.976 |

Fibonacci's outer equations use 44.7% fewer instructions; SET changes by less than 1%. WHIR is the largest phase on both fixtures. Diagnostic loads were `[3.58349609375, 5.52099609375, 7.0341796875]` before SET and `[3.6171875, 5.49560546875, 7.017578125]` after Fibonacci; peak RSS was 72,204 / 80,272 KiB. Raw measurements are retained under `shared_bytecode`. The approximately 5× target is unmet. `verifierBench sample-whir` repeats the SET WHIR verifier for native sampling profiles.

## Shared word query recurrences and direct basis words

`Pcs.evaluatedEncoding` prepares each stage's constant and denominator inverse once. `recurrenceTower` shares every unnormalized subspace value across all coordinates of one query. `EvaluatedWeight.wordFactors` retains the resulting normalized factors in the word carrier. `recurrence_eq` proves agreement with the mathematical subspace polynomials, and the mandatory `query_table` certificate identifies every exact encoder weight. `basis_word` kernel-checks the 64 flat basis bit words. `queryDomain_eq` certifies the fast query path's direct sum of those words.

| Change | SET WHIR instructions | Fibonacci WHIR instructions | SET honest instructions | Fibonacci honest instructions |
| --- | ---: | ---: | ---: | ---: |
| Shared bytecode tensor | 722,034,145 | 755,368,032 | 2,173,222,876 | 2,695,893,469 |
| Shared query recurrence | 719,256,029 | 746,553,462 | 2,168,823,430 | 2,688,641,972 |
| Direct word domain | 517,692,067 | 544,866,158 | 1,969,203,646 | 2,485,682,474 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,969,203,646 | 146,983,035 | 13.40× | 187.175 | 11.911 |
| SET / bad Merkle sibling | 1,910,991,157 | 124,644,853 | 15.33× | 184.384 | 9.423 |
| SET / bad GKR root | 399,258,003 | 2,662,886 | 149.93× | 40.380 | 0.317 |
| Fibonacci / honest | 2,485,682,474 | 153,471,609 | 16.20× | 241.892 | 13.416 |
| Fibonacci / bad Merkle sibling | 2,425,902,206 | 130,989,935 | 18.52× | 245.079 | 10.524 |
| Fibonacci / bad GKR root | 542,514,854 | 2,729,149 | 198.79× | 57.075 | 0.341 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,244,669 | 191,993,061 | 15.417 | 19.491 |
| replay | 142,309,488 | 199,876,053 | 23.363 | 19.990 |
| grinding | 110,167,048 | 154,936,274 | 17.989 | 15.100 |
| opened-path | 204,490,216 | 232,030,227 | 27.266 | 21.841 |
| outer | 313,827,245 | 644,286,752 | 48.176 | 61.692 |
| gkr | 495,084,065 | 496,070,559 | 64.049 | 41.111 |
| claim-ring-weight | 13,551,628 | 14,497,818 | 2.287 | 1.713 |
| claim-ring-target | 26,326,424 | 26,309,604 | 3.727 | 2.507 |
| claim-physical | 11,440,042 | 11,925,663 | 1.770 | 1.293 |
| claim-word | 237,073 | 301,736 | 0.099 | 0.112 |
| whir | 517,692,067 | 544,866,158 | 77.912 | 59.313 |
| merkle | 182,255,203 | 194,298,956 | 17.004 | 18.142 |

SET WHIR uses 28.3% fewer instructions than the shared-bytecode-tensor reference; Fibonacci uses 27.9% fewer. The WHIR subprofile (`scripts/perf-gate --profile-whir`) measures batches, round reconstruction, sampled folds, query preparation, terminal weight evaluation and final plaintext evaluation separately. Query preparation falls from 219,487,729 to 18,830,207 instructions. These instrumented subphases materialize intermediate query values and are diagnostic, not an end-to-end replacement. Diagnostic loads were `[10.57373046875, 9.09912109375, 8.10546875]` before SET and `[10.103515625, 9.0458984375, 8.09814453125]` after Fibonacci; peak RSS was 76,564 / 85,156 KiB. Raw snapshots are retained under `shared_query_tower`, `basis_certificate` and `word_domain`. The approximately 5× target remains unmet. Protocol decoding and public algebra still expose specification-field values; conversion confined to the codec across the complete verifier remains outstanding.

## Complementary equality-tensor products

`Keccak.Gkr.cubeWeightsShared` computes the high half of each tensor expansion once and obtains the complementary low half by subtraction. `cubeWeights_shared` certifies equality over every commutative ring. `nextClaimShared` retains the tensor as a shared array before its sparse-transpose input loop; `nextClaim_shared` certifies the complete next claim. Native code constructs the tensor before the 1,600-position input loop.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,871,021,142 | 146,983,054 | 12.73× | 172.384 | 11.505 |
| SET / bad Merkle sibling | 1,812,839,101 | 124,644,877 | 14.54× | 170.093 | 9.141 |
| SET / bad GKR root | 399,257,815 | 2,662,886 | 149.93× | 38.465 | 0.299 |
| Fibonacci / honest | 2,371,149,368 | 153,471,607 | 15.45× | 219.712 | 12.091 |
| Fibonacci / bad Merkle sibling | 2,311,321,212 | 130,989,929 | 17.65× | 218.717 | 9.558 |
| Fibonacci / bad GKR root | 542,566,294 | 2,729,137 | 198.81× | 54.497 | 0.318 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,244,740 | 191,993,054 | 16.263 | 18.735 |
| replay | 142,309,480 | 199,876,052 | 16.016 | 19.518 |
| grinding | 110,167,041 | 154,936,274 | 11.896 | 14.661 |
| opened-path | 204,490,207 | 232,030,225 | 18.226 | 20.314 |
| outer | 313,816,901 | 627,926,232 | 32.241 | 59.548 |
| gkr | 396,911,820 | 397,898,190 | 33.249 | 31.574 |
| claim-ring-weight | 13,551,709 | 14,497,817 | 1.539 | 1.638 |
| claim-ring-target | 26,326,422 | 26,309,605 | 2.323 | 2.394 |
| claim-physical | 11,439,788 | 11,925,830 | 1.207 | 1.233 |
| claim-word | 237,159 | 301,736 | 0.061 | 0.111 |
| whir | 517,690,415 | 544,866,161 | 52.178 | 53.062 |
| merkle | 182,254,618 | 194,297,906 | 16.573 | 17.215 |

GKR uses 19.8% fewer instructions on both fixtures. Diagnostic loads were `[4.419921875, 5.8466796875, 6.9453125]` before SET and `[4.38623046875, 5.81591796875, 6.92919921875]` after Fibonacci; peak RSS was 77,344 / 84,788 KiB. Raw evidence is retained under `complementary_tensor`. The approximately 5× target remains unmet.

## Shared decoded bytecode entries

`WordOuter.codeColumns` materializes each instruction entry once for the eleven public-column loops. `Pcs.sumFin` streams their word sums and omits zero summands; `sumFin_eq` and `codeColumns_get` certify the exact result.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,871,112,809 | 146,983,050 | 12.73× | 197.531 | 12.407 |
| SET / bad Merkle sibling | 1,812,989,259 | 124,644,840 | 14.55× | 215.507 | 9.745 |
| SET / bad GKR root | 399,258,613 | 2,662,887 | 149.93× | 50.572 | 0.438 |
| Fibonacci / honest | 2,348,314,398 | 153,471,590 | 15.30× | 240.696 | 12.958 |
| Fibonacci / bad Merkle sibling | 2,288,501,046 | 130,989,920 | 17.47× | 251.774 | 10.288 |
| Fibonacci / bad GKR root | 542,526,981 | 2,729,137 | 198.79× | 59.176 | 0.445 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,244,672 | 191,993,056 | 16.666 | 20.378 |
| replay | 142,309,484 | 199,876,052 | 20.067 | 21.425 |
| grinding | 110,167,045 | 154,936,275 | 15.324 | 15.410 |
| opened-path | 204,490,350 | 232,030,227 | 21.536 | 21.676 |
| outer | 313,905,900 | 604,959,546 | 32.487 | 63.243 |
| gkr | 396,911,850 | 397,897,535 | 47.884 | 43.643 |
| claim-ring-weight | 13,551,710 | 14,496,530 | 2.888 | 2.231 |
| claim-ring-target | 26,326,423 | 26,310,747 | 2.643 | 2.390 |
| claim-physical | 11,439,789 | 11,925,587 | 2.345 | 1.464 |
| claim-word | 237,160 | 301,650 | 0.292 | 0.130 |
| whir | 517,690,446 | 544,865,077 | 65.512 | 60.620 |
| merkle | 182,254,450 | 194,297,866 | 19.687 | 18.608 |

Fibonacci's outer phase uses 3.7% fewer instructions than the complementary-tensor reference. Diagnostic loads were `[7.03466796875, 6.6201171875, 6.7265625]` before SET and `[7.03173828125, 6.62646484375, 6.728515625]` after Fibonacci; peak RSS was 76,432 / 80,640 KiB. Raw evidence is retained under `bytecode_entries`. The approximately 5× target remains unmet.

## Word threshold evaluation for padding selectors

The threshold evaluator splits the numeric cube at its highest bit and follows only the branch containing the cutoff. `threshold_eq` proves the exact equality-weight sum for every cutoff and commutative ring. `threshold_map` transfers the recurrence through ring maps; `paddingMassWord_eq` and `paddingCorrection_word` certify its word-carrier implementation and compiler replacement.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,871,116,092 | 146,983,036 | 12.73× | 184.722 | 12.039 |
| SET / bad Merkle sibling | 1,812,988,943 | 124,644,851 | 14.55× | 191.919 | 9.887 |
| SET / bad GKR root | 399,258,482 | 2,662,898 | 149.93× | 45.056 | 0.463 |
| Fibonacci / honest | 2,210,872,644 | 153,471,618 | 14.41× | 229.972 | 12.941 |
| Fibonacci / bad Merkle sibling | 2,151,132,464 | 130,989,931 | 16.42× | 229.321 | 10.293 |
| Fibonacci / bad GKR root | 542,546,118 | 2,729,148 | 198.80× | 62.389 | 0.408 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,244,819 | 191,993,084 | 15.866 | 21.629 |
| replay | 142,309,494 | 199,876,064 | 15.271 | 22.011 |
| grinding | 110,167,043 | 154,936,274 | 11.340 | 15.519 |
| opened-path | 204,490,208 | 232,030,230 | 19.458 | 24.021 |
| outer | 313,909,270 | 467,524,465 | 31.164 | 51.472 |
| gkr | 396,911,903 | 397,645,745 | 55.658 | 36.591 |
| claim-ring-weight | 13,551,709 | 14,488,946 | 2.011 | 2.180 |
| claim-ring-target | 26,326,422 | 26,309,446 | 2.524 | 2.485 |
| claim-physical | 11,439,789 | 11,912,664 | 1.446 | 1.696 |
| claim-word | 237,159 | 301,306 | 0.099 | 0.131 |
| whir | 517,690,432 | 544,939,427 | 55.345 | 58.857 |
| merkle | 182,254,472 | 194,288,903 | 18.272 | 18.891 |

Fibonacci's outer phase uses 22.7% fewer instructions than the shared-bytecode-entry reference. SET changes by less than 1%. Diagnostic loads were `[4.21240234375, 5.64306640625, 6.36083984375]` before SET and `[4.259765625, 5.60546875, 6.3408203125]` after Fibonacci; peak RSS was 72,748 / 81,280 KiB. Raw evidence is retained under `threshold`. The approximately 5× target remains unmet.

## Array-backed codec trial

The array-backed fixed-vector codec has the same complete codec as `Wire.vector`, including arbitrary malformed inputs, but its measured end-to-end effect is less than 0.1% on both fixtures. It adds materialized arrays without a useful reduction and is not retained.

| Diagnostic phase | SET instructions | Fibonacci instructions |
| --- | ---: | ---: |
| outer | 313,364,916 | 467,023,239 |
| GKR | 396,915,649 | 397,638,182 |
| WHIR | 518,872,833 | 545,341,827 |

The raw profile, load averages, RSS and three alternating Lean/Rust comparison runs are retained under `array_codec_trial`; its `retained` field is false.

## Word arithmetic for grand-product cofactor rounds

Cofactor messages prepare one word coefficient vector, reconstruct the constant coefficient in words, and use Horner evaluation. `evaluateWord_eq` certifies the polynomial result, `roundsWord_eq` retains every endpoint and abort branch, and `result_word` transfers the complete product-tree parser. The running claim remains in the word carrier between cofactor rounds.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,858,281,651 | 146,983,051 | 12.64× | 177.399 | 12.048 |
| SET / bad Merkle sibling | 1,800,202,017 | 124,644,851 | 14.44× | 173.442 | 9.233 |
| SET / bad GKR root | 399,255,489 | 2,662,898 | 149.93× | 39.939 | 0.278 |
| Fibonacci / honest | 2,197,745,933 | 153,471,606 | 14.32× | 207.025 | 12.342 |
| Fibonacci / bad Merkle sibling | 2,138,033,820 | 130,989,914 | 16.32× | 205.048 | 9.854 |
| Fibonacci / bad GKR root | 542,605,200 | 2,729,136 | 198.82× | 53.842 | 0.298 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,244,671 | 191,993,068 | 15.411 | 20.249 |
| replay | 142,309,478 | 199,876,057 | 14.561 | 20.202 |
| grinding | 110,167,039 | 154,936,274 | 10.965 | 14.787 |
| opened-path | 204,490,208 | 232,030,226 | 18.606 | 20.925 |
| outer | 300,860,703 | 454,591,308 | 29.392 | 45.315 |
| gkr | 396,911,586 | 397,645,847 | 33.508 | 33.235 |
| claim-ring-weight | 13,551,758 | 14,489,209 | 1.571 | 1.905 |
| claim-ring-target | 26,324,044 | 26,309,555 | 2.390 | 2.358 |
| claim-physical | 11,438,250 | 11,911,679 | 1.257 | 1.327 |
| claim-word | 237,159 | 301,387 | 0.071 | 0.093 |
| whir | 517,479,873 | 544,944,956 | 52.563 | 56.507 |
| merkle | 182,224,316 | 194,286,791 | 17.180 | 17.570 |

The outer phase uses 4.2% fewer instructions on SET and 2.8% fewer on Fibonacci than the threshold reference. Diagnostic loads were `[5.89599609375, 6.07861328125, 6.2216796875]` before SET and `[5.98486328125, 6.09423828125, 6.22607421875]` after Fibonacci; peak RSS was 77,588 / 80,508 KiB. Raw evidence is retained under `word-grand`. The approximately 5× target remains unmet.

## Shared expanded Merkle batches

Each Merkle tree has one memoized expansion shared by leaf reconstruction and root authentication. The kernel proofs `preparePath_opened`, `preparePath_count` and `preparePath_authenticated` establish the exact typed path, commitment count and authentication decision used by `openingCheckFast_eq`. Expansion and authentication stay lazy, preserving rejection before Merkle work. Diagnostic profiling prepares one path, charges its authentication before algebra, and shares that path with WHIR; the WHIR decrease therefore includes removal of duplicate path reconstruction.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,702,225,737 | 146,983,035 | 11.58× | 182.842 | 12.171 |
| SET / bad Merkle sibling | 1,696,468,590 | 124,644,884 | 13.61× | 180.255 | 9.862 |
| SET / bad GKR root | 399,284,606 | 2,662,898 | 149.94× | 41.707 | 0.330 |
| Fibonacci / honest | 2,016,868,671 | 153,471,605 | 13.14× | 211.729 | 12.947 |
| Fibonacci / bad Merkle sibling | 2,009,244,295 | 130,989,917 | 15.34× | 202.168 | 10.048 |
| Fibonacci / bad GKR root | 542,603,627 | 2,729,136 | 198.82× | 57.147 | 0.372 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,246,147 | 191,992,727 | 23.109 | 32.566 |
| replay | 142,309,479 | 199,876,178 | 15.537 | 32.692 |
| grinding | 110,167,041 | 154,936,669 | 11.210 | 23.683 |
| opened-path | 7,798,594 | 12,868,477 | 0.940 | 2.657 |
| merkle | 175,166,960 | 180,886,198 | 16.149 | 24.853 |
| outer | 301,012,868 | 456,399,680 | 34.696 | 73.554 |
| gkr | 397,530,200 | 398,280,924 | 41.251 | 59.448 |
| claim-ring-weight | 13,561,061 | 14,484,112 | 1.927 | 2.712 |
| claim-ring-target | 26,315,546 | 26,271,188 | 2.778 | 3.406 |
| claim-physical | 11,454,578 | 11,898,088 | 1.567 | 2.345 |
| claim-word | 236,230 | 302,014 | 0.091 | 0.137 |
| whir | 316,973,879 | 319,803,664 | 43.270 | 55.852 |

Honest instructions fall by 8.4% for SET and 8.2% for Fibonacci. Both fixture byte-identity and malformed-proof regressions, the complete test suite, axiom audit and ratcheted instruction gate pass. Diagnostic loads were `[10.169921875, 7.609375, 6.6787109375]` before SET and `[10.23046875, 7.70556640625, 6.72021484375]` after Fibonacci; peak RSS was 75,104 / 80,136 KiB. Raw evidence is retained under `prepared-path`. The approximately 5× target remains unmet.

## Factored GKR slice and lane weights

The GKR position tensor separates six slice coordinates from five lane coordinates. `positionWeights` prepares 64 slice weights and 25 beta-batched lane weights, then materializes their 1,600 products once before the sparse transpose. The kernel theorem `positionWeights_get` proves equality to all three shifted 11-coordinate weights over every commutative ring; `nextClaim_shared` preserves the complete claim. The materialized vector keeps tensor preparation outside the native coordinate callback.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,623,997,324 | 146,983,028 | 11.05× | 159.424 | 11.907 |
| SET / bad Merkle sibling | 1,618,361,149 | 124,644,847 | 12.98× | 163.763 | 9.417 |
| SET / bad GKR root | 399,284,994 | 2,662,886 | 149.94× | 40.747 | 0.289 |
| Fibonacci / honest | 1,939,005,789 | 153,471,586 | 12.63× | 190.535 | 13.100 |
| Fibonacci / bad Merkle sibling | 1,931,414,744 | 130,989,937 | 14.74× | 204.531 | 9.995 |
| Fibonacci / bad GKR root | 542,600,500 | 2,729,148 | 198.82× | 59.288 | 0.320 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,244,672 | 191,993,056 | 16.558 | 19.854 |
| replay | 142,309,479 | 199,876,052 | 15.370 | 19.756 |
| grinding | 110,167,040 | 154,936,273 | 11.372 | 14.962 |
| opened-path | 7,798,594 | 12,868,097 | 1.129 | 1.453 |
| merkle | 175,129,274 | 180,886,235 | 16.707 | 15.947 |
| outer | 301,011,144 | 456,323,747 | 30.850 | 45.288 |
| gkr | 319,345,127 | 320,076,921 | 31.088 | 27.635 |
| claim-ring-weight | 13,562,091 | 14,485,423 | 1.831 | 1.627 |
| claim-ring-target | 26,315,777 | 26,270,082 | 2.478 | 2.393 |
| claim-physical | 11,451,988 | 11,896,500 | 1.369 | 1.269 |
| claim-word | 236,231 | 302,015 | 0.112 | 0.085 |
| whir | 316,967,775 | 319,797,796 | 38.875 | 35.103 |

GKR instructions fall by 19.7% for SET and 19.6% for Fibonacci. Honest whole-verifier instructions fall by 4.6% and 3.9%. Both fixture byte-identity and malformed-proof regressions, the complete test suite, axiom audit and ratcheted instruction gate pass. Diagnostic loads were `[8.47021484375, 7.734375, 7.08251953125]` before SET and `[8.27197265625, 7.70556640625, 7.07666015625]` after Fibonacci; peak RSS was 77,344 / 85,040 KiB. Raw evidence is retained under `factored-gkr`. The approximately 5× target remains unmet.

## Shared public Keccak padding state

The public padding row reads a fixed 25-lane permutation image prepared by one CompStark scalar Keccak invocation. `paddingState_get` proves every lane equals the VM specification output, and `paddingRow_prepared` proves equality of every padding-row coordinate. `paddingCorrectionWord` imports this replacement before compilation. The outer diagnostics separate bus rounds, materialized public debts, table algebra and GKR transcript decoding.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,579,128,769 | 146,983,030 | 10.74× | 172.284 | 12.354 |
| SET / bad Merkle sibling | 1,573,169,235 | 124,644,876 | 12.62× | 167.058 | 9.873 |
| SET / bad GKR root | 399,279,983 | 2,662,886 | 149.94× | 43.561 | 0.378 |
| Fibonacci / honest | 1,894,229,298 | 153,471,586 | 12.34× | 207.152 | 13.081 |
| Fibonacci / bad Merkle sibling | 1,886,766,026 | 130,989,914 | 14.40× | 214.322 | 10.510 |
| Fibonacci / bad GKR root | 542,552,437 | 2,729,137 | 198.80× | 59.649 | 0.477 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,244,670 | 191,993,057 | 16.126 | 22.827 |
| replay | 142,309,475 | 199,876,051 | 15.090 | 21.233 |
| grinding | 110,167,040 | 154,936,275 | 11.427 | 16.436 |
| opened-path | 7,798,593 | 12,868,098 | 0.914 | 1.791 |
| merkle | 175,129,312 | 180,886,081 | 15.578 | 17.651 |
| outer | 256,197,544 | 410,202,239 | 26.649 | 43.473 |
| gkr | 319,417,911 | 320,137,730 | 30.266 | 29.090 |
| claim-ring-weight | 13,561,990 | 14,484,869 | 1.633 | 1.900 |
| claim-ring-target | 26,317,166 | 26,273,955 | 2.357 | 2.405 |
| claim-physical | 11,452,382 | 11,893,896 | 1.201 | 1.384 |
| claim-word | 236,069 | 302,351 | 0.084 | 0.092 |
| whir | 316,994,652 | 319,837,458 | 42.570 | 36.346 |

Honest instructions fall by 2.8% for SET and 2.3% for Fibonacci. The outer phase saves about 45 million instructions in each fixture. Both byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. Diagnostic loads were `[5.779296875, 6.5625, 6.77880859375]` before SET and `[5.716796875, 6.5361328125, 6.76904296875]` after Fibonacci; peak RSS was 77,720 / 80,516 KiB. Raw evidence is retained under `padding-state`. The approximately 5× target remains unmet.

The outer diagnostics materialize each bus remainder once before the table phase, charging public interpolation to `bus-public`. They do not change the verifier gate workload. User-space counters before and after preparing the padding state are:

| Outer subphase | SET before | SET after | Fibonacci before | Fibonacci after |
| --- | ---: | ---: | ---: | ---: |
| bus-rounds | 5,504,037 | 5,504,038 | 6,523,981 | 6,523,980 |
| bus-public | 188,477,501 | 143,674,921 | 276,322,409 | 231,507,754 |
| table | 95,861,684 | 95,857,396 | 157,818,635 | 157,818,097 |
| gkr-transcript | 1,090,950 | 1,090,966 | 1,093,602 | 1,093,765 |

## Combined transcript replay and grinding

The kernel-certified `replayChecked` reconstructs verifier challenges and validates every announcement and tagged nonce in one duplex traversal. `replayChecked_path` proves exact observer-path equality; `replayChecked_valid` proves the exact grinding decision on that path. `compiledChecked_proof` and `compiledChecked_valid` transfer both facts to the compiled proof and sampled WHIR queries. `checkFast_eq` preserves every original byte-verifier decision. The diagnostic `replay-and-grinding` phase measures the shared traversal once.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,473,101,785 | 146,983,066 | 10.02× | 151.438 | 14.399 |
| SET / bad Merkle sibling | 1,467,200,239 | 124,644,860 | 11.77× | 150.084 | 10.046 |
| SET / bad GKR root | 299,737,843 | 2,662,898 | 112.56× | 33.447 | 0.323 |
| Fibonacci / honest | 1,752,007,083 | 153,471,588 | 11.42× | 179.313 | 13.066 |
| Fibonacci / bad Merkle sibling | 1,744,357,465 | 130,989,937 | 13.32× | 172.685 | 10.179 |
| Fibonacci / bad GKR root | 406,418,472 | 2,729,136 | 148.92× | 41.354 | 0.319 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 151,244,670 | 191,993,068 | 15.020 | 18.937 |
| replay-and-grinding | 146,441,233 | 212,510,657 | 14.807 | 20.929 |
| opened-path | 7,797,705 | 12,869,934 | 0.852 | 1.429 |
| merkle | 175,626,389 | 180,812,072 | 15.561 | 15.559 |
| outer | 256,193,019 | 410,153,912 | 29.011 | 40.897 |
| gkr | 319,233,774 | 320,100,895 | 26.818 | 26.986 |
| claim-ring-weight | 13,561,690 | 14,486,446 | 1.479 | 1.585 |
| claim-ring-target | 26,317,495 | 26,273,960 | 2.338 | 2.289 |
| claim-physical | 11,456,749 | 11,893,878 | 1.153 | 1.257 |
| claim-word | 236,069 | 302,096 | 0.057 | 0.077 |
| whir | 316,982,845 | 319,832,422 | 33.937 | 34.329 |

Honest instructions fall by 6.7% for SET and 7.5% for Fibonacci. Corrupted-root rejection also benefits from the shared traversal. Both byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. Diagnostic loads were `[7.8583984375, 7.87451171875, 7.302734375]` before SET and `[7.70947265625, 7.84326171875, 7.29541015625]` after Fibonacci; peak RSS was 77,092 / 85,040 KiB. Raw evidence is retained under `checked-replay`. The approximately 5× target remains unmet.

## Direct little-endian word decoding

`readWordDirect_eq` proves exact equality to the specification reader on arbitrary byte lists, including all short-input failures and the unread suffix. The compiled codec reads eight list cells without allocating a temporary byte vector. Canonical serialization is unchanged.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,413,552,238 | 146,983,040 | 9.62× | 136.195 | 11.856 |
| SET / bad Merkle sibling | 1,408,042,898 | 124,644,875 | 11.30× | 134.847 | 9.416 |
| SET / bad GKR root | 240,920,709 | 2,662,886 | 90.47× | 24.187 | 0.304 |
| Fibonacci / honest | 1,690,898,800 | 153,471,589 | 11.02× | 164.189 | 12.430 |
| Fibonacci / bad Merkle sibling | 1,683,754,934 | 130,989,930 | 12.85× | 163.563 | 9.801 |
| Fibonacci / bad GKR root | 346,283,552 | 2,729,147 | 126.88× | 34.967 | 0.286 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,144,113 | 131,385,654 | 9.370 | 14.477 |
| replay-and-grinding | 146,363,026 | 212,457,258 | 16.573 | 21.985 |
| opened-path | 7,797,624 | 12,868,177 | 1.403 | 2.242 |
| merkle | 174,218,297 | 180,621,561 | 23.235 | 24.100 |
| outer | 256,097,491 | 409,808,778 | 26.159 | 42.966 |
| gkr | 318,843,060 | 319,578,692 | 27.044 | 27.642 |
| claim-ring-weight | 13,536,377 | 14,463,605 | 1.524 | 1.874 |
| claim-ring-target | 26,303,756 | 26,248,931 | 2.418 | 2.441 |
| claim-physical | 11,428,152 | 11,866,981 | 1.174 | 1.297 |
| claim-word | 236,069 | 300,909 | 0.102 | 0.115 |
| whir | 317,024,489 | 319,743,789 | 34.247 | 36.871 |

Parsing uses 39.1% fewer instructions for SET and 31.6% fewer for Fibonacci. Honest whole-verifier instructions fall by 4.0% and 3.5%. Diagnostic loads were `[5.01513671875, 5.9970703125, 6.63232421875]` before SET and `[5.013671875, 5.98046875, 6.62353515625]` after Fibonacci; peak RSS was 76,960 / 81,544 KiB. Raw evidence is retained under `direct-word-codec`. Both byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Word-carrier bus fingerprints

`fingerprintWord_eq` proves equality for every challenge and tuple. The implementation materializes four word coordinates once and retains the equality tensor, products and sum in the word extension. `fingerprint_word` certifies the complete compiler replacement.

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,377,817,670 | 146,983,030 | 9.37× | 135.969 | 11.894 |
| SET / bad Merkle sibling | 1,372,878,844 | 124,644,871 | 11.01× | 141.643 | 9.711 |
| SET / bad GKR root | 240,920,637 | 2,662,886 | 90.47× | 25.287 | 0.440 |
| Fibonacci / honest | 1,653,210,274 | 153,471,620 | 10.77× | 163.739 | 14.714 |
| Fibonacci / bad Merkle sibling | 1,646,051,565 | 130,989,938 | 12.57× | 168.417 | 10.028 |
| Fibonacci / bad GKR root | 346,283,576 | 2,729,149 | 126.88× | 37.285 | 0.384 |

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,144,114 | 131,385,444 | 9.408 | 13.456 |
| replay-and-grinding | 146,363,024 | 212,457,261 | 14.400 | 23.732 |
| opened-path | 7,797,624 | 12,868,176 | 0.869 | 1.422 |
| merkle | 174,218,280 | 180,621,554 | 14.660 | 16.933 |
| outer | 220,928,191 | 372,100,004 | 21.287 | 37.845 |
| gkr | 318,843,270 | 319,578,730 | 26.713 | 28.944 |
| claim-ring-weight | 13,537,042 | 14,463,602 | 1.515 | 1.577 |
| claim-ring-target | 26,303,756 | 26,248,927 | 2.340 | 2.537 |
| claim-physical | 11,428,071 | 11,866,978 | 1.172 | 1.225 |
| claim-word | 236,069 | 300,909 | 0.078 | 0.088 |
| whir | 317,024,870 | 319,744,001 | 33.365 | 38.802 |

| Outer subphase | SET instructions | Fibonacci instructions |
| --- | ---: | ---: |
| bus-rounds | 5,503,892 | 6,523,836 |
| bus-public | 125,575,815 | 212,560,771 |
| table | 78,795,079 | 139,058,406 |
| gkr-transcript | 1,099,156 | 1,100,869 |

The outer phase uses 13.7% fewer instructions for SET and 9.2% fewer for Fibonacci. Honest whole-verifier instructions fall by 2.5% and 2.2%. Diagnostic loads were `[2.28125, 3.2392578125, 4.44921875]` before SET and `[2.37255859375, 3.21044921875, 4.42041015625]` after the outer subprofiles; peak full-profile RSS was 76,768 / 85,036 KiB. Raw evidence is retained under `word-fingerprint`. Both byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Prepared initial GKR tensors

`firstPrepared_eq` proves exact equality of every initial claim coordinate. Lane and low-instance equality weights and the 64 slice powers are materialized once and reused by all 1,600 position weights. The twelve-layer verifier retains its shared interpolation buffer and in-place folds.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,145,816 | 131,385,476 | 15.257 | 16.001 |
| replay-and-grinding | 146,363,035 | 212,457,263 | 24.920 | 25.174 |
| opened-path | 7,797,625 | 12,868,178 | 1.684 | 2.476 |
| merkle | 174,218,292 | 180,621,561 | 24.874 | 23.625 |
| outer | 220,928,219 | 372,100,024 | 33.664 | 41.678 |
| gkr | 264,863,246 | 265,611,114 | 34.325 | 47.001 |
| claim-ring-weight | 13,538,215 | 14,459,942 | 1.705 | 2.921 |
| claim-ring-target | 26,303,670 | 26,248,928 | 2.494 | 3.980 |
| claim-physical | 11,427,236 | 11,868,629 | 1.232 | 2.362 |
| claim-word | 236,069 | 300,909 | 0.107 | 0.192 |
| whir | 317,020,213 | 319,743,391 | 37.919 | 58.680 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,324,004,605 | 146,983,030 | 9.01× | 147.668 | 12.512 |
| SET / bad Merkle sibling | 1,319,144,352 | 124,644,848 | 10.58× | 137.776 | 10.070 |
| SET / bad GKR root | 240,925,407 | 2,662,887 | 90.48× | 82.766 | 0.493 |
| Fibonacci / honest | 1,599,072,129 | 153,471,619 | 10.42× | 165.185 | 12.865 |
| Fibonacci / bad Merkle sibling | 1,591,853,079 | 130,989,938 | 12.15× | 167.114 | 10.125 |
| Fibonacci / bad GKR root | 346,284,491 | 2,729,149 | 126.88× | 38.355 | 0.386 |

GKR instructions fall by 16.9% on both fixtures; honest whole-verifier instructions fall by 3.9% for SET and 3.3% for Fibonacci. Diagnostic load was `[7.54833984375, 5.8359375, 5.04833984375]` before SET and `[7.48876953125, 5.90966796875, 5.0859375]` after the outer subprofiles; full-profile peak RSS was 70,016 / 80,652 KiB. Raw evidence is retained under `prepared-initial-gkr`. Both byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Indexed opened leaves

`openedLeafIndex_get` proves that an ordered index returns the specification's first matching path, including arbitrary duplicate indices. `prepareTreeIndexed_eq` proves equality of the complete prepared tree. The compiled verifier shares one lazy row index per tree, retaining its shared expansion and authenticated-root check. `sample-outer` repeats endpoint construction for allocation sampling.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,145,733 | 131,385,477 | 18.087 | 16.569 |
| replay-and-grinding | 146,363,025 | 212,457,262 | 15.273 | 25.565 |
| opened-path | 7,797,798 | 12,868,350 | 0.965 | 1.522 |
| merkle | 174,218,303 | 180,621,656 | 15.416 | 17.447 |
| outer | 220,928,344 | 372,102,004 | 21.924 | 44.282 |
| gkr | 264,874,610 | 265,612,669 | 24.327 | 26.393 |
| claim-ring-weight | 13,536,961 | 14,459,982 | 1.583 | 1.891 |
| claim-ring-target | 26,303,740 | 26,248,921 | 2.404 | 2.580 |
| claim-physical | 11,427,989 | 11,868,657 | 1.181 | 1.455 |
| claim-word | 236,069 | 300,909 | 0.110 | 0.117 |
| whir | 298,201,000 | 301,056,127 | 31.997 | 44.973 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,306,204,919 | 146,983,049 | 8.89× | 126.848 | 11.697 |
| SET / bad Merkle sibling | 1,299,917,927 | 124,644,865 | 10.43× | 125.168 | 9.253 |
| SET / bad GKR root | 240,920,125 | 2,662,898 | 90.47× | 25.298 | 0.342 |
| Fibonacci / honest | 1,580,789,104 | 153,471,598 | 10.30× | 153.067 | 12.346 |
| Fibonacci / bad Merkle sibling | 1,574,052,227 | 130,989,906 | 12.02× | 152.751 | 9.834 |
| Fibonacci / bad GKR root | 346,324,582 | 2,729,136 | 126.90× | 35.044 | 0.328 |

WHIR instructions fall by 5.9% for SET and 5.8% for Fibonacci; honest whole-verifier instructions fall by 1.3% and 1.1%. Diagnostic load was `[4.3291015625, 5.705078125, 5.251953125]` before SET and `[5.29443359375, 5.8642578125, 5.30908203125]` after the WHIR subprofile; full-profile peak RSS was 70,400 / 75,648 KiB. Raw evidence is retained under `indexed-opened-leaves`. Both byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Word block selectors and source sums

`selectorWeightWord_eq` proves that one Boolean-selected word factor per coordinate equals the specification's equality factor. `sumBlocksWord_eq` proves exact equality of every aligned source sum, preserving the zero-term branch. Products and the running sum retain the word extension until the public result. The standalone WHIR and sampling workloads construct the same prepared path as the native verifier and authenticate it before measuring arithmetic.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,145,717 | 131,385,474 | 12.766 | 14.586 |
| replay-and-grinding | 146,363,026 | 212,457,269 | 15.613 | 31.965 |
| opened-path | 7,797,797 | 12,868,350 | 0.962 | 1.632 |
| merkle | 174,218,280 | 180,621,654 | 15.589 | 16.986 |
| outer | 126,805,813 | 290,056,553 | 12.858 | 29.865 |
| gkr | 264,874,939 | 265,612,842 | 28.304 | 23.558 |
| claim-ring-weight | 13,543,355 | 14,466,049 | 1.873 | 2.035 |
| claim-ring-target | 26,303,994 | 26,248,920 | 2.464 | 2.373 |
| claim-physical | 11,426,728 | 11,868,657 | 1.335 | 1.310 |
| claim-word | 235,814 | 300,909 | 0.104 | 0.103 |
| whir | 298,199,089 | 301,056,275 | 33.889 | 35.000 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,212,006,203 | 146,983,030 | 8.25× | 138.353 | 12.216 |
| SET / bad Merkle sibling | 1,205,822,148 | 124,644,855 | 9.67× | 125.569 | 9.684 |
| SET / bad GKR root | 240,918,475 | 2,662,898 | 90.47× | 59.518 | 0.390 |
| Fibonacci / honest | 1,498,727,930 | 153,471,616 | 9.77× | 151.265 | 12.889 |
| Fibonacci / bad Merkle sibling | 1,492,007,329 | 130,989,926 | 11.39× | 153.221 | 10.467 |
| Fibonacci / bad GKR root | 346,303,529 | 2,729,148 | 126.89× | 37.895 | 0.479 |

| Outer subphase | SET instructions | Fibonacci instructions |
| --- | ---: | ---: |
| bus-rounds | 5,503,886 | 6,523,917 |
| bus-public | 57,169,990 | 158,881,947 |
| table | 53,097,260 | 110,709,600 |
| gkr-transcript | 1,099,000 | 1,100,714 |

Outer instructions fall by 42.6% for SET and 22.0% for Fibonacci; honest whole-verifier instructions fall by 7.2% and 5.2%. Diagnostic load was `[7.57177734375, 7.55712890625, 6.697265625]` before SET and `[7.3642578125, 7.5126953125, 6.697265625]` after the WHIR subprofile; full-profile peak RSS was 70,016 / 77,184 KiB. Raw evidence is retained under `word-block-sums`. Both byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Scalar Merkle sponge

`Commit.Scalar.hashBytes_eq` proves exact digest-byte equality with the total reference hash. Addressable byte arrays retain all 25 scalar lanes across absorption blocks; the mathematical oversized-array branch retains total reference absorption. `hash_eq`, `expandLevelScalar_eq` and `expandLevelsScalar_eq` retain every digest, parent, sibling, path, unused hint and failure branch. The compiled prepared path uses this equal batch expansion.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,145,609 | 131,385,475 | 13.325 | 14.158 |
| replay-and-grinding | 146,363,025 | 212,457,258 | 16.191 | 21.535 |
| opened-path | 7,797,798 | 12,868,351 | 0.899 | 1.502 |
| merkle | 104,493,772 | 108,924,278 | 9.547 | 10.297 |
| outer | 126,798,333 | 290,051,754 | 13.176 | 30.802 |
| gkr | 264,878,295 | 265,616,340 | 25.125 | 41.074 |
| claim-ring-weight | 13,541,708 | 14,469,599 | 1.846 | 2.525 |
| claim-ring-target | 26,309,711 | 26,248,922 | 2.463 | 3.419 |
| claim-physical | 11,426,956 | 11,866,905 | 1.292 | 1.924 |
| claim-word | 235,814 | 300,909 | 0.081 | 0.146 |
| whir | 298,160,641 | 301,047,032 | 32.611 | 40.328 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,143,012,030 | 146,983,054 | 7.78× | 126.980 | 12.424 |
| SET / bad Merkle sibling | 1,136,050,124 | 124,644,847 | 9.11× | 121.079 | 9.669 |
| SET / bad GKR root | 240,914,169 | 2,662,886 | 90.47× | 47.038 | 0.382 |
| Fibonacci / honest | 1,426,977,923 | 153,471,594 | 9.30× | 153.362 | 13.157 |
| Fibonacci / bad Merkle sibling | 1,420,291,946 | 130,989,924 | 10.84× | 151.092 | 10.437 |
| Fibonacci / bad GKR root | 346,288,013 | 2,729,149 | 126.88× | 45.685 | 0.418 |

Merkle instructions fall by 40.0% for SET and 39.7% for Fibonacci; honest whole-verifier instructions fall by 5.7% and 4.8%. Diagnostic load was `[8.1142578125, 7.7958984375, 7.126953125]` before SET and `[8.185546875, 7.81591796875, 7.13720703125]` after Fibonacci; full-profile peak RSS was 74,212 / 80,976 KiB. Raw evidence is retained under `scalar-merkle-sponge`. Both byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Word address columns

`WordOuter.indexColumnWord_eq` proves the public address-column product equals `Bus.indexColumn` at every height and point. Bytecode and memory boundaries retain powers, factors and the accumulator in the word carrier, converting only the resulting column value.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,145,348 | 131,385,518 | 19.647 | 24.363 |
| replay-and-grinding | 146,362,857 | 212,498,149 | 24.948 | 50.826 |
| opened-path | 7,797,823 | 12,868,353 | 1.980 | 3.659 |
| merkle | 104,493,987 | 108,924,763 | 17.392 | 18.337 |
| outer | 119,051,563 | 278,684,800 | 19.618 | 37.659 |
| gkr | 264,878,420 | 265,618,037 | 43.849 | 25.191 |
| claim-ring-weight | 13,542,686 | 14,470,694 | 2.496 | 2.269 |
| claim-ring-target | 26,310,884 | 26,248,545 | 2.822 | 2.576 |
| claim-physical | 11,427,324 | 11,867,698 | 1.594 | 2.052 |
| claim-word | 235,814 | 300,909 | 0.210 | 0.108 |
| whir | 298,186,981 | 301,051,988 | 48.082 | 67.585 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,135,315,228 | 146,983,030 | 7.72× | 193.355 | 18.897 |
| SET / bad Merkle sibling | 1,128,303,976 | 124,644,879 | 9.05× | 156.755 | 15.239 |
| SET / bad GKR root | 240,914,091 | 2,662,887 | 90.47× | 51.742 | 0.514 |
| Fibonacci / honest | 1,415,598,338 | 153,471,590 | 9.22× | 191.741 | 14.943 |
| Fibonacci / bad Merkle sibling | 1,408,965,009 | 130,989,938 | 10.76× | 196.067 | 13.888 |
| Fibonacci / bad GKR root | 346,288,613 | 2,729,148 | 126.89× | 52.243 | 0.447 |

Outer instructions fall by 6.1% for SET and 3.9% for Fibonacci. Diagnostic load was `[13.966796875, 10.43505859375, 8.36474609375]` before SET and `[14.1669921875, 10.71484375, 8.50146484375]` after the outer subprofiles; full-profile peak RSS was 70,016 / 75,520 KiB. Raw evidence is retained under `word-address-column`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Structural Boolean row decoding

Compiled.cubeIndexHorner_eq proves that structural low-first Boolean decoding equals the power-weighted coordinate sum for every dimension and row. Compiled leaf decoding uses this exact replacement, retaining the canonical initial row reversal and extension-limb order.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,144,235 | 131,385,443 | 10.605 | 14.422 |
| replay-and-grinding | 146,363,026 | 212,457,262 | 15.373 | 21.851 |
| opened-path | 7,797,798 | 12,868,351 | 0.991 | 1.530 |
| merkle | 104,493,772 | 108,924,249 | 10.062 | 10.327 |
| outer | 119,051,548 | 278,684,014 | 12.606 | 29.170 |
| gkr | 264,878,366 | 265,616,411 | 23.044 | 26.786 |
| claim-ring-weight | 13,542,684 | 14,470,399 | 1.581 | 1.680 |
| claim-ring-target | 26,310,883 | 26,248,920 | 2.420 | 2.426 |
| claim-physical | 11,427,323 | 11,866,905 | 1.182 | 1.331 |
| claim-word | 235,814 | 300,909 | 0.080 | 0.085 |
| whir | 203,394,912 | 206,196,945 | 22.928 | 23.487 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,038,296,494 | 146,983,033 | 7.06× | 116.218 | 12.361 |
| SET / bad Merkle sibling | 1,033,588,907 | 124,644,887 | 8.29× | 109.106 | 9.694 |
| SET / bad GKR root | 240,916,418 | 2,662,898 | 90.47× | 29.837 | 0.430 |
| Fibonacci / honest | 1,318,186,885 | 153,471,603 | 8.59× | 144.285 | 13.301 |
| Fibonacci / bad Merkle sibling | 1,314,166,531 | 130,989,916 | 10.03× | 138.439 | 10.212 |
| Fibonacci / bad GKR root | 346,287,935 | 2,729,136 | 126.89× | 39.953 | 0.393 |

WHIR instructions fall by 31.8% for SET and 31.5% for Fibonacci. Diagnostic load was `[5.33251953125, 7.92724609375, 8.40966796875]` before SET and `[5.3056640625, 7.87841796875, 8.39111328125]` after Fibonacci; full-profile peak RSS was 73,196 / 85,284 KiB. Raw evidence is retained under `cube-index`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Materialized public row counts

FastSetup.cacheLayout_eq proves equality of the complete setup after materializing its six public row counts. verifyBytesFast_cached compiles the byte verifier with this setup before parsing and transcript replay; diagnostic and sampling paths use the same public count image. The honest end-to-end comparison includes construction of the image.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,271,285 | 95,266,388 | 16.896 | 18.416 |
| replay-and-grinding | 146,509,641 | 173,873,842 | 15.935 | 28.646 |
| opened-path | 7,816,130 | 7,967,206 | 0.926 | 1.549 |
| merkle | 104,493,808 | 108,928,989 | 10.314 | 16.534 |
| outer | 119,309,578 | 206,906,032 | 12.437 | 33.171 |
| gkr | 264,889,156 | 264,796,942 | 24.617 | 45.540 |
| claim-ring-weight | 13,542,684 | 14,466,773 | 1.794 | 2.782 |
| claim-ring-target | 26,310,880 | 26,248,921 | 2.445 | 3.824 |
| claim-physical | 11,427,423 | 11,868,436 | 1.241 | 2.141 |
| claim-word | 235,810 | 300,905 | 0.080 | 0.121 |
| whir | 203,395,645 | 206,201,092 | 22.633 | 32.854 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,038,029,003 | 146,983,061 | 7.06× | 121.509 | 12.793 |
| SET / bad Merkle sibling | 1,034,180,329 | 124,644,875 | 8.30× | 120.370 | 9.890 |
| SET / bad GKR root | 241,201,663 | 2,662,898 | 90.58× | 31.943 | 0.357 |
| Fibonacci / honest | 1,165,185,335 | 153,471,603 | 7.59× | 132.491 | 14.057 |
| Fibonacci / bad Merkle sibling | 1,161,396,987 | 130,989,920 | 8.87× | 147.779 | 11.721 |
| Fibonacci / bad GKR root | 271,884,406 | 2,729,136 | 99.62× | 33.585 | 0.437 |

Fibonacci instructions fall by 11.6% overall: parsing falls by 27.5%, replay by 18.2%, and outer algebra by 25.8%. SET whole-verifier instructions change by less than 0.1%. Diagnostic load was `[10.0859375, 9.634765625, 8.96337890625]` before SET and `[10.1591796875, 9.65771484375, 8.974609375]` after Fibonacci; full-profile peak RSS was 74,376 / 81,892 KiB. Raw evidence is retained under `cached-layout`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Unboxed sparse GKR row accumulators

WordGkr.rowWords_eq and layersWords_eq prove that the monomorphic transpose loop and layer driver equal the generic buffered verifier. Sparse rows carry three UInt64 accumulators, construct the extension value once, and retain the prepared position image without copying it; the interpolation buffer remains shared across all twelve layers.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,269,680 | 95,266,358 | 9.812 | 10.017 |
| replay-and-grinding | 146,509,640 | 173,873,830 | 14.983 | 17.383 |
| opened-path | 7,816,130 | 7,967,205 | 0.865 | 0.867 |
| merkle | 104,493,809 | 108,928,981 | 8.923 | 9.496 |
| outer | 119,309,577 | 206,906,000 | 11.566 | 19.430 |
| gkr | 235,048,345 | 234,980,376 | 19.968 | 20.004 |
| claim-ring-weight | 13,541,677 | 14,468,811 | 1.411 | 1.705 |
| claim-ring-target | 26,309,649 | 26,248,920 | 2.274 | 2.355 |
| claim-physical | 11,428,655 | 11,865,834 | 1.134 | 1.349 |
| claim-word | 235,810 | 300,905 | 0.057 | 0.097 |
| whir | 203,395,404 | 206,201,185 | 21.305 | 22.483 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,008,193,039 | 146,983,032 | 6.86× | 103.589 | 11.675 |
| SET / bad Merkle sibling | 1,004,342,795 | 124,644,874 | 8.06× | 98.540 | 9.273 |
| SET / bad GKR root | 241,201,295 | 2,662,898 | 90.58× | 50.000 | 0.292 |
| Fibonacci / honest | 1,135,336,680 | 153,471,598 | 7.40× | 108.133 | 12.409 |
| Fibonacci / bad Merkle sibling | 1,130,942,314 | 130,989,933 | 8.63× | 108.172 | 9.764 |
| Fibonacci / bad GKR root | 271,877,284 | 2,729,148 | 99.62× | 27.611 | 0.332 |

GKR instructions fall by 11.3% on both fixtures, saving about 29.8 million instructions per honest proof. Whole-verifier honest instruction ratios are 6.86× / 7.40× Rust. Diagnostic load was `[3.77197265625, 6.16162109375, 7.94921875]` before SET and `[3.7099609375, 6.10888671875, 7.92236328125]` after Fibonacci; full-profile peak RSS was 77,208 / 85,940 KiB. Raw evidence is retained under `word-rows`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Shared terminal table source metadata

WordOuter.tableFormulaSources_eq and tableRoundsSources_eq prove that preparing the three public source lists and bus depth once preserves every terminal table equation, round and abort branch. The native outer wrapper uses this certified endpoint.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,269,675 | 95,266,347 | 10.771 | 9.661 |
| replay-and-grinding | 146,509,641 | 173,873,829 | 15.359 | 17.461 |
| opened-path | 7,816,130 | 7,967,205 | 0.890 | 0.883 |
| merkle | 104,493,809 | 108,928,982 | 9.730 | 10.244 |
| outer | 112,407,155 | 198,802,130 | 11.649 | 20.009 |
| gkr | 235,048,335 | 234,980,199 | 22.066 | 21.060 |
| claim-ring-weight | 13,541,927 | 14,465,862 | 1.666 | 1.782 |
| claim-ring-target | 26,304,389 | 26,250,135 | 2.421 | 2.323 |
| claim-physical | 11,427,621 | 11,866,922 | 1.230 | 1.321 |
| claim-word | 235,810 | 300,905 | 0.092 | 0.101 |
| whir | 203,395,844 | 206,201,310 | 22.576 | 23.476 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 1,001,283,639 | 146,983,054 | 6.81× | 107.763 | 12.081 |
| SET / bad Merkle sibling | 997,421,382 | 124,644,859 | 8.00× | 101.910 | 9.557 |
| SET / bad GKR root | 241,201,474 | 2,662,887 | 90.58× | 30.215 | 0.365 |
| Fibonacci / honest | 1,127,157,403 | 153,471,618 | 7.34× | 117.552 | 13.179 |
| Fibonacci / bad Merkle sibling | 1,122,847,346 | 130,989,943 | 8.57× | 120.226 | 10.262 |
| Fibonacci / bad GKR root | 271,877,619 | 2,729,149 | 99.62× | 30.064 | 0.419 |

Outer verification saves 6.9 million SET instructions and 8.1 million Fibonacci instructions. Honest whole-verifier instruction ratios are 6.81× / 7.34× Rust. Diagnostic load was `[5.05712890625, 5.3720703125, 7.076171875]` before SET and `[5.05224609375, 5.36572265625, 7.06494140625]` after Fibonacci; full-profile peak RSS was 76,708 / 80,504 KiB. Raw evidence is retained under `table-sources`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Shared overwrite-duplex rate encoding

Transcript.squeezeExec encodes the pending rate once before reading its sixteen lanes. The squeeze_code refinement remains definitional equality, retaining every permutation input, challenge and capacity lane.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,271,204 | 95,266,378 | 15.610 | 12.119 |
| replay-and-grinding | 80,355,122 | 106,249,209 | 8.675 | 11.393 |
| opened-path | 7,816,043 | 7,967,436 | 0.853 | 0.912 |
| merkle | 104,493,908 | 108,928,709 | 9.772 | 10.506 |
| outer | 112,407,155 | 198,802,334 | 11.236 | 19.160 |
| gkr | 235,048,460 | 234,980,235 | 23.094 | 20.178 |
| claim-ring-weight | 13,541,842 | 14,464,791 | 1.530 | 1.718 |
| claim-ring-target | 26,304,389 | 26,250,135 | 2.289 | 2.282 |
| claim-physical | 11,427,392 | 11,868,026 | 1.140 | 1.214 |
| claim-word | 235,810 | 300,905 | 0.065 | 0.060 |
| whir | 203,395,921 | 206,201,431 | 21.268 | 23.061 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 935,123,352 | 146,983,054 | 6.36× | 98.836 | 11.989 |
| SET / bad Merkle sibling | 931,268,455 | 124,644,859 | 7.47× | 92.571 | 9.581 |
| SET / bad GKR root | 175,038,088 | 2,662,898 | 65.73× | 23.972 | 0.337 |
| Fibonacci / honest | 1,059,532,944 | 153,471,609 | 6.90× | 110.599 | 13.138 |
| Fibonacci / bad Merkle sibling | 1,055,231,531 | 130,989,916 | 8.06× | 106.944 | 10.384 |
| Fibonacci / bad GKR root | 204,257,571 | 2,729,136 | 74.84× | 22.378 | 0.348 |

Replay and grinding save 66.2 million SET instructions and 67.6 million Fibonacci instructions, reductions of 45.2% and 38.9%. Honest whole-verifier instruction ratios are 6.36× / 6.90× Rust. Diagnostic load was `[4.67626953125, 5.2314453125, 6.45849609375]` before SET and `[4.41845703125, 5.15771484375, 6.4208984375]` after Fibonacci; full-profile peak RSS was 71,836 / 79,336 KiB. Raw evidence is retained under `shared-rate`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Shared public bus boundary images

WordOuter.boundaryLeaves_eq, publicParts_eq and busResult_eq prove that one public bytecode-column image, both address-column images and prepared source metadata preserve every bus remainder. The function helpers inline into bus construction so those images are shared across all three sides and both directions.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,271,287 | 95,266,380 | 15.812 | 10.911 |
| replay-and-grinding | 80,355,125 | 106,249,207 | 9.216 | 10.824 |
| opened-path | 7,816,044 | 7,967,436 | 0.929 | 0.897 |
| merkle | 104,493,908 | 108,928,712 | 10.591 | 9.884 |
| outer | 110,918,431 | 154,576,650 | 11.432 | 16.042 |
| gkr | 235,050,356 | 234,983,786 | 21.779 | 20.884 |
| claim-ring-weight | 13,542,740 | 14,465,166 | 1.630 | 1.733 |
| claim-ring-target | 26,304,673 | 26,251,169 | 2.355 | 2.440 |
| claim-physical | 11,428,308 | 11,872,016 | 1.186 | 1.286 |
| claim-word | 236,545 | 301,410 | 0.075 | 0.076 |
| whir | 203,395,784 | 206,197,831 | 22.619 | 23.393 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 934,442,928 | 146,983,051 | 6.36× | 98.658 | 11.743 |
| SET / bad Merkle sibling | 930,245,177 | 124,644,870 | 7.46× | 94.306 | 9.197 |
| SET / bad GKR root | 175,035,022 | 2,662,898 | 65.73× | 19.989 | 0.299 |
| Fibonacci / honest | 1,014,967,007 | 153,471,586 | 6.61× | 98.211 | 12.716 |
| Fibonacci / bad Merkle sibling | 1,010,953,538 | 130,989,934 | 7.72× | 98.657 | 10.056 |
| Fibonacci / bad GKR root | 204,252,914 | 2,729,137 | 74.84× | 20.472 | 0.346 |

Fibonacci outer verification saves 44.2 million instructions, or 22.2%; SET outer saves 1.5 million. Honest whole-verifier instruction ratios are 6.36× / 6.61× Rust. Diagnostic load was `[6.5517578125, 6.08447265625, 6.32470703125]` before SET and `[6.34716796875, 6.0498046875, 6.31201171875]` after Fibonacci; full-profile peak RSS was 70,400 / 76,416 KiB. Raw evidence is retained under `shared-boundaries`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Paired terminal GKR slot weights

WordGkr.inputMleShared_eq proves that pairing the two segment slots for each of the 25 lanes preserves every terminal slice multilinear extension. The terminal checker shares one slot equality tensor and 25 paired lane weights across all 64 slices; openings_shared retains the exact acceptance predicate.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,269,673 | 95,266,347 | 9.395 | 9.449 |
| replay-and-grinding | 80,355,123 | 106,249,207 | 8.199 | 10.225 |
| opened-path | 7,816,044 | 7,967,436 | 0.834 | 0.881 |
| merkle | 104,493,907 | 108,928,708 | 8.637 | 9.569 |
| outer | 110,918,439 | 154,576,549 | 10.914 | 14.692 |
| gkr | 185,595,127 | 185,532,472 | 17.548 | 15.347 |
| claim-ring-weight | 13,542,831 | 14,465,166 | 1.464 | 1.569 |
| claim-ring-target | 26,304,755 | 26,251,169 | 2.288 | 2.287 |
| claim-physical | 11,427,903 | 11,872,004 | 1.124 | 1.218 |
| claim-word | 236,545 | 301,410 | 0.067 | 0.076 |
| whir | 203,396,087 | 206,197,777 | 21.015 | 21.720 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 884,989,503 | 146,983,051 | 6.02× | 86.904 | 11.919 |
| SET / bad Merkle sibling | 880,800,551 | 124,644,875 | 7.07× | 85.326 | 9.206 |
| SET / bad GKR root | 175,034,959 | 2,662,887 | 65.73× | 18.875 | 0.273 |
| Fibonacci / honest | 965,501,379 | 153,471,617 | 6.29× | 93.429 | 12.493 |
| Fibonacci / bad Merkle sibling | 961,507,160 | 130,989,925 | 7.34× | 92.543 | 9.682 |
| Fibonacci / bad GKR root | 204,253,262 | 2,729,149 | 74.84× | 20.036 | 0.301 |

GKR saves 49.5 million instructions per proof, or 21.0%, without changing the shared layer buffer. Honest whole-verifier instruction ratios are 6.02× / 6.29× Rust. Diagnostic load was `[4.37060546875, 5.21875, 5.9296875]` before SET and `[4.2607421875, 5.181640625, 5.91357421875]` after Fibonacci; full-profile peak RSS was 76,580 / 85,036 KiB. Raw evidence is retained under `shared-input-slots`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Direct Boolean coordinate decoding

Compiled.cubeIndexLoop_eq and cubeIndexDirect_eq prove that a direct high-to-low prefix loop retains the exact low-first Boolean index. Authenticated row decoding reads each coordinate through the original callback instead of building nested shifted callbacks.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,269,673 | 95,266,347 | 10.078 | 9.303 |
| replay-and-grinding | 80,355,123 | 106,249,207 | 7.927 | 9.781 |
| opened-path | 7,816,044 | 7,967,436 | 0.834 | 0.855 |
| merkle | 104,493,906 | 108,928,708 | 8.534 | 9.286 |
| outer | 110,918,408 | 154,576,548 | 10.500 | 14.844 |
| gkr | 185,595,124 | 185,532,473 | 15.603 | 15.238 |
| claim-ring-weight | 13,542,831 | 14,465,165 | 1.423 | 1.566 |
| claim-ring-target | 26,304,755 | 26,251,170 | 2.278 | 2.263 |
| claim-physical | 11,427,903 | 11,872,004 | 1.111 | 1.175 |
| claim-word | 236,545 | 301,410 | 0.064 | 0.067 |
| whir | 173,967,968 | 176,827,467 | 17.042 | 17.449 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 855,483,052 | 146,983,055 | 5.82× | 86.623 | 11.573 |
| SET / bad Merkle sibling | 851,303,363 | 124,644,847 | 6.83× | 80.508 | 9.020 |
| SET / bad GKR root | 175,035,670 | 2,662,886 | 65.73× | 20.566 | 0.274 |
| Fibonacci / honest | 936,037,154 | 153,471,604 | 6.10× | 88.081 | 12.176 |
| Fibonacci / bad Merkle sibling | 932,034,647 | 130,989,920 | 7.12× | 88.143 | 9.626 |
| Fibonacci / bad GKR root | 204,258,948 | 2,729,136 | 74.84× | 19.940 | 0.306 |

WHIR saves 29.4 million instructions on both fixtures, reductions of 14.5% / 14.2%. Honest whole-verifier instruction ratios are 5.82× / 6.10× Rust. Diagnostic load was `[2.9599609375, 3.517578125, 4.81787109375]` before SET and `[2.8828125, 3.4921875, 4.802734375]` after Fibonacci; full-profile peak RSS was 76,956 / 85,164 KiB. Raw evidence is retained under `direct-cube`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Equal-cell GKR interpolation

WordGkr.interpolate_eq proves that retaining equal adjacent endpoints preserves every multilinear interpolation. The fixed-capacity GKR fold uses this identity while reusing its owned buffer across layers.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,271,164 | 95,274,185 | 70.058 | 17.468 |
| replay-and-grinding | 80,355,132 | 106,249,127 | 36.753 | 16.029 |
| opened-path | 7,816,045 | 7,967,436 | 1.928 | 1.433 |
| merkle | 104,494,318 | 108,929,239 | 38.143 | 15.204 |
| outer | 110,918,451 | 154,577,062 | 18.270 | 21.932 |
| gkr | 177,477,685 | 177,661,792 | 28.637 | 27.541 |
| claim-ring-weight | 13,542,458 | 14,465,864 | 2.394 | 3.104 |
| claim-ring-target | 26,304,757 | 26,249,991 | 3.631 | 3.333 |
| claim-physical | 11,427,904 | 11,873,578 | 1.806 | 1.934 |
| claim-word | 236,546 | 301,665 | 0.185 | 0.128 |
| whir | 173,968,007 | 176,833,084 | 34.647 | 27.282 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 846,729,479 | 146,983,037 | 5.76× | 123.912 | 18.733 |
| SET / bad Merkle sibling | 842,693,002 | 124,644,865 | 6.76× | 131.761 | 14.236 |
| SET / bad GKR root | 175,036,773 | 2,662,898 | 65.73× | 42.057 | 0.505 |
| Fibonacci / honest | 927,877,559 | 153,471,576 | 6.05× | 132.024 | 20.069 |
| Fibonacci / bad Merkle sibling | 923,801,808 | 130,989,906 | 7.05× | 130.495 | 13.877 |
| Fibonacci / bad GKR root | 204,254,198 | 2,729,137 | 74.84× | 30.373 | 0.610 |

GKR saves approximately 8 million instructions per proof. Honest whole-verifier instruction ratios are 5.76× / 6.05× Rust. Diagnostic load was `[3.18896484375, 5.0458984375, 5.23095703125]` before SET and `[4.98974609375, 5.35986328125, 5.33056640625]` after Fibonacci; full-profile peak RSS was 75,524 / 75,796 KiB. Raw evidence is retained under `equal-cell-fold`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass. The approximately 5× target remains unmet.

## Direct base-word WHIR query folds

Pcs.baseProduct_eq, foldBaseWordEvaluated_eq and acceptsBaseEvaluated_eq prove that the initial authenticated base oracle folds directly into word extension accumulators. The native verifier constructs no extension-field value for each base cell. Its continuation uses the certified extension-word checker, retaining the exact WHIR branch and equation checks.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,269,796 | 95,266,362 | 10.213 | 9.263 |
| replay-and-grinding | 80,355,250 | 106,249,207 | 8.258 | 9.712 |
| opened-path | 7,816,056 | 7,967,436 | 0.860 | 0.850 |
| merkle | 104,494,077 | 108,928,708 | 9.104 | 9.007 |
| outer | 110,918,778 | 154,575,987 | 11.432 | 14.492 |
| gkr | 177,477,673 | 177,660,922 | 15.229 | 14.389 |
| claim-ring-weight | 13,542,871 | 14,465,616 | 1.526 | 1.515 |
| claim-ring-target | 26,304,791 | 26,249,973 | 2.506 | 2.281 |
| claim-physical | 11,427,904 | 11,872,825 | 1.150 | 1.178 |
| claim-word | 236,545 | 301,665 | 0.046 | 0.057 |
| whir | 160,746,987 | 162,741,371 | 16.048 | 15.686 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 792,344,276 | 146,983,038 | 5.39× | 73.709 | 11.400 |
| SET / bad Merkle sibling | 790,360,458 | 124,644,862 | 6.34× | 71.331 | 8.996 |
| SET / bad GKR root | 175,040,298 | 2,662,898 | 65.73× | 17.393 | 0.266 |
| Fibonacci / honest | 872,379,348 | 153,471,586 | 5.68× | 79.590 | 12.108 |
| Fibonacci / bad Merkle sibling | 870,662,238 | 130,989,917 | 6.65× | 79.191 | 9.554 |
| Fibonacci / bad GKR root | 204,253,260 | 2,729,148 | 74.84× | 19.295 | 0.289 |

Whole-verifier honest checks save 54.4 million SET instructions and 55.5 million Fibonacci instructions. Honest instruction ratios are 5.39× / 5.68× Rust. The approximately 5× target remains unmet. Diagnostic load was `[8.06689453125, 8.404296875, 6.775390625]` before SET and `[7.5810546875, 8.2978515625, 6.74951171875]` after Fibonacci; full-profile peak RSS was 76,564 / 85,544 KiB. Raw evidence is retained under `base-fold`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass.

## Shared RMFE powers in GKR

WordGkr.powerTable_get, evaluateOfFn and muImage_get certify one scalar-power image shared by all sixteen RMFE basis evaluations. The layer checker materializes the image before its scalar sum, and outgoing claims retain it for later coordinate reads. The initial claim uses the same iterative power construction for its sixty-four slices.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,270,753 | 95,267,946 | 21.831 | 14.917 |
| replay-and-grinding | 80,355,520 | 106,249,212 | 14.810 | 16.102 |
| opened-path | 7,815,677 | 7,967,437 | 2.329 | 1.442 |
| merkle | 104,493,916 | 108,928,779 | 14.269 | 14.851 |
| outer | 110,918,447 | 154,576,507 | 17.396 | 23.259 |
| gkr | 165,124,821 | 165,211,265 | 23.537 | 21.427 |
| claim-ring-weight | 13,543,891 | 14,467,016 | 2.275 | 1.969 |
| claim-ring-target | 26,305,201 | 26,249,899 | 3.428 | 2.532 |
| claim-physical | 11,426,923 | 11,871,652 | 1.732 | 1.844 |
| claim-word | 236,545 | 301,665 | 0.114 | 0.147 |
| whir | 160,741,680 | 162,732,638 | 25.031 | 28.909 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 780,095,175 | 146,982,986 | 5.31× | 125.396 | 18.307 |
| SET / bad Merkle sibling | 777,963,736 | 124,644,859 | 6.24× | 118.617 | 14.189 |
| SET / bad GKR root | 175,059,982 | 2,662,899 | 65.74× | 33.957 | 0.484 |
| Fibonacci / honest | 860,064,993 | 153,471,580 | 5.60× | 137.342 | 18.699 |
| Fibonacci / bad Merkle sibling | 858,300,330 | 130,989,843 | 6.55× | 122.089 | 14.977 |
| Fibonacci / bad GKR root | 204,254,431 | 2,729,136 | 74.84× | 30.744 | 0.480 |

GKR saves approximately 12.3 million instructions per fixture. Honest whole-verifier instruction ratios are 5.31× / 5.60× Rust. The approximately 5× target remains unmet. Diagnostic load was `[29.55908203125, 34.07568359375, 26.4423828125]` before SET and `[28.63330078125, 33.80859375, 26.39697265625]` after Fibonacci; full-profile peak RSS was 71,468 / 78,864 KiB. Raw evidence is retained under `shared-mu`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass.

## Prepared GKR multiplier trial

The two largest buffer folds use shared CompStark byte maps in this measured candidate. Its complete buffer equality proof and native regressions pass, but map construction outweighs the saved products on these fixture dimensions. The candidate is not retained.

| Diagnostic phase | SET instructions | Fibonacci instructions |
| --- | ---: | ---: |
| GKR, scalar word folds | 165,124,821 | 165,211,265 |
| GKR, prepared map folds | 175,066,133 | 175,146,017 |

Raw counters, loaded-host timings, load averages and RSS are retained under `prepared-gkr-trial`.

## Certified five-product word multiplication

The native word field dictionary uses CompStark’s five-point interpolation product. Both the dictionary and direct multiplication substitutions are kernel-checked equalities.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,269,786 | 95,275,949 | 14.699 | 10.332 |
| replay-and-grinding | 80,355,128 | 106,249,498 | 13.618 | 10.867 |
| opened-path | 7,816,045 | 7,967,436 | 1.569 | 0.933 |
| merkle | 104,493,918 | 108,929,231 | 15.814 | 10.451 |
| outer | 110,917,440 | 154,296,684 | 11.245 | 18.734 |
| gkr | 160,015,892 | 160,049,396 | 15.657 | 16.060 |
| claim-ring-weight | 13,556,814 | 14,471,520 | 1.562 | 2.817 |
| claim-ring-target | 26,303,541 | 26,250,449 | 2.428 | 4.206 |
| claim-physical | 11,413,883 | 11,849,723 | 1.227 | 2.087 |
| claim-word | 236,545 | 301,410 | 0.073 | 0.126 |
| whir | 159,906,313 | 161,898,900 | 17.030 | 26.235 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 774,134,052 | 146,983,033 | 5.27× | 222.662 | 31.642 |
| SET / bad Merkle sibling | 771,915,046 | 124,644,880 | 6.19× | 421.825 | 30.963 |
| SET / bad GKR root | 175,047,918 | 2,662,887 | 65.74× | 70.235 | 0.535 |
| Fibonacci / honest | 853,725,168 | 153,471,660 | 5.56× | 151.547 | 28.551 |
| Fibonacci / bad Merkle sibling | 851,970,601 | 130,989,931 | 6.50× | 247.050 | 16.542 |
| Fibonacci / bad GKR root | 204,253,774 | 2,729,136 | 74.84× | 46.825 | 0.573 |

The retained product reduces GKR by about 5.2 million instructions and whole-verifier honest ratios to 5.27× / 5.56× Rust. Explicit ring and product wrappers did not improve the counts and are omitted. Diagnostic load was `[17.84912109375, 24.50634765625, 25.76171875]` before SET and `[17.2021484375, 24.14404296875, 25.6298828125]` after Fibonacci; full-profile peak RSS was 77,336 / 78,920 KiB. Raw evidence is retained under `five-dictionary`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass.

## Word-carrier ring-switch targets

Ring-switch targets prepare stage coefficients once, apply every additive Frobenius stage with specialized word squares, and accumulate base-generator weights in the word carrier. The specification-valued result is constructed once at the target interface; a kernel-checked compiler equality preserves every input.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,269,674 | 95,266,348 | 9.818 | 9.998 |
| replay-and-grinding | 80,355,123 | 106,249,207 | 8.292 | 10.538 |
| opened-path | 7,816,044 | 7,967,436 | 0.837 | 0.905 |
| merkle | 104,493,907 | 108,928,709 | 8.945 | 9.933 |
| outer | 110,917,447 | 154,296,242 | 11.312 | 15.492 |
| gkr | 160,015,914 | 160,047,254 | 14.577 | 14.335 |
| claim-ring-weight | 13,556,813 | 14,471,414 | 1.500 | 1.636 |
| claim-ring-target | 2,119,623 | 2,110,555 | 0.193 | 0.198 |
| claim-physical | 11,415,914 | 11,852,220 | 1.180 | 1.322 |
| claim-word | 236,513 | 301,408 | 0.072 | 0.078 |
| whir | 159,910,938 | 161,894,251 | 16.750 | 17.370 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 749,937,460 | 146,983,026 | 5.10× | 125.249 | 19.636 |
| SET / bad Merkle sibling | 747,731,751 | 124,644,882 | 6.00× | 119.184 | 15.899 |
| SET / bad GKR root | 175,048,249 | 2,662,887 | 65.74× | 31.218 | 0.502 |
| Fibonacci / honest | 829,575,126 | 153,471,587 | 5.41× | 115.272 | 17.631 |
| Fibonacci / bad Merkle sibling | 827,859,036 | 130,989,940 | 6.32× | 117.254 | 14.472 |
| Fibonacci / bad GKR root | 204,252,559 | 2,729,149 | 74.84× | 28.756 | 0.479 |

The ring-target phase falls from about 26.3 million to 2.1 million instructions on each fixture. Honest whole-verifier instruction ratios are 5.10× / 5.41× Rust. Diagnostic load was `[15.326171875, 20.05908203125, 23.10791015625]` before SET and `[14.5791015625, 19.8251953125, 23.015625]` after Fibonacci; full-profile peak RSS was 76,592 / 85,416 KiB. Raw evidence is retained under `word-ring-target`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass.

## Unboxed sampled WHIR accumulation

Sampled base and extension columns accumulate directly into three UInt64 XOR registers. The exact finite-interval sum theorem connects the loop to the protocol fold; neither fold constructs a list or a boxed running accumulator.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,269,692 | 95,266,348 | 9.729 | 9.930 |
| replay-and-grinding | 80,355,125 | 106,249,208 | 8.518 | 10.408 |
| opened-path | 7,816,044 | 7,967,436 | 0.882 | 0.896 |
| merkle | 104,493,907 | 108,928,708 | 9.236 | 9.591 |
| outer | 110,917,439 | 154,296,242 | 11.366 | 15.593 |
| gkr | 160,015,894 | 160,047,256 | 14.249 | 14.354 |
| claim-ring-weight | 13,556,813 | 14,471,414 | 1.512 | 1.666 |
| claim-ring-target | 2,119,623 | 2,110,555 | 0.199 | 0.195 |
| claim-physical | 11,415,914 | 11,852,216 | 1.201 | 1.276 |
| claim-word | 236,513 | 301,408 | 0.062 | 0.074 |
| whir | 148,015,363 | 149,993,491 | 15.376 | 16.011 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 738,211,799 | 146,983,022 | 5.02× | 72.106 | 11.917 |
| SET / bad Merkle sibling | 736,004,904 | 124,644,848 | 5.90× | 71.669 | 9.507 |
| SET / bad GKR root | 175,049,035 | 2,662,886 | 65.74× | 18.980 | 0.338 |
| Fibonacci / honest | 817,684,840 | 153,471,585 | 5.33× | 79.572 | 12.456 |
| Fibonacci / bad Merkle sibling | 815,927,140 | 130,989,936 | 6.23× | 79.135 | 9.859 |
| Fibonacci / bad GKR root | 204,233,393 | 2,729,148 | 74.83× | 20.856 | 0.307 |

WHIR falls by about 11.9 million instructions per fixture. Honest whole-verifier instruction ratios are 5.02× / 5.33× Rust. The detailed SET WHIR profile attributes 63.5 million instructions to folds and 49.5 million to terminal weight evaluation. Diagnostic load was `[10.02392578125, 14.953125, 20.3798828125]` before SET and `[9.78173828125, 14.82080078125, 20.3076171875]` after Fibonacci; full-profile peak RSS was 77,488 / 85,920 KiB. Raw evidence is retained under `unboxed-whir`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass.

## Parity-indexed GKR transpose rows

Immutable sparse transpose rows reduce their integer coefficients to characteristic-two parity once. The runtime row loop reads only live indices and accumulates three UInt64 XOR registers; coefficient-parity, row-sum and outgoing-claim theorems preserve the complete GKR decision.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,271,469 | 95,266,451 | 17.836 | 11.373 |
| replay-and-grinding | 80,355,125 | 106,249,425 | 10.270 | 10.724 |
| opened-path | 7,816,044 | 7,967,436 | 1.034 | 0.936 |
| merkle | 104,493,908 | 108,928,708 | 11.436 | 10.127 |
| outer | 110,917,450 | 154,296,266 | 10.861 | 15.704 |
| gkr | 129,352,393 | 129,376,133 | 11.150 | 11.110 |
| claim-ring-weight | 13,555,569 | 14,470,192 | 1.910 | 1.869 |
| claim-ring-target | 2,119,624 | 2,110,555 | 0.209 | 0.254 |
| claim-physical | 11,415,921 | 11,852,356 | 1.224 | 1.689 |
| claim-word | 236,514 | 301,408 | 0.099 | 0.100 |
| whir | 148,019,970 | 149,993,583 | 16.352 | 17.730 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 707,522,134 | 146,983,040 | 4.81× | 76.780 | 12.337 |
| SET / bad Merkle sibling | 705,437,329 | 124,644,865 | 5.66× | 69.296 | 9.260 |
| SET / bad GKR root | 175,050,886 | 2,662,898 | 65.74× | 22.614 | 0.350 |
| Fibonacci / honest | 787,008,245 | 153,471,616 | 5.13× | 79.494 | 12.684 |
| Fibonacci / bad Merkle sibling | 785,362,406 | 130,989,935 | 6.00× | 96.130 | 10.022 |
| Fibonacci / bad GKR root | 204,233,723 | 2,729,136 | 74.83× | 22.411 | 0.330 |

The GKR phase saves about 30.7 million instructions per fixture. Honest whole-verifier ratios are 4.81× / 5.13× Rust. This measurement includes the merge of main at 1fc6f3a and its ArkLib ba43933c / VCVio b15b5fb1 pins; the merge itself preserves the preceding counts. Diagnostic load was `[4.8837890625, 7.8330078125, 12.89404296875]` before SET and `[4.8935546875, 7.78564453125, 12.8515625]` after Fibonacci; full-profile peak RSS was 74,876 / 76,672 KiB. Raw evidence is retained under `parity-gkr`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass.

## Word-carrier AIR expression evaluation

AIR expression trees retain word values through every arithmetic node and construct a specification scalar only for the complete expression. Flush-coordinate evaluation uses the same certified interpreter. Upstream public MLE, fingerprint and bus consumers compile with the shared equality tensor and certified five-product dictionary.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,271,033 | 95,266,450 | 59.596 | 10.797 |
| replay-and-grinding | 80,355,124 | 106,249,425 | 8.809 | 10.663 |
| opened-path | 7,816,043 | 7,967,436 | 0.860 | 0.923 |
| merkle | 104,493,907 | 108,928,740 | 9.792 | 10.415 |
| outer | 97,238,343 | 140,758,730 | 10.222 | 15.134 |
| gkr | 129,352,501 | 129,376,203 | 11.044 | 11.300 |
| claim-ring-weight | 13,555,906 | 14,470,087 | 1.734 | 1.748 |
| claim-ring-target | 2,119,368 | 2,110,556 | 0.190 | 0.207 |
| claim-physical | 11,416,661 | 11,852,276 | 1.174 | 1.349 |
| claim-word | 236,513 | 301,408 | 0.062 | 0.086 |
| whir | 148,020,712 | 149,993,511 | 15.956 | 17.592 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 693,841,371 | 146,983,027 | 4.72× | 79.368 | 12.272 |
| SET / bad Merkle sibling | 691,756,280 | 124,644,848 | 5.55× | 73.069 | 9.670 |
| SET / bad GKR root | 175,049,947 | 2,662,886 | 65.74× | 21.691 | 0.400 |
| Fibonacci / honest | 773,468,319 | 153,471,618 | 5.04× | 85.115 | 12.994 |
| Fibonacci / bad Merkle sibling | 771,821,335 | 130,989,934 | 5.89× | 85.142 | 10.261 |
| Fibonacci / bad GKR root | 204,232,865 | 2,729,148 | 74.83× | 21.951 | 0.408 |

Outer algebra falls by 13.7 million / 13.5 million instructions. Honest whole-verifier ratios are 4.72× / 5.04× Rust. The largest remaining phase is WHIR at 148.0 million / 150.0 million instructions. Diagnostic load was `[9.3330078125, 8.6923828125, 10.07568359375]` before SET and `[9.12744140625, 8.6689453125, 10.05322265625]` after Fibonacci; full-profile peak RSS was 70,552 / 77,312 KiB. Raw evidence is retained under `word-air`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass.

## Prepared word equality kernels and shared closing coordinates

Equality kernels prepare one word per coordinate and evaluate their characteristic-two affine factor with addition alone. Closing points are converted to indexed word coordinates once and shared across the complete accumulated weight expression. `equalityFactor_eq_add`, `EvaluatedWeight.evaluatePoint_eq`, and the complete WHIR acceptance refinements certify exact agreement with the specification.

| Diagnostic phase | SET instructions | Fibonacci instructions | SET ms | Fibonacci ms |
| --- | ---: | ---: | ---: | ---: |
| parse | 92,269,914 | 95,266,450 | 9.817 | 10.139 |
| replay-and-grinding | 80,355,123 | 106,249,425 | 8.383 | 10.788 |
| opened-path | 7,816,044 | 7,967,436 | 0.845 | 0.895 |
| merkle | 104,493,909 | 108,928,710 | 9.619 | 10.547 |
| outer | 97,238,343 | 140,758,654 | 9.981 | 14.547 |
| gkr | 129,352,477 | 129,376,175 | 10.977 | 11.195 |
| claim-ring-weight | 9,847,632 | 10,612,494 | 1.145 | 1.234 |
| claim-ring-target | 2,121,627 | 2,113,884 | 0.202 | 0.193 |
| claim-physical | 7,457,870 | 8,031,683 | 0.849 | 0.963 |
| claim-word | 176,655 | 243,815 | 0.081 | 0.079 |
| whir | 133,527,497 | 135,042,357 | 14.619 | 16.800 |

| Fixture / decision | Lean instructions | Rust instructions | Ratio | Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET / honest | 671,436,595 | 146,983,045 | 4.57× | 72.331 | 12.798 |
| SET / bad Merkle sibling | 669,918,711 | 124,644,867 | 5.37× | 67.349 | 10.575 |
| SET / bad GKR root | 175,050,377 | 2,662,898 | 65.74× | 20.040 | 0.483 |
| Fibonacci / honest | 750,762,010 | 153,471,601 | 4.89× | 77.423 | 13.188 |
| Fibonacci / bad Merkle sibling | 749,186,548 | 130,989,918 | 5.72× | 80.573 | 10.119 |
| Fibonacci / bad GKR root | 204,242,117 | 2,729,137 | 74.84× | 23.021 | 0.373 |

WHIR falls by 14.5 million / 15.0 million instructions; claim preparation saves another 7.7 million / 7.8 million. Honest whole-verifier instruction ratios are 4.57× / 4.89× Rust, meeting the approximately 5× target on both named fixtures. The twelve-layer GKR checker retains its shared interpolation buffer and in-place folds. The largest remaining diagnostic phase is Fibonacci outer algebra at 140.8 million instructions, followed by WHIR at 135.0 million. Some protocol and plaintext interfaces still expose specification-field values; conversion confined to the byte codec across the complete verifier remains outstanding. Malformed-input ratios remain larger because the equivalent Lean decision performs more work before rejection. Diagnostic load was `[7.14208984375, 8.80908203125, 9.72314453125]` before SET and `[6.73876953125, 8.6669921875, 9.6669921875]` after Fibonacci; full-profile peak RSS was 76,696 / 83,120 KiB. Raw evidence is retained under `word-equality`. Byte-identity and malformed-proof regressions, the full test suite, axiom audit and ratcheted instruction gate pass.

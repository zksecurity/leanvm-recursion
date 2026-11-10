# Keccak GKR prover measurements

The experimental native reduction is byte-identical to pinned Rust on the active VM Keccak fixture (512 padded permutations) and a deterministic heavy fixture (2,048 nonzero permutations). The specification prover has a composed completeness theorem; the native prover’s refinement and resulting acceptance theorem are not established. The performance target for this implementation is within about 5× Rust's single-thread instructions.

The measured phase is the entire production `Keccak reduction`: segment/lane sampling, middle-state claim, twelve products and pack/position sumchecks, beta batching and transposition, then both terminal openings. Witness slicing and the externally supplied output claims are setup outside the counted phase. There are 1,263 transmitted scalars and 259 challenges for active Keccak, and 1,311 scalars and 285 challenges for heavy Keccak. The stream includes the caller's 25 output-lane claims; the reduction itself starts after those are bound.

| Fixture | Implementation | Threads | Median reduction seconds | Median user instructions | Median user cycles | Median peak RSS KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Active | Lean | 1 | 0.940073 | 5,014,298,759 | 2,354,575,349 | 226,848 |
| Active | Rust | 1 | 0.050522 | 291,411,437 | 189,924,158 | 12,288 |
| Active | Rust | 16 | 0.040393 | 313,674,417 | 412,842,120 | 12,544 |
| Heavy | Lean | 1 | 3.362474 | 12,370,926,228 | 11,122,586,104 | 274,396 |
| Heavy | Rust | 1 | 0.111479 | 796,303,889 | 436,784,442 | 20,880 |
| Heavy | Rust | 16 | 0.072802 | 836,723,356 | 1,051,407,100 | 26,008 |

Lean uses 17.21× and 15.54× the one-thread Rust instruction counts on active and heavy Keccak respectively. The instruction counts are 5.01 billion and 12.37 billion, compared with baseline phase totals of 37.58 billion and 138.46 billion. The 5× single-thread instruction target remains unmet. The wall-time ratios against Rust depend strongly on concurrent host load; these samples are loaded-host diagnostics, not a quiet-host release baseline.

Measurements use one warmup and three measured runs, interleaved by fixture and implementation under `/tmp/compstark-bench.lock`. Single-thread processes use CPU 5. `perf stat` is disabled during setup and controlled through FIFO acknowledgments immediately around the reduction; inherited `instructions:u` and `cycles:u` include Rust workers. Missing or multiplexed counters reject a run. Every measured Lean run checks all sliced witness layers, scalar bytes, batch claims, challenges and terminal openings; Rust output buffers are also compared byte for byte. Wall times come from each implementation's in-phase monotonic clock, not total subprocess elapsed time.

The host is an AMD Ryzen 7 3700X (8 physical cores). One-minute loads ranged from 6.22 to 6.56. Lean is 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, release); Rust is `rustc 1.99.1 (58cf8f9c3 2026-10-13)`, built with `-C target-cpu=native`, thin LTO and one codegen unit. Rust's pinned source revision is `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. The external harness compiles the original production modules without modifying their arithmetic or tracked sources. Tracing has no subscriber during these component runs.

The measured native modules are unchanged by the separate `Cofactor.lean` and `Completeness.lean` specification proofs, which are outside the measured executable’s imports.

[Raw runs and fingerprints](keccak-gkr-benchmark.json) retain every counter, load sample, output, toolchain, CPU description, native-source fingerprint, measured executable digest and fixture digest. These runs do not measure total allocated bytes. Peak RSS comes from `/usr/bin/time` around each complete diagnostic process, including setup, witness retention, file comparisons and the Rust layer replay, rather than exclusive phase allocations.

Reproduce the reference fixtures with `python3 tests/rust/generate-gkr.py /path/to/pinned/leanMultisig`, then run `python3 scripts/bench-gkr.py`. The script scopes its Lake build to 12 GiB and writes `.lake/gkr-benchmark.json`. Native compilation and fixture generation precede the benchmark lock. The reference executable stays under `.lake/`; the temporary source checkout can be deleted after generation.

Production phase counters are available through `python3 scripts/profile-gkr.py OUTPUT.json`. Each fixture runs once for each named phase, with full byte conformance checked after every run. The phase observer wraps the same monadic reduction as the pure `prove` entry point. `total` surrounds the complete reduction; the remaining marks partition setup, RMFE preparation, 47-coefficient products, pack rounds, position rounds, beta batching, and terminal openings. Counter enable/disable overhead is included in each measurement. [Baseline phase counters](keccak-gkr-phases-baseline.json) retain the source fingerprints and loaded-host samples.

[RMFE byte-pair phase counters](keccak-gkr-phases-rmfe.json) use one fully checked run per phase and fixture. The RMFE mark includes construction of the retained table after the first four pack challenges.

| Phase | Active baseline | Active byte-pair | Heavy baseline | Heavy byte-pair |
| --- | ---: | ---: | ---: | ---: |
| Setup | 30,972,174 | 30,969,865 | 117,383,405 | 117,382,582 |
| RMFE | 8,332,153,367 | 232,422,305 | 17,358,886,073 | 822,132,533 |
| Products | 7,168,053,460 | 561,347,009 | 39,510,516,585 | 2,231,554,600 |
| Pack rounds | 19,124,542,959 | 4,268,129,080 | 77,606,652,743 | 8,813,520,079 |
| Position rounds | 2,163,348,049 | 708,514,644 | 2,163,677,625 | 708,651,233 |
| Beta batching | 225,156,042 | 224,964,119 | 225,147,836 | 225,001,531 |
| Openings | 521,814,869 | 409,819,133 | 1,410,836,976 | 813,732,945 |
| Total | 37,583,102,904 | 6,453,048,437 | 138,462,198,809 | 13,800,892,665 |


The native layer uses byte-pair lookup products on raw sixteen-bit RMFE inputs, byte-grouped coefficient accumulation, and prepared extension maps for shared fold challenges. Its first four pack coordinates are reduced through a ternary tensor; the extension table is allocated after those coordinates bind. Position rounds materialize their four cubic coefficients once per row. Terminal bit openings use eight-by-eight word transposes and byte-selection tables. The kernel proofs cover the RMFE column evaluations, binary polynomial products, byte transposition, scalar maps, packed reads and writes, and complete packed folding; they do not establish complete native prover refinement.

The position-specific evaluation maps occupy 58,982,400 bytes per layer. The complete diagnostic process peaks near 222–268 MiB median RSS on these fixtures, including setup, retained witness layers, and conformance checks.

`foldPacked_toArray` proves that the actual shared-challenge packed fold equals the specification array fold at every width, including the empty result at width zero. `foldPacked_column_mle` transfers this equality to the protocol multilinear evaluation of every retained row-major column. These kernel refinements do not cover native message generation or transfer specification completeness to the native prover.

The [fold-refinement diagnostic](keccak-gkr-phases-fold.json) records one checked run per fixture for the total and pack marks with descending packed folding. The [word-kernel comparison](keccak-gkr-benchmark-word.json) retains the earlier repeated measurements.

Shared-challenge multiplication uses CompStark’s certified `Sumcheck.Prepared` maps. Preparation joins low/high nibble products into byte maps, and lookups use machine-size offsets. Position-weighted powers use one prepared challenge throughout their recurrence; `successiveWeights_eq` proves each entry equals `weight * s^i`.

The [word-kernel phase counters](keccak-gkr-phases-optimized.json) retain the measurements before shared-map preparation and power recurrence. The prepared-map change reduces repeated total instructions by 10.05% on active and 4.72% on heavy Keccak.


The tensor accumulator and position-map reads use erased bounds proofs with machine-size indices. `eqTable_get` proves every native Boolean equality-table entry is the protocol equality weight, and `eqTable_get_toField` transports it through the word-field isomorphism. The [prepared-map comparison](keccak-gkr-benchmark-prepared.json) retains the preceding repeated checkpoint. Removing the checked tensor accesses reduces repeated instructions by 5.03% on active and 8.04% on heavy Keccak.


Three shared 65,536-word tables hold low/low, low/high and high/high products of embedded bytes. A fourth 65,536-word table holds multiplication by the all-ones embedding. Together these tables occupy 2,097,152 bytes. They are process-wide pure constants, constructed during executable initialization before the reduction counter marks; their construction contributes to whole-process time and peak RSS. The ternary tensor retains raw sixteen-bit assignments, fills contiguous rows, and uses machine counters and literal machine offsets in its product loop.

`prepareRmfeProducts_mul` and `prepareRmfeProducts_ones` prove exact equality to the word polynomial kernel. `embeddingRaw_poly` identifies the native raw embedding with the certified RMFE polynomial, `prepareRmfeProducts_mul_poly` proves the corresponding polynomial product, and `prepareRmfeProducts_mul_project` proves the pointwise input product after projection. `prepareRmfeProducts_chi_poly` gives the precise affine chi polynomial computed by the native payload kernel. These theorems cover the product lookup arithmetic; the full native transcript refinement and acceptance transfer remain open.

The [bounds-refined comparison](keccak-gkr-benchmark-bounds.json) and [phase counters](keccak-gkr-phases-bounds.json) retain the preceding checkpoint. Byte-pair products and contiguous machine-indexed ternary tensors reduce repeated instructions by 15.19% on active and 25.09% on heavy Keccak.


The profiler also marks four subsets of the pack phase: position-map preparation, raw ternary tensor construction and accumulation, cofactor coefficient generation, and shared-challenge folding. These marks are nested inside `pack`; add only the disjoint top-level phases when computing a total. The [pack subphase counters](keccak-gkr-phases-pack.json) retain one checked run per fixture and subphase. Counter control calls add 0.04% active and 0.08% heavy instructions to the diagnostic total compared with the repeated checkpoint.

| Pack subset | Active instructions | Heavy instructions |
| --- | ---: | ---: |
| Position-map preparation | 2,765,824,820 | 2,765,915,509 |
| Ternary tensor | 699,428,835 | 2,797,288,047 |
| Cofactor coefficients | 502,660,028 | 2,486,432,014 |
| Shared-challenge folds | 263,714,920 | 727,362,977 |

The [machine-index map-loop counters](keccak-gkr-phases-map-loop.json) record checked diagnostic runs with a `USize` subset counter and erased load/store bounds. `extendWeightByte_eq` proves the complete loop equal to its checked natural-coordinate recursion. Map preparation takes 2,251,607,099 active and 2,251,682,133 heavy instructions, 18.59% below the byte-map checkpoint. Diagnostic totals are 5,941,601,564 active and 13,298,827,981 heavy instructions (20.39× and 16.70× the preceding repeated Rust single-thread medians); these single diagnostic runs are distinct from the repeated comparison above. Both fixtures retain complete byte conformance.

The [byte-pair repeated comparison](keccak-gkr-benchmark-rmfe.json) retains the checkpoint before machine-index map construction. The map-loop repeated comparison reduces active instructions by 7.93% and heavy instructions by 3.64%. The fixed-buffer refinement lemmas identify machine reads and stores with CompPoly’s certified packed buffer operations, including exact zero-buffer contents and preservation of unselected coordinates.

Position-map widths use bounded machine shifts, and byte-block addresses use machine arithmetic outside the subset loop. `weightWidth_eq` and `weightSource_eq` prove equality to the natural-coordinate expressions. The [shift phase counters](keccak-gkr-phases-shift.json) isolate the width change; the [map-loop repeated comparison](keccak-gkr-benchmark-map-loop.json) retains the preceding checkpoint. The current repeated comparison reduces instructions by 15.60% active and 6.98% heavy relative to that checkpoint.

The [machine-index phase counters](keccak-gkr-phases-machine.json) measure the current implementation with complete fixture conformance after every phase run. Position-map preparation uses 52.12% fewer instructions than the byte-pair checkpoint.

| Phase | Active instructions | Heavy instructions |
| --- | ---: | ---: |
| Setup | 30,969,865 | 117,381,185 |
| RMFE | 232,421,531 | 822,121,474 |
| Products | 561,347,855 | 2,231,556,746 |
| Pack rounds | 2,829,230,167 | 7,383,381,993 |
| Position rounds | 708,515,991 | 708,598,329 |
| Beta batching | 224,963,334 | 225,002,634 |
| Openings | 409,818,115 | 813,735,005 |
| Total | 5,014,255,802 | 12,370,881,676 |

| Nested pack subset | Active instructions | Heavy instructions |
| --- | ---: | ---: |
| Position-map preparation | 1,324,388,031 | 1,324,386,648 |
| Ternary tensor | 699,428,813 | 2,797,164,646 |
| Cofactor coefficients | 502,665,844 | 2,486,439,856 |
| Shared-challenge folds | 263,712,456 | 727,317,279 |

The product kernel retains each pack’s weighted coefficient buffer. The early tensor reuses their evaluations at the sixteen binary assignments, and computes RMFE products only at the 65 nonbinary assignments. A single prepared product challenge serves both Horner evaluation and position-map construction. `evaluatePackedLoop_polyEval` proves the native packed Horner result equals protocol coefficient evaluation; `productPayload_get` proves every output of the complete payload loop equals its position’s bit-packed chi expression. These are component refinements; native transcript equality and completeness transfer remain unfinished.

[Product-reuse phase counters](keccak-gkr-phases-reuse-shared.json) retain exact fixture conformance for every run. These single diagnostic totals are 16.95× Rust’s preceding active single-thread median and 15.17× its heavy median.

| Phase | Active instructions | Heavy instructions |
| --- | ---: | ---: |
| Setup | 30,969,865 | 117,381,185 |
| RMFE | 232,425,864 | 822,254,798 |
| Products | 561,286,861 | 2,231,475,550 |
| Pack rounds | 2,755,859,500 | 7,088,722,878 |
| Position rounds | 708,548,713 | 708,580,692 |
| Beta batching | 224,985,151 | 225,004,291 |
| Openings | 409,816,496 | 813,741,061 |
| Total | 4,940,886,907 | 12,076,011,459 |

The tail pack kernel accumulates only the constant and leading coefficients, using four extension products per row position. It recovers the linear coefficient from the running equality-weighted claim. A zero entering equality coordinate uses the complete three-coefficient kernel. `packRow_eval` and `packRound_eval` prove evaluation of the actual full native accumulators; `packRowEndpoints_eq` and `packEndpoints_eq` prove the endpoint accumulators equal their full-kernel projections. `packRoundFromClaim_eq` proves exact reconstruction under the running sumcheck invariant, including zero coordinates. The invariant’s propagation through the complete native layer remains part of the unfinished transcript refinement.

[Endpoint phase counters](keccak-gkr-phases-endpoints.json) use the consolidated CompPoly `9e0e342` and CompStark `9dd2738e` pins. These diagnostic totals are 15.86× and 14.14× the preceding single-thread Rust medians.

| Phase | Active instructions | Heavy instructions |
| --- | ---: | ---: |
| Setup | 30,969,884 | 117,381,185 |
| RMFE | 232,431,775 | 822,173,319 |
| Products | 562,221,177 | 2,232,436,715 |
| Pack rounds | 2,436,848,818 | 6,268,648,035 |
| Position rounds | 708,511,221 | 708,573,518 |
| Beta batching | 224,963,211 | 225,013,463 |
| Openings | 409,816,156 | 813,761,700 |
| Total | 4,622,402,791 | 11,256,763,558 |

A round shares one certified prepared challenge map across all four position tables and across both quadratic-opening factors. `foldArrayShared_eq` proves the exact array-fold equality at every width. `packRow_chi` identifies the complete native cofactor row with the protocol chi expression, using the position-shift permutation. The [shared-array-map phase counters](keccak-gkr-phases-array-shared.json) retain byte conformance on both fixtures. Position instructions fall by 10.91%; the diagnostic totals are 15.57× and 14.03× the preceding single-thread Rust medians.

| Phase | Active instructions | Heavy instructions |
| --- | ---: | ---: |
| Setup | 30,969,883 | 117,381,185 |
| RMFE | 232,431,314 | 822,146,868 |
| Products | 562,224,296 | 2,232,568,234 |
| Pack rounds | 2,436,893,001 | 6,268,614,602 |
| Position rounds | 631,187,292 | 631,244,303 |
| Beta batching | 224,963,617 | 224,998,835 |
| Openings | 403,375,395 | 807,320,235 |
| Total | 4,538,674,890 | 11,173,009,806 |

The position kernel accumulates only transmitted coefficients 0, 2 and 3, using scalar word arguments. `positionRows_eq` and `positionRound_eq` identify each accumulated message coefficient with the complete cubic row sum. The [transmitted-position phase counters](keccak-gkr-phases-transmitted-position.json) check the full Rust stream after every run. Diagnostic totals are 15.23× active and 13.90× heavy Rust single-thread instructions. The profiler retains an immutable executable copy while waiting for the shared benchmark lock.

| Phase | Active instructions | Heavy instructions |
| --- | ---: | ---: |
| Setup | 30,969,869 | 117,381,186 |
| RMFE | 232,436,287 | 822,162,500 |
| Products | 562,221,959 | 2,232,493,781 |
| Pack rounds | 2,436,847,515 | 6,268,622,442 |
| Position rounds | 530,673,536 | 530,711,192 |
| Beta batching | 224,965,103 | 225,004,731 |
| Openings | 403,380,287 | 807,321,881 |
| Total | 4,438,136,629 | 11,072,500,627 |

`honestCofactorPolynomial_eq` and `firstHonestPolynomial_eq` identify bounded-degree honest polynomials from their evaluations. `SpecificationHonest.eq_specificationTranscript` identifies an entire honest transcript with `specificationTranscript` at its retained challenges, including the recursively propagated layer claims and both openings. `prove_layers_size` supplies the actual production prover's twelve-layer shape to `nativeTranscript`. `sliceBit_wordBits`, `lane_toField`, `outputWords_get` and `outputWords_toField` connect native committed-word folding to the protocol's multilinear word opening. The native product/tensor invariants, complete layer propagation, and quadratic-opening message refinements are still required to establish native honesty and transfer completeness.

The endpoint kernel uses machine loop coordinates, materialized chi shifts and proved in-bounds packed reads. `packRowEndpointsNative_eq` identifies the actual native loop with the complete endpoint accumulator. The [machine-endpoint phase counters](keccak-gkr-phases-machine-endpoints.json) retain byte conformance on both fixtures. Tail coefficient instructions fall by 5.90% active and 6.31% heavy; total instruction ratios are 15.14× and 13.74× Rust.

| Phase | Active instructions | Heavy instructions |
| --- | ---: | ---: |
| Setup | 30,969,867 | 117,381,190 |
| RMFE | 232,439,971 | 822,157,808 |
| Products | 562,228,218 | 2,232,473,913 |
| Pack rounds | 2,411,093,541 | 6,136,364,714 |
| Position rounds | 530,665,793 | 530,715,676 |
| Beta batching | 224,967,390 | 225,007,472 |
| Openings | 403,380,128 | 807,321,403 |
| Total | 4,412,386,417 | 10,940,747,169 |

Equality-table expansion computes the high block with one product per source element and obtains the low block by word addition. Large blocks share one prepared extension multiplier. `eqTableStep_eq` proves the complete expansion equals both specification Boolean blocks; `eqTable_push` retains the protocol equality-weight recurrence. The [shared-equality phase counters](keccak-gkr-phases-shared-equality.json) retain byte identity. Beta batching uses 25.3% fewer instructions; total ratios are 14.93× active and 13.64× heavy Rust single-thread instructions.

| Phase | Active instructions | Heavy instructions |
| --- | ---: | ---: |
| Setup | 29,720,003 | 112,545,973 |
| RMFE | 232,030,569 | 821,812,605 |
| Products | 560,522,986 | 2,225,546,595 |
| Pack rounds | 2,409,043,268 | 6,129,165,702 |
| Position rounds | 530,650,229 | 530,713,068 |
| Beta batching | 168,149,042 | 168,172,249 |
| Openings | 403,283,201 | 807,012,148 |
| Total | 4,350,043,756 | 10,863,660,756 |

The ternary assignment tensor uses packed 32-bit cells for its sixteen-bit assignments. Loads and stores use one existing 32-bit ByteArray accessor. `getUDWord_eq_getUInt32LE`, `setUDWord_val` and `getUDWord_setUDWord` prove the complete storage operations; `mixedRow_refines` and `mixedEmbeddings_refines` prove preservation of the polynomial bits through every row and the complete tensor construction. The [compact-tensor phase counters](keccak-gkr-phases-dword-tensor.json) retain byte identity on both fixtures. Tensor instructions fall by 3.03%; total instruction ratios are 14.86× active and 13.55× heavy Rust.

| Phase | Active instructions | Heavy instructions |
| --- | ---: | ---: |
| Setup | 29,720,002 | 112,545,973 |
| RMFE | 232,029,205 | 821,814,260 |
| Products | 560,523,003 | 2,225,647,519 |
| Pack rounds | 2,390,278,087 | 6,054,057,998 |
| Position rounds | 530,650,211 | 530,713,561 |
| Beta batching | 168,149,036 | 168,170,809 |
| Openings | 403,283,284 | 807,011,927 |
| Total | 4,331,278,539 | 10,788,713,131 |

`Claim.toProtocol` interprets the native running claim in the verifier dimensions. `inputWeights_toField` proves that every one of the 4096 native input-opening weights equals the corresponding protocol committed-slot and slice weight, including the fourteen spare slots and both segment weights. Together with the output-word opening refinement and honest-transcript uniqueness, this supplies further boundary links for the native completeness proof; it does not discharge native product/tensor semantics, layer propagation or quadratic-opening message honesty.


The [rounds workload profile](keccak-gkr-phases-rounds-baseline.json) records 4,027,689,835 active and 10,433,431,785 heavy reduction instructions, with complete Rust byte conformance after each measured replay. Its nested pack counters separate map preparation (952,279,222 active; 952,544,951 heavy), ternary tensors (604,280,428; 2,413,796,675), coefficient generation (410,873,409; 1,956,893,343), and folds (82,524,634; 334,707,879). The profile retains the executable and source hashes and the loaded-host phase clocks; these are instruction diagnostics, not quiet-host wall-time claims.

## Counter provenance

The [process-counter audit](prover-counter-audit.md) traces these component captures to default-inherited `perf stat` FIFO intervals and confirms the complete-prover Keccak denominator with independent per-TID sums. The component harness compiles its dependencies with native CPU flags. Its active/heavy reduction fixtures are distinct from complete SET/Fibonacci proof intervals.

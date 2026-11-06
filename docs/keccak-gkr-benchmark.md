# Keccak GKR prover measurements

The experimental native reduction is byte-identical to pinned Rust on the active VM Keccak fixture (512 padded permutations) and a deterministic heavy fixture (2,048 nonzero permutations). The specification prover has a composed completeness theorem; the native prover’s refinement and resulting acceptance theorem are not established. The performance target for this implementation is within about 5× Rust's single-thread instructions.

The measured phase is the entire production `Keccak reduction`: segment/lane sampling, middle-state claim, twelve products and pack/position sumchecks, beta batching and transposition, then both terminal openings. Witness slicing and the externally supplied output claims are setup outside the counted phase. There are 1,263 transmitted scalars and 259 challenges for active Keccak, and 1,311 scalars and 285 challenges for heavy Keccak. The stream includes the caller's 25 output-lane claims; the reduction itself starts after those are bound.

| Fixture | Implementation | Threads | Median reduction seconds | Median user instructions | Median user cycles | Median peak RSS KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Active | Lean | 1 | 1.466756 | 7,608,598,134 | 4,053,514,162 | 220,036 |
| Active | Rust | 1 | 0.058153 | 291,409,843 | 220,864,347 | 12,416 |
| Active | Rust | 16 | 0.036342 | 313,441,112 | 411,225,719 | 12,416 |
| Heavy | Lean | 1 | 5.097329 | 18,423,973,725 | 18,087,487,184 | 250,732 |
| Heavy | Rust | 1 | 0.168285 | 796,304,018 | 667,077,965 | 20,880 |
| Heavy | Rust | 16 | 0.061018 | 833,055,402 | 968,231,040 | 26,560 |

Lean uses 26.11× and 23.14× the one-thread Rust instruction counts on active and heavy Keccak respectively. The instruction counts are 7.61 billion and 18.42 billion, compared with baseline phase totals of 37.58 billion and 138.46 billion. The 5× single-thread instruction target remains unmet. The wall-time ratios against Rust depend strongly on concurrent host load; these samples are loaded-host diagnostics, not a quiet-host release baseline.

Measurements use one warmup and three measured runs, interleaved by fixture and implementation under `/tmp/compstark-bench.lock`. Single-thread processes use CPU 5. `perf stat` is disabled during setup and controlled through FIFO acknowledgments immediately around the reduction; inherited `instructions:u` and `cycles:u` include Rust workers. Missing or multiplexed counters reject a run. Every measured Lean run checks all sliced witness layers, scalar bytes, batch claims, challenges and terminal openings; Rust output buffers are also compared byte for byte. Wall times come from each implementation's in-phase monotonic clock, not total subprocess elapsed time.

The host is an AMD Ryzen 7 3700X (8 physical cores). One-minute loads ranged from 6.83 to 7.71. Lean is 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, release); Rust is `rustc 1.99.1 (58cf8f9c3 2026-10-13)`, built with `-C target-cpu=native`, thin LTO and one codegen unit. Rust's pinned source revision is `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. The external harness compiles the original production modules without modifying their arithmetic or tracked sources. Tracing has no subscriber during these component runs.

The measured native modules are unchanged by the separate `Cofactor.lean` and `Completeness.lean` specification proofs, which are outside the measured executable’s imports.

[Raw runs and fingerprints](keccak-gkr-benchmark.json) retain every counter, load sample, output, toolchain, CPU description, native-source fingerprint, measured executable digest and fixture digest. These runs do not measure total allocated bytes. Peak RSS comes from `/usr/bin/time` around each complete diagnostic process, including setup, witness retention, file comparisons and the Rust layer replay, rather than exclusive phase allocations.

Reproduce the reference fixtures with `python3 tests/rust/generate-gkr.py /path/to/pinned/leanMultisig`, then run `python3 scripts/bench-gkr.py`. The script scopes its Lake build to 12 GiB and writes `.lake/gkr-benchmark.json`. Native compilation and fixture generation precede the benchmark lock. The reference executable stays under `.lake/`; the temporary source checkout can be deleted after generation.

Production phase counters are available through `python3 scripts/profile-gkr.py OUTPUT.json`. Each fixture runs once for each named phase, with full byte conformance checked after every run. The phase observer wraps the same monadic reduction as the pure `prove` entry point. `total` surrounds the complete reduction; the remaining marks partition setup, RMFE preparation, 47-coefficient products, pack rounds, position rounds, beta batching, and terminal openings. Counter enable/disable overhead is included in each measurement. [Baseline phase counters](keccak-gkr-phases-baseline.json) retain the source fingerprints and loaded-host samples.

[Bounds-refined phase counters](keccak-gkr-phases-bounds.json) use one fully checked run per phase and fixture. The RMFE mark includes construction of the retained table after the first four pack challenges.

| Phase | Active baseline | Active current | Heavy baseline | Heavy current |
| --- | ---: | ---: | ---: | ---: |
| Setup | 30,972,174 | 30,969,885 | 117,383,405 | 117,381,185 |
| RMFE | 8,332,153,367 | 232,421,692 | 17,358,886,073 | 822,129,240 |
| Products | 7,168,053,460 | 719,874,900 | 39,510,516,585 | 2,865,664,904 |
| Pack rounds | 19,124,542,959 | 5,265,302,662 | 77,606,652,743 | 12,802,128,889 |
| Position rounds | 2,163,348,049 | 708,624,807 | 2,163,677,625 | 708,658,982 |
| Beta batching | 225,156,042 | 224,964,069 | 225,147,836 | 225,001,457 |
| Openings | 521,814,869 | 409,824,659 | 1,410,836,976 | 813,780,353 |
| Total | 37,583,102,904 | 7,608,595,329 | 138,462,198,809 | 18,423,939,523 |


The native layer uses masked word carry-less products on binary RMFE embeddings, byte-grouped coefficient accumulation, and prepared extension maps for shared fold challenges. Its first four pack coordinates are reduced through a ternary tensor; the extension table is allocated after those coordinates bind. Position rounds materialize their four cubic coefficients once per row. Terminal bit openings use eight-by-eight word transposes and byte-selection tables. The kernel proofs cover the RMFE column evaluations, binary polynomial products, byte transposition, scalar maps, packed reads and writes, and complete packed folding; they do not establish complete native prover refinement.

The position-specific evaluation maps occupy 58,982,400 bytes per layer. The complete diagnostic process peaks near 215–245 MiB median RSS on these fixtures, including setup, retained witness layers, and conformance checks.

`foldPacked_toArray` proves that the actual shared-challenge packed fold equals the specification array fold at every width, including the empty result at width zero. `foldPacked_column_mle` transfers this equality to the protocol multilinear evaluation of every retained row-major column. These kernel refinements do not cover native message generation or transfer specification completeness to the native prover.

The [fold-refinement diagnostic](keccak-gkr-phases-fold.json) records one checked run per fixture for the total and pack marks with descending packed folding. The [word-kernel comparison](keccak-gkr-benchmark-word.json) retains the earlier repeated measurements.

Shared-challenge multiplication uses CompStark’s certified `Sumcheck.Prepared` maps. Preparation joins low/high nibble products into byte maps, and lookups use machine-size offsets. Position-weighted powers use one prepared challenge throughout their recurrence; `successiveWeights_eq` proves each entry equals `weight * s^i`.

The [word-kernel phase counters](keccak-gkr-phases-optimized.json) retain the measurements before shared-map preparation and power recurrence. The prepared-map change reduces repeated total instructions by 10.05% on active and 4.72% on heavy Keccak.


The tensor accumulator and position-map reads use erased bounds proofs with machine-size indices. `eqTable_get` proves every native Boolean equality-table entry is the protocol equality weight, and `eqTable_get_toField` transports it through the word-field isomorphism. The [prepared-map comparison](keccak-gkr-benchmark-prepared.json) retains the preceding repeated checkpoint. Removing the checked tensor accesses reduces repeated instructions by 5.03% on active and 8.04% on heavy Keccak.

# Keccak GKR prover measurements

The experimental native reduction is byte-identical to pinned Rust on the active VM Keccak fixture (512 padded permutations) and a deterministic heavy fixture (2,048 nonzero permutations). The specification prover has a composed completeness theorem; the native prover’s refinement and resulting acceptance theorem are not established. The performance target for this implementation is within about 5× Rust's single-thread instructions.

The measured phase is the entire production `Keccak reduction`: segment/lane sampling, middle-state claim, twelve products and pack/position sumchecks, beta batching and transposition, then both terminal openings. Witness slicing and the externally supplied output claims are setup outside the counted phase. There are 1,263 transmitted scalars and 259 challenges for active Keccak, and 1,311 scalars and 285 challenges for heavy Keccak. The stream includes the caller's 25 output-lane claims; the reduction itself starts after those are bound.

| Fixture | Implementation | Threads | Median reduction seconds | Median user instructions | Median user cycles | Median peak RSS KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Active | Lean | 1 | 1.663453 | 8,906,321,784 | 4,668,757,984 | 220,512 |
| Active | Rust | 1 | 0.057477 | 291,411,442 | 212,605,035 | 12,288 |
| Active | Rust | 16 | 0.046596 | 314,832,453 | 440,408,983 | 12,416 |
| Heavy | Lean | 1 | 5.960486 | 21,028,276,290 | 21,941,389,174 | 231,308 |
| Heavy | Rust | 1 | 0.162881 | 796,303,512 | 628,891,032 | 20,880 |
| Heavy | Rust | 16 | 0.072863 | 834,667,689 | 1,071,742,345 | 26,372 |

Lean uses 30.56× and 26.41× the one-thread Rust instruction counts on active and heavy Keccak respectively. The instruction counts are 8.91 billion and 21.03 billion, compared with baseline phase totals of 37.58 billion and 138.46 billion. The 5× single-thread instruction target remains unmet. The wall-time ratios against Rust depend strongly on concurrent host load; these samples are loaded-host diagnostics, not a quiet-host release baseline.

Measurements use one warmup and three measured runs, interleaved by fixture and implementation under `/tmp/compstark-bench.lock`. Single-thread processes use CPU 5. `perf stat` is disabled during setup and controlled through FIFO acknowledgments immediately around the reduction; inherited `instructions:u` and `cycles:u` include Rust workers. Missing or multiplexed counters reject a run. Every measured Lean run checks all sliced witness layers, scalar bytes, batch claims, challenges and terminal openings; Rust output buffers are also compared byte for byte. Wall times come from each implementation's in-phase monotonic clock, not total subprocess elapsed time.

The host is an AMD Ryzen 7 3700X (8 physical cores). One-minute loads ranged from 9.47 to 12.98. Lean is 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, release); Rust is `rustc 1.99.1 (58cf8f9c3 2026-10-13)`, built with `-C target-cpu=native`, thin LTO and one codegen unit. Rust's pinned source revision is `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. The external harness compiles the original production modules without modifying their arithmetic or tracked sources. Tracing has no subscriber during these component runs.

The measured native modules are unchanged by the separate `Cofactor.lean` and `Completeness.lean` specification proofs, which are outside the measured executable’s imports.

[Raw runs and fingerprints](keccak-gkr-benchmark.json) retain every counter, load sample, output, toolchain, CPU description, native-source fingerprint, measured executable digest and fixture digest. These runs do not measure total allocated bytes. Peak RSS comes from `/usr/bin/time` around each complete diagnostic process, including setup, witness retention, file comparisons and the Rust layer replay, rather than exclusive phase allocations.

Reproduce the reference fixtures with `python3 tests/rust/generate-gkr.py /path/to/pinned/leanMultisig`, then run `python3 scripts/bench-gkr.py`. The script scopes its Lake build to 12 GiB and writes `.lake/gkr-benchmark.json`. Native compilation and fixture generation precede the benchmark lock. The reference executable stays under `.lake/`; the temporary source checkout can be deleted after generation.

Production phase counters are available through `python3 scripts/profile-gkr.py OUTPUT.json`. Each fixture runs once for each named phase, with full byte conformance checked after every run. The phase observer wraps the same monadic reduction as the pure `prove` entry point. `total` surrounds the complete reduction; the remaining marks partition setup, RMFE preparation, 47-coefficient products, pack rounds, position rounds, beta batching, and terminal openings. Counter enable/disable overhead is included in each measurement. [Baseline phase counters](keccak-gkr-phases-baseline.json) retain the source fingerprints and loaded-host samples.

[Optimized phase counters](keccak-gkr-phases-optimized.json) use one fully checked run per phase and fixture. The RMFE mark includes construction of the retained table after the first four pack challenges.

| Phase | Active baseline | Active optimized | Heavy baseline | Heavy optimized |
| --- | ---: | ---: | ---: | ---: |
| Setup | 30,972,174 | 30,969,884 | 117,383,405 | 117,381,189 |
| RMFE | 8,332,153,367 | 232,403,379 | 17,358,886,073 | 822,093,626 |
| Products | 7,168,053,460 | 719,874,043 | 39,510,516,585 | 2,865,665,640 |
| Pack rounds | 19,124,542,959 | 6,562,767,607 | 77,606,652,743 | 15,406,551,049 |
| Position rounds | 2,163,348,049 | 708,517,403 | 2,163,677,625 | 708,579,714 |
| Beta batching | 225,156,042 | 224,960,149 | 225,147,836 | 224,971,947 |
| Openings | 521,814,869 | 409,817,885 | 1,410,836,976 | 813,742,870 |
| Total | 37,583,102,904 | 8,906,192,706 | 138,462,198,809 | 21,028,014,633 |


The native layer uses masked word carry-less products on binary RMFE embeddings, byte-grouped coefficient accumulation, and prepared extension maps for shared fold challenges. Its first four pack coordinates are reduced through a ternary tensor; the extension table is allocated after those coordinates bind. Position rounds materialize their four cubic coefficients once per row. Terminal bit openings use eight-by-eight word transposes and byte-selection tables. The kernel proofs cover the RMFE column evaluations, binary polynomial products, byte transposition, scalar maps, packed reads and writes, and complete packed folding; they do not establish complete native prover refinement.

The position-specific evaluation maps occupy 58,982,400 bytes per layer. The complete diagnostic process peaks near 215–226 MiB RSS on these fixtures, including setup, retained witness layers, and conformance checks.

`foldPacked_toArray` proves that the actual shared-challenge packed fold equals the specification array fold at every width, including the empty result at width zero. `foldPacked_column_mle` transfers this equality to the protocol multilinear evaluation of every retained row-major column. These kernel refinements do not cover native message generation or transfer specification completeness to the native prover.

A [fold-refinement diagnostic](keccak-gkr-phases-fold.json) records one checked run per fixture for the total and pack marks after replacing the packed fold loop with its proved descending recursion. Active uses 8,891,302,261 total instructions (30.51× the recorded single-thread Rust median), including 6,547,974,474 pack instructions; heavy uses 20,954,105,048 total instructions (26.31×), including 15,332,410,273 pack instructions. The repeated comparison table above remains the preceding performance checkpoint; these single runs are not replacement medians.

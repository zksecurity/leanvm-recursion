# Keccak GKR prover measurements

The experimental native reduction is byte-identical to pinned Rust on the active VM Keccak fixture (512 padded permutations) and a deterministic heavy fixture (2,048 nonzero permutations). The specification prover has a composed completeness theorem; the native prover’s refinement and resulting acceptance theorem are not established. The implementation also falls outside the survey's proposed 2× performance target.

The measured phase is the entire production `Keccak reduction`: segment/lane sampling, middle-state claim, twelve products and pack/position sumchecks, beta batching and transposition, then both terminal openings. Witness slicing and the externally supplied output claims are setup outside the counted phase. There are 1,263 transmitted scalars and 259 challenges for active Keccak, and 1,311 scalars and 285 challenges for heavy Keccak. The stream includes the caller's 25 output-lane claims; the reduction itself starts after those are bound.

| Fixture | Implementation | Threads | Median reduction seconds | Median user instructions | Median user cycles | Median peak RSS KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Active | Lean | 1 | 22.742011 | 37,583,282,697 | 17,775,773,809 | 80,432 |
| Active | Rust | 1 | 0.252554 | 291,409,968 | 230,619,576 | 12,032 |
| Active | Rust | 16 | 2.848232 | 335,424,226 | 841,940,224 | 13,696 |
| Heavy | Lean | 1 | 105.511859 | 138,462,431,861 | 77,480,290,827 | 116,496 |
| Heavy | Rust | 1 | 0.319258 | 796,303,973 | 551,944,884 | 20,880 |
| Heavy | Rust | 16 | 2.211403 | 955,045,569 | 3,069,775,648 | 26,588 |

Lean uses 128.97× and 173.88× the one-thread Rust instruction counts on active and heavy Keccak respectively. The wall-time ratios are 90.05×/330.49× against one-thread Rust and 7.98×/47.71× against sixteen-thread Rust. These are loaded-host diagnostics, not a quiet-host release baseline. Sixteen Rust threads exceed this machine's physical core count and compete with other tasks; their wall times do not demonstrate single-thread superiority on a quiet host.

Measurements use one warmup and three measured runs, interleaved by fixture and implementation under `/tmp/compstark-bench.lock`. Single-thread processes use CPU 5. `perf stat` is disabled during setup and controlled through FIFO acknowledgments immediately around the reduction; inherited `instructions:u` and `cycles:u` include Rust workers. Missing or multiplexed counters reject a run. Every measured Lean run checks all sliced witness layers, scalar bytes, batch claims, challenges and terminal openings; Rust output buffers are also compared byte for byte. Wall times come from each implementation's in-phase monotonic clock, not total subprocess elapsed time.

The host is an AMD Ryzen 7 3700X (8 physical cores). One-minute loads ranged from 29.50 to 93.46. Lean is 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, release); Rust is `rustc 1.99.1 (58cf8f9c3 2026-10-13)`, built with `-C target-cpu=native`, thin LTO and one codegen unit. Rust's pinned source revision is `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. The external harness compiles the original production modules without modifying their arithmetic or tracked sources. Tracing has no subscriber during these component runs.

The measured native modules are unchanged by the separate `Cofactor.lean` and `Completeness.lean` specification proofs, which are outside the measured executable’s imports.

[Raw runs and fingerprints](keccak-gkr-benchmark.json) retain every counter, load sample, output, toolchain, CPU description, native-source fingerprint, measured executable digest and fixture digest. These runs do not measure total allocated bytes. Peak RSS comes from `/usr/bin/time` around each complete diagnostic process, including setup, witness retention, file comparisons and the Rust layer replay, rather than exclusive phase allocations.

Reproduce the reference fixtures with `python3 tests/rust/generate-gkr.py /path/to/pinned/leanMultisig`, then run `python3 scripts/bench-gkr.py`. The script scopes its Lake build to 12 GiB and writes `.lake/gkr-benchmark.json`. Native compilation and fixture generation precede the benchmark lock. The reference executable stays under `.lake/`; the temporary source checkout can be deleted after generation.

Production phase counters are available through `python3 scripts/profile-gkr.py OUTPUT.json`. Each fixture runs once for each named phase, with full byte conformance checked after every run. The phase observer wraps the same monadic reduction as the pure `prove` entry point. `total` surrounds the complete reduction; the remaining marks partition setup, RMFE preparation, 47-coefficient products, pack rounds, position rounds, beta batching, and terminal openings. Counter enable/disable overhead is included in each measurement. [Baseline phase counters](keccak-gkr-phases-baseline.json) retain the source fingerprints and loaded-host samples.

| Phase | Active instructions | Heavy instructions |
| --- | ---: | ---: |
| Setup | 30,972,174 | 117,383,405 |
| RMFE | 8,332,153,367 | 17,358,886,073 |
| Products | 7,168,053,460 | 39,510,516,585 |
| Pack rounds | 19,124,542,959 | 77,606,652,743 |
| Position rounds | 2,163,348,049 | 2,163,677,625 |
| Beta batching | 225,156,042 | 225,147,836 |
| Openings | 521,814,869 | 1,410,836,976 |
| Total | 37,583,102,904 | 138,462,198,809 |

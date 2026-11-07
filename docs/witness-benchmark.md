# Witness-generation diagnostic, 2026-11-06

These measurements compare the Lean **interpreter** with native pinned Rust. They establish interpreter phase costs for the correctness reference and do not establish the native performance gate or SOTA speed. This measurement used prebuilt Lean dependency artifacts without a native dependency build. The [compiled native comparison](witness-native-benchmark.md) measures the corresponding `lake exe` workload.

The host is an AMD Ryzen 7 3700X with 8 cores and 16 threads. Lean is 4.35.0; Rust is 1.99.1, native CPU release mode with thin LTO and one codegen unit, at leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Serial processes are pinned to CPU 5; Rust's 16-worker processes use the host. Tracing is disabled. The shared `/tmp/compstark-bench.lock` serializes cooperating benchmarks. Other builds kept the host loaded, with recorded one-minute loads from about 9.8 to 25.0; these samples must not ratchet a quiet-host baseline.

The table gives medians of three measured interleaved rounds after one discarded round. Each process loads its fixed bytecode and public input before enabling counters. Perf FIFO boundaries isolate execution or witness construction; startup, compilation, fixture serialization, comparisons and Lean's separate arithmetization certification are excluded. Instruction and cycle counters are user-only and every sample reports 100% counter running time. Rust execution includes its concurrent Keccak witness pipeline; witness construction includes physical stacking and packed Keccak construction. Lean's build phase constructs the logical rows, physical pieces and packed stack. The two implementations have different setup policies: Lean builds its bounded 65,536-entry address index eagerly; Rust grows its index on demand.

| Fixture / phase | Lean interpreter, 1 worker | Rust, 1 worker | Rust, 16 workers | Lean instructions | Rust instructions, 1 / 16 |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET execute | 4,032.178 ms | 0.305 ms | 0.994 ms | 41,106,001,609 | 589,797 / 675,929 |
| SET build | 1,099.838 ms | 3.759 ms | 8.521 ms | 10,079,341,579 | 7,363,172 / 11,481,266 |
| Fibonacci execute | 12,854.922 ms | 0.485 ms | 2.414 ms | 112,772,660,741 | 937,166 / 1,023,244 |
| Fibonacci build | 3,937.298 ms | 3.849 ms | 11.755 ms | 36,849,105,575 | 7,949,494 / 17,244,739 |

SET executes one instruction and commits 311,296 K words. Fibonacci executes 1,035 instructions and commits 327,680 K words. Both have stack log-size 19, with 38 and 40 live lanes respectively. The active Keccak fixture executes 15 instructions and commits 311,296 words. All binary dumps match between Rust's one- and sixteen-worker settings, and Lean compares them exactly in `lake test`.

The interpreter/Rust-one-worker wall ratios are approximately 13,201× / 293× for SET execute/build and 26,483× / 1,023× for Fibonacci. These ratios include interpreter overhead and the pinned generic field arithmetic, so they cannot predict a native implementation using the separate optimized kernels. A native comparison, phase memory/allocation accounting and a competitive performance gate remain outstanding. The checked-success certificate also does not provide a total completeness theorem for every honest execution.

[Raw samples](../bench/witness-2026-11-06.json) retain every phase's wall time, counter values, worker count and before/after load triplet. To reproduce, generate the pinned Rust reference and run `systemd-run --user --scope -p MemoryMax=12G -- lake env python3 scripts/bench-witness.py` after `lake test`. The script refuses missing or multiplexed counters and verifies regenerated Rust dumps against the fixture manifest.

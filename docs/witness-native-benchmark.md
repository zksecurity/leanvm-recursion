# Native witness-generation comparison, 2026-11-06

The compiled Lean reference exactly reproduces the pinned Rust memory and committed stack for Fibonacci N=1,000 and N=50,000. Its instruction counts are substantially higher than Rust's; these measurements do not pass a competitive performance gate. The implementation uses the pinned specification field and Keccak carriers and array storage, without the separate optimized kernels.

The table gives medians of three measured interleaved rounds after one discarded round. Times are the actual execution and witness-construction spans, in milliseconds. Instruction counts cover those same phases and exclude startup, input decoding, compilation, serialization, byte comparisons and the separate `SatisfiedBy` certification pass.

| Workload / phase | Lean native, 1 worker | Rust, 1 worker | Rust, 16 workers | Lean instructions | Rust instructions, 1 worker | Rust instructions, 16 workers |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Fibonacci 1,000 execute | 823.478 ms | 0.517 ms | 1.357 ms | 5,919,988,825 | 936,797 | 1,022,705 |
| Fibonacci 1,000 build | 261.543 ms | 5.086 ms | 17.750 ms | 1,888,865,359 | 7,950,670 | 18,096,246 |
| Fibonacci 50,000 execute | 54,495.798 ms | 4.534 ms | 5.380 ms | 388,347,225,971 | 17,316,813 | 17,402,386 |
| Fibonacci 50,000 build | 19,243.596 ms | 12.299 ms | 45.240 ms | 150,753,324,372 | 30,284,355 | 52,983,911 |

Against single-worker Rust, the instruction ratios are 6,319× / 238× for Fibonacci 1,000 execute/build and 22,426× / 4,978× for Fibonacci 50,000. Corresponding loaded-host wall ratios are 1,592× / 51× and 12,019× / 1,565×. The two implementations use different setup policies: Lean eagerly builds a bounded 65,536-entry address index, while Rust grows its index on demand. These are measurements of the complete reference phases, including that setup cost.

![Native instruction ratios against single-worker Rust](witness-native-instructions.svg)

Fibonacci 1,000 executes 1,035 instructions and commits 327,680 K words at stack log-size 19 with 40 live lanes. Fibonacci 50,000 executes 51,016 instructions and commits 1,310,720 K words at stack log-size 21 with 40 live lanes. Both use memory log-size 16. The larger workload provides fifty loop blocks and a near-minute native execution phase within the reference's fixed memory budget; it is the largest workload measured here. This is not an XMSS-1400 measurement. The fixed-bytecode interface supports allocation advice, not additional private witness streams or nondeterministic compiler hints.

The host is an AMD Ryzen 7 3700X with 8 physical cores and 16 hardware threads. Lean is 4.35.0, built with the default Lake native toolchain; Rust is 1.99.1, native-CPU release mode with thin LTO and one codegen unit. Rust sources are pinned to leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Serial runs are pinned to CPU 5; Rust's 16-worker runs use the host. `LEAN_NUM_THREADS=1` fixes the Lean worker count. Recorded one-minute load averages range from 8.78 to 19.35. Concurrent builds remained active, so wall times describe a loaded host. Every accepted sample has 100% counter running time; unavailable or multiplexed counters abort the measurement.

`scripts/bench-witness.py` builds `witnessBench` before measurement, then invokes the compiled program with `lake exe witnessBench`. Synchronized perf control/acknowledgment FIFOs isolate the counted phases. Rust's `execute_with` inside `keccak::while_executing` is the production `Execute program` work; `Program::build` is the production `Build witness` work. Tracing is disabled for both. The shared `/tmp/compstark-bench.lock` serializes cooperating benchmark jobs. Lean and Lake run under a 12 GiB systemd memory cap. Native dependency objects are built in this worktree's independent dependency copy.

The read-only Rust diagnostic compiles the original VM and arithmetic modules and uses the original guest compiler solely to export fixed bytecode and allocation advice. All Rust dump files match between one and sixteen workers. Every native Lean invocation compares its entire final memory and committed stack byte-for-byte with those dumps after disabling counters. The small SET, Fibonacci and active-Keccak fixtures retain their full regression comparisons in `lake test`.

Reproduce with `python3 tests/rust/generate-witness.py /path/to/read-only/pinned/leanMultisig`, then `systemd-run --user --scope -p MemoryMax=12G -- lake env python3 scripts/bench-witness.py`. The larger dumps are regenerated under `.lake/witness-workloads/`; their [input and output manifest](../bench/witness-native-2026-11-06-inputs.json) records their exact sizes and SHA-256 digests. The [48 raw samples](../bench/witness-native-2026-11-06.json) include warmups, instruction/cycle counts, phase times, worker counts and before/after load triplets. `elapsed_ns` is the entire subprocess duration, including work outside the counted phase; use the phase-specific `execute_ns` or `build_ns` in `output` for the table above.

Universal honest-run completeness remains unproved. Successful `generate` returns a kernel-checked `SatisfiedBy` certificate, and `MemoryModel.lean` proves assignment preservation for the memory primitives and a pending-edge invariant for propagation. The instruction and bus-count invariants needed to derive `SatisfiedBy` from every halted `execute` result within the caps are not established. Byte identity and memory preservation lemmas do not supply that missing theorem.

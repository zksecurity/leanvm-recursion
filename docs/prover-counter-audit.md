# Native prover counter audit

At LeanVM `d218d08b3b0a2e33e635e6476a69b6726497de99`, the complete Rust SET PCS interval is 502.253M user instructions, including 235.418M for grinding. No Rust worker instructions are missing. The standalone twenty-bit grinding denominator is 197.269M at one worker with fully native dependencies. The quoted 771.278M / 6,213-instructions-per-candidate denominator does not establish that configuration, so its 1.26× Lean/native ratio is unsupported.

The [raw audit](prover-counter-audit.json) records all eighteen complete-proof runs, six component runs, executable and measurement-source hashes, dependency pins, toolchain, CPU, instrumented Rust diffs, nonces, every live TID and phase counters. Prover algorithms, Lean definitions, proofs, fixture bytes and performance-gate baselines are unchanged.

## Capture provenance and thread coverage

All production references use leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Its [`parallel` pool](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/parallel/src/lib.rs) executes worker zero on the caller. [`LEANVM_NUM_THREADS=1`](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/parallel/src/topology.rs) means strictly sequential, without background pool workers. This revision does not use Rayon for these kernels. The audit sets both `LEANVM_NUM_THREADS=1` and `RAYON_NUM_THREADS=1`; only the former controls this pool.

| Capture family | Measurement source and boundaries | Thread accounting / native build |
| --- | --- | --- |
| `pcs-native-production.json` | `scripts/profile-pcs.py`; 120 replays, ten selected PCS labels × two engines × two fixtures × three repetitions; acknowledged FIFO enable/disable around production tracing spans | `perf stat --delay=-1 --control=fifo:… -e instructions:u,cycles:u`; default inheritance, no `--no-inherit`; explicit `LEANVM_NUM_THREADS=1`. `generate-prover.py` compiles the driver and all dependencies with native CPU flags. |
| `prover-clmul.json` | `scripts/profile-clmul.py`; all phase marks in each complete proof, three repetitions per engine/fixture | `scripts/perf-gate`'s inherited counters, installed before exec and always enabled; interval differences, explicit one worker. Full-native Cargo dependencies. |
| `bench/bus-*.json` component comparisons | `scripts/bench-bus.py`; `Prove bus`, GKR and `Prove constraints` intervals; `generate-bus.py` compiles original modules | Default-inherited `perf stat` FIFO control; explicit one or sixteen Rust workers as recorded; full-native Cargo build. `scripts/profile-bus.py`'s detailed kernel captures are Lean-only, not additional Rust denominators. |
| `keccak-gkr-benchmark*.json`, `gkr-shared-{main-active,active}.json` | `scripts/bench-gkr.py`; active/heavy complete reduction, one warmup and three measured runs | Default-inherited `perf stat` FIFO control; explicit worker count; `generate-gkr.py` applies native CPU flags to all dependencies. Active/heavy fixtures are distinct from complete SET/Fibonacci intervals. |
| `keccak-gkr-phases-*.json` | `scripts/profile-gkr.py`; selected eager Lean phase replays | Lean-only; Rust ratios borrow the corresponding complete component reduction denominator, not a Rust subfunction count. Default-inherited `perf stat`. |
| `gkr-packed-native-phases.json` | Extracted one-worker Rust runs from `prover-ntt-followup-phases.json`; recorded binary SHA `581ef799…` | Inherited complete-process counters plus independent live-TID checks in `scripts/profile-ntt.py`; full native dependencies. |
| `commitment-performance.json` | Lean program setup via the gate; Lean PCS before/after replays; published Rust PCS medians borrowed from `pcs-native-production.json` | No independent Rust setup measurement in this file. Its Rust phase denominators have the first row's provenance. |
| `prover-ntt-followup-phases.json` and complete commitment phases | `scripts/profile-ntt.py`; initial/extension commitment and the other complete-proof labels | Counters installed before exec with inheritance; independent non-inherited instructions and task clocks on each live TID. Commitment intervals reject new threads or >0.1% disagreement. Full-native Cargo build. |
| `program-image-performance.json`, setup in `keccak-performance.json` | `scripts/perf-gate` acknowledged `commit-setup` intervals; `tests/rust/build-commit-setup.py` | Inherited before-exec counters; explicit one Rust worker; Cargo dependencies compiled with native flags. Program-image preparation/read/hash are separate from PCS. |
| `gkr-{main,closure,packed,shared}*functions.json`, `rounds-*functions.json` | `scripts/profile-round-functions.py` plus `scripts/round-functions-gdb.py`; GDB entry/return breakpoints, inclusive callees | Counter attaches to the entering TID with **no inherit**. These are thread-specific function attributions. The pinned one-worker Rust pool stays on its caller; arbitrary multithreaded calls are not covered by this method. Inclusive rows overlap. |
| PCS/commitment Callgrind function captures, including `prover-ntt-{functions-before,followup-functions}.json` | `scripts/profile-pcs-functions.py` / `scripts/profile-commit-functions.py`; instrumentation toggled at acknowledged phase marks | Callgrind `Ir`, default combined-thread collection (`--separate-threads` is absent). No `perf_event_open` inheritance issue; these simulated instruction references are distinct from hardware phase counts. |
| CompStark `docs/keccak-performance.json`, standalone kernels | `tests/rust/keccak-merkle.rs`, `scripts/check-keccak-merkle-reference`, `scripts/bench-keccak-merkle` and gate-style intervals | At captured CompStark `8fecf317`, the builder does not enforce Cargo native flags; the benchmark's hardware-count pass does not enforce `LEANVM_NUM_THREADS`, although its wall-time pass does. The twenty-bit record lacks binary/flag/environment fingerprints. Other recorded component counts agree with the audited native rebuild; they cannot identify the twenty-bit binary's configuration. |

Default `perf stat` inheritance includes child threads. It is not a calling-thread-only counter. The GDB function profiler is the thread-only exception; its counts must not be presented as inclusive whole-process measurements for a parallel invocation.

## Counter cross-check

The audit uses `scripts/perf-gate`'s `instructions:u` and `cycles:u` descriptors: `disabled`, `inherit`, `exclude_kernel`, `exclude_hv`, `enable_on_exec`, opened while the forked child waits before exec. They stay enabled throughout execution. Acknowledged phase marks take differences; nested repeated labels count only their outermost interval. Every boundary also reads independent non-inherited instruction counters and task clocks on **every** live `/proc/PID/task` TID.

A separate control creates a worker after inheritance is enabled but before the phase starts, then performs the work on that already-existing worker while the caller waits. The inherited counter reads 334,458,121; the main TID contributes 36,919 and the worker contributes 334,421,202. Their sum agrees exactly. This checks the pool-worker scenario directly.

Each of the twelve native Rust proof runs has exactly one TID. Lean has its runtime/service threads as well as its caller; all are counted. No measured proof interval creates a new TID, and every inherited instruction difference equals its independent per-TID sum exactly. All complete Rust proofs are accepted and match every committed fixture; all six Lean proofs match Rust bytes and pass the certified verifier. The separate `lake test` run passes, including the axiom audit and unchanged performance gate.

## Current complete-proof comparison

Median millions of user instructions from three repetitions, CPU 5, one requested worker. Common Rust rows use the clean native source. Only OOD and grinding use an instrumentation-only source export with tracing spans around the exact `send_ood` and `ps.grind` calls and nonce diagnostics; its unified diff is in the raw record. The instrumented PCS parent differs from the clean control by less than 0.02%. Its extra marks affect the small nested-fold intervals, so they are not used for the other table rows. No arithmetic or search code changes.

PCS includes all its child rows; do not add parent and children. Initial commitment, bus, tables and Keccak precede PCS. Witness execution, transcript seeding, conformance checks and verification lie outside these intervals. The terminal level includes its internal authentication/induction work, consistently with the original production labels.

| Phase | SET Lean M | SET native Rust M | Lean/Rust | Fibonacci Lean M | Fibonacci native Rust M | Lean/Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 684.246 | 155.400 | 4.40× | 684.698 | 155.465 | 4.40× |
| Bus | 677.111 | 80.956 | 8.36× | 748.626 | 94.156 | 7.95× |
| Table constraints | 40.446 | 5.482 | 7.38× | 58.345 | 8.230 | 7.09× |
| Keccak GKR | 1,059.895 | 217.592 | 4.87× | 1,059.712 | 217.817 | 4.87× |
| PCS opening, inclusive | 2,826.819 | 502.253 | 5.63× | 3,042.869 | 532.047 | 5.72× |
| Ring switching | 2.467 | 0.851 | 2.90× | 2.467 | 0.850 | 2.90× |
| Basis | 720.684 | 88.819 | 8.11× | 752.868 | 88.670 | 8.49× |
| Initial lanes | 236.508 | 12.520 | 18.89× | 238.269 | 12.320 | 19.34× |
| Extension commitments | 390.674 | 101.024 | 3.87× | 390.695 | 101.024 | 3.87× |
| Out-of-domain | 5.767 | 1.036 | 5.57× | 5.733 | 1.036 | 5.53× |
| Grinding | 1,151.759 | 235.418 | 4.89× | 1,332.873 | 264.270 | 5.04× |
| Authentication | 26.679 | 50.615 | 0.53× | 26.737 | 52.054 | 0.51× |
| Induction | 239.807 | 5.362 | 44.72× | 241.677 | 5.329 | 45.35× |
| Introductions | 18.367 | 1.090 | 16.84× | 18.341 | 1.090 | 16.83× |
| Later scalar rounds | 14.802 | 1.149 | 12.88× | 13.904 | 1.149 | 12.10× |
| Terminal level | 3.712 | 3.306 | 1.12× | 3.709 | 3.197 | 1.16× |

## Reconciliation with the archived denominators

This table compares hardware instructions at matching original phase boundaries. PCS-child rows use `pcs-native-production.json`; bus, table and Keccak rows use `prover-clmul.json`, which exposes those complete-proof spans. The small differences reflect distinct observer/boundary instrumentation and normal variation, not missing hundreds of millions of worker instructions. Historical Lean/Rust ratios remain measurements of their stated Lean revisions; the table above is the current comparison. Raw historical captures are preserved.

| Phase / archived source | SET archived Rust M | SET audited Rust M | Change | Fibonacci archived Rust M | Fibonacci audited Rust M | Change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Bus / CLMUL | 80.969 | 80.956 | -0.017% | 94.161 | 94.156 | -0.005% |
| Tables / CLMUL | 5.491 | 5.482 | -0.180% | 8.227 | 8.230 | +0.042% |
| Keccak / CLMUL | 217.682 | 217.592 | -0.041% | 217.791 | 217.817 | +0.012% |
| PCS opening, inclusive / PCS | 502.062 | 502.253 | +0.038% | 531.877 | 532.047 | +0.032% |
| Ring switching / PCS | 0.850 | 0.851 | +0.156% | 0.849 | 0.850 | +0.097% |
| Basis / PCS | 88.816 | 88.819 | +0.003% | 88.672 | 88.670 | -0.002% |
| Initial lanes / PCS | 12.506 | 12.520 | +0.111% | 12.307 | 12.320 | +0.111% |
| Extension commitments / PCS | 101.019 | 101.024 | +0.005% | 101.019 | 101.024 | +0.005% |
| Authentication / PCS | 50.610 | 50.615 | +0.011% | 52.050 | 52.054 | +0.007% |
| Induction / PCS | 5.354 | 5.362 | +0.155% | 5.332 | 5.329 | -0.059% |
| Introductions / PCS | 1.086 | 1.090 | +0.361% | 1.086 | 1.090 | +0.302% |
| Later scalar rounds / PCS | 1.136 | 1.149 | +1.138% | 1.136 | 1.149 | +1.084% |
| Terminal level / PCS | 3.304 | 3.306 | +0.061% | 3.194 | 3.197 | +0.090% |

## Standalone grinding denominator

`primitives::hash::Backend` is selected with compile-time `target_feature` conditions. `FiatShamirState::grind_pow` uses `BATCH = 2 * primitives::hash::LANES` at thirteen or more work bits and calls `keccak_f_many`. Applying `-C target-cpu=native` only to the final wrapper cannot change a dependency's compiled backend. A probe linked to the same dependency artifacts reports one lane for portable dependencies and four lanes for the fully native build on the Ryzen 7 3700X.

Both audited standalone builds use the same original crates and unchanged harness, explicitly one Rust worker, and the same inherited before-exec counter protocol. Both assert nonce **124138** and next challenge `[5366933390071687144, 3650987668691482591, 2331228947711704332]`. The table divides the entire interval, including binding and batch-tail work, by 124139 candidates.

| Standalone Rust dependency build | Hash lanes | Search M instructions | Instructions/candidate |
| --- | ---: | ---: | ---: |
| Portable dependencies, native wrapper | 1 | 805.814 | 6,491.2 |
| Native dependencies and wrapper | 4 | 197.269 | 1,589.1 |

The recorded CompStark Lean twenty-bit count is 973.111M, or 7,838.9 instructions per candidate. Against the audited native denominator it is **4.93×**, rather than 1.26×. This uses the recorded Lean count, not a new standalone Lean timing. The complete-proof table above remeasures both engines.

The portable rebuild takes 4.08× the native instructions. Its 805.814M does not exactly reproduce the archived 771.278M. That old record has no binary hash or enforced build/worker environment, so attributing its exact value solely to portable compilation would exceed the evidence. The captured tooling has two concrete defects: dependency flags depend on ambient `RUSTFLAGS`, and the gate-style counter pass depends on ambient `LEANVM_NUM_THREADS`. The [shared reference builder and benchmark](https://github.com/zksecurity/CompStark/blob/1643e1b9e7d96dfcda6fd5ddf2893975a32d3d74/scripts/check-keccak-merkle-reference) enforce both values; the benchmark also records executable hashes. No Lean library implementation changes are involved.

The audit also replays the standalone Merkle/duplex/eight-bit phases with both builds. Fully native medians are 32.077253M for commit, 12.474174M for opening, 47.820308M for duplex, and 357,761 for eight-bit grinding. These agree with the published component denominators; only the twenty-bit denominator needs numerical replacement. Scalar permutation counts also agree.

The complete SET nonces are 23725, 65003 and 59398 at seventeen bits, totaling 148129 candidates through the successful nonces. Fibonacci uses 128250, 28170 and 9862, totaling 166285. Their measured native grinding costs are about 1,589.3 and 1,589.3 instructions per candidate. This reconciles the standalone native search with the PCS parents. The equal nonce guarantees the same successful search prefix, while vector batches and Lean's ordered chunks still execute their own tail candidates.

## Reproduction

Build `proverStages` under `systemd-run --user --scope -p MemoryMax=12G -- lake build proverStages`. Check out the pinned Rust revision without tracked changes, then run `systemd-run --user --scope -p MemoryMax=12G -- python3 scripts/audit-prover-counters.py /path/to/pinned/leanMultisig docs/prover-counter-audit.json`. The script builds clean native and instrumentation-only native complete drivers, records three matched repetitions, and rebuilds portable/native standalone references. Temporary source exports and executables are deleted automatically. Hardware counters must be available; unavailable or multiplexed events fail the run.

The source checkout stays unchanged. Instrumentation diffs, executable hashes and complete outputs belong to the capture; historical JSON and instruction ceilings are not rewritten to manufacture agreement. Shared-host clocks remain diagnostics, not quiet-host latency measurements.

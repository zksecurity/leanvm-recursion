# Production NTT commitments and worker scaling

The reference is leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`, compiled with `-C target-cpu=native` on the Ryzen 7 3700X. Lean uses CompPoly `14330de` and CompStark `264f7c84`. Every measured configuration generates the complete SET or Fibonacci proof, checks exact native-Rust bytes, and passes the certified Lean byte verifier. The [original function map](prover-ntt-functions-before.json) and [original complete phase records](prover-clmul.json) retain the pre-port baseline.

## Retained ownership and the regression gate

Workers return flat temporary hash buffers. The consumer allocates the retained codeword, Merkle payloads, cached digests, and tree nodes, so later WHIR phases reclaim retained objects on their allocating thread. The transform row sink hashes each completed cache window before the worker returns it. `NttCommit.commit_eq` proves the complete encoded buffer and retained tree equal the scalar encoder and ordinary tree specification.

The three-run gate records SET introductions at **18.366M**, below the original **24.349M** ceiling, and Fibonacci at **18.347M**, below **22.262M**. Both retain a 0.5% tolerance. Baseline updates take the lower instruction ceiling and tolerance independently from local and published main; tolerated measurement noise preserves the existing ceiling. `lake test` runs the baseline-policy regressions as well as the actual gate. No entry or tolerance is raised.

## Execution schedule

The worker count is explicit in commitment and opening APIs. One worker uses the fused serial encoder. Larger pools use gathered radix-four far sweeps and contiguous deep windows with the native plan's 2^17/2^18-word budgets, a 2^12-row parallel threshold, and a 2^8-row minimum sub-block. Small high-rate sub-blocks share a cache-sized task. Every worker completes its transform and flat leaf-hash sink together. The consumer joins codeword windows and constructs the retained tree. `fromBytes_workers_eq` and `openM_workers_eq` preserve the complete certified single-worker result, errors, and markers for every pool size.

CompPoly's production-shaped A/B screen at eight workers reports ratio 1.346, `slower`, with no mismatches or `SUSPECT` flags and more than 10% harness drift. It does not establish a throughput improvement and does not select a universal compiler replacement for the fused serial traversal. The measurements below report the parallel path directly.

## Per-function native Rust comparison

The [accepted function records](prover-ntt-followup-functions.json) contain inclusive Callgrind counts, final dependency pins, and binary hashes. Both complete proofs pass their conformance checks. Counts within one call tree overlap and must not be added. Recursive Callgrind contexts are retained in the raw data; the table uses canonical entry contexts. Rust's encoding entry includes its row sink, so transform-only comparisons use `run_layers`. Merkle leaf hashing compares `Tree.leaf` with `LeafHasher::hash`.

| Operation | Lean function | Native Rust function | Lean M | Rust M | Lean / Rust |
| --- | --- | --- | ---: | ---: | ---: |
| Initial commitment | `Commitment.fromBytes` | `prover_reference::pcs::commit` | 684.279 | 157.171 | 4.35× |
| Initial transform layers | `Scalar.forwardFused` | `<pcs::ntt::twiddles::AdditiveNttF64>::run_layers` | 117.813 | 44.630 | 2.64× |
| Initial leaf hashing and retained leaf construction | `Tree.leaf` | `<pcs::merkle::LeafHasher>::hash` | 392.505 | 79.375 | 4.94× |
| First extension commitment | `commitExtensionScheduled` | `pcs::whir::ligero_commit_ext` | 266.581 | 76.312 | 3.49× |
| First extension transform layers | `Scalar.forwardFused` | `<pcs::ntt::twiddles::AdditiveNttF64>::run_layers` | 31.318 | 17.867 | 1.75× |
| First extension leaf hashing and retained leaf construction | `Tree.leaf` | `<pcs::merkle::LeafHasher>::hash` | 148.371 | 38.566 | 3.85× |
| Second extension commitment | `commitExtensionScheduled` | `pcs::whir::ligero_commit_ext` | 124.137 | 34.116 | 3.64× |
| Second extension transform layers | `Scalar.forwardFused` | `<pcs::ntt::twiddles::AdditiveNttF64>::run_layers` | 9.057 | 5.168 | 1.75× |
| Second extension leaf hashing and retained leaf construction | `Tree.leaf` | `<pcs::merkle::LeafHasher>::hash` | 74.206 | 19.283 | 3.85× |

The two extension commitment entries sum to approximately 390.719M Lean versus 110.428M Rust Callgrind instructions (3.54×). Callgrind and hardware counters are separate measurements; the phase ratios below use hardware counts for both engines. Initial lane tiling is 29.492M Lean instructions; Rust's 13.305M first gathered pass includes butterflies, so those entries do not measure equal work.

## Per-phase comparison at one worker

The [phase and thread records](prover-ntt-followup-phases.json) contain three alternating complete proofs per engine, fixture and worker count: 48 accepted proofs. Instruction entries are medians of all three runs. Wall entries are the smallest internally timed interval, excluding FIFO acknowledgments. PCS includes its child phases and must not be added to them. Changes in Basis, lanes and GKR also include merged main's work.

### SET

| Phase | Lean M | Native Rust M | Lean / Rust | Lean best ms | Rust best ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 684.262 | 155.400 | 4.40× | 162.59 | 24.00 |
| Bus | 717.268 | 80.956 | 8.86× | 238.77 | 21.74 |
| Table sumcheck | 40.745 | 5.497 | 7.41× | 5.15 | 1.01 |
| Keccak GKR | 2,503.222 | 217.657 | 11.50× | 986.85 | 34.30 |
| PCS opening, inclusive | 4,317.334 | 502.252 | 8.60× | 612.56 | 90.69 |
| Ring switching | 2.469 | 0.850 | 2.90× | 0.42 | 2.88 |
| Basis | 720.720 | 88.819 | 8.11× | 90.51 | 17.70 |
| Initial lanes | 236.541 | 12.520 | 18.89× | 44.41 | 2.54 |
| Extension commitments, summed | 390.662 | 101.024 | 3.87× | 54.68 | 16.69 |
| Authentication | 26.955 | 50.614 | 0.53× | 3.85 | 7.88 |
| Induction | 239.777 | 5.362 | 44.72× | 29.64 | 0.83 |
| Introductions | 18.367 | 1.090 | 16.86× | 3.58 | 0.18 |
| Later scalar rounds | 14.808 | 1.150 | 12.88× | 1.86 | 0.20 |
| Terminal level | 3.776 | 3.307 | 1.14× | 0.58 | 0.47 |

### FIBONACCI

| Phase | Lean M | Native Rust M | Lean / Rust | Lean best ms | Rust best ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 684.699 | 155.465 | 4.40× | 144.52 | 26.65 |
| Bus | 790.963 | 94.180 | 8.40× | 229.94 | 25.36 |
| Table sumcheck | 59.704 | 8.229 | 7.26× | 8.11 | 1.66 |
| Keccak GKR | 2,503.420 | 217.769 | 11.50× | 1,045.34 | 37.87 |
| PCS opening, inclusive | 4,672.654 | 532.052 | 8.78× | 640.01 | 103.30 |
| Ring switching | 2.469 | 0.850 | 2.90× | 0.44 | 2.87 |
| Basis | 752.877 | 88.673 | 8.49× | 97.07 | 18.19 |
| Initial lanes | 238.273 | 12.321 | 19.34× | 53.70 | 2.71 |
| Extension commitments, summed | 390.697 | 101.025 | 3.87× | 54.78 | 15.87 |
| Authentication | 27.010 | 52.056 | 0.52× | 4.17 | 8.73 |
| Induction | 241.645 | 5.330 | 45.34× | 25.24 | 0.87 |
| Introductions | 18.342 | 1.090 | 16.83× | 3.34 | 0.17 |
| Later scalar rounds | 13.902 | 1.150 | 12.09× | 1.64 | 0.19 |
| Terminal level | 3.773 | 3.196 | 1.18× | 0.65 | 0.37 |

## Commitment scaling at equal worker counts

One worker is pinned to CPU 5; 2/4/8-worker runs use CPUs 0–7, one logical CPU from each physical core. Both engines receive the same worker count. Instructions sum all process threads. Wall time is the quietest observed interval among the three runs at that configuration, rather than a quiet-host throughput claim.

| Fixture | Commitment | Workers | Lean M | Rust M | Lean / Rust | Lean best ms | Rust best ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| set | Initial | 1 | 684.262 | 155.400 | 4.40× | 162.59 | 24.00 |
| set | Initial | 2 | 731.829 | 155.502 | 4.71× | 216.07 | 16.28 |
| set | Initial | 4 | 731.951 | 157.127 | 4.66× | 381.39 | 23.64 |
| set | Initial | 8 | 732.184 | 156.692 | 4.67× | 340.95 | 17.66 |
| set | Extensions | 1 | 390.662 | 101.024 | 3.87× | 54.68 | 16.69 |
| set | Extensions | 2 | 425.796 | 101.221 | 4.21× | 62.19 | 7.70 |
| set | Extensions | 4 | 425.788 | 101.754 | 4.18× | 69.38 | 13.38 |
| set | Extensions | 8 | 425.880 | 102.747 | 4.14× | 49.39 | 11.45 |
| fibonacci | Initial | 1 | 684.699 | 155.465 | 4.40× | 144.52 | 26.65 |
| fibonacci | Initial | 2 | 732.405 | 155.540 | 4.71× | 291.41 | 12.29 |
| fibonacci | Initial | 4 | 732.584 | 156.733 | 4.67× | 227.86 | 17.37 |
| fibonacci | Initial | 8 | 732.718 | 156.757 | 4.67× | 213.66 | 19.47 |
| fibonacci | Extensions | 1 | 390.697 | 101.025 | 3.87× | 54.78 | 15.87 |
| fibonacci | Extensions | 2 | 425.504 | 101.187 | 4.21× | 56.74 | 8.29 |
| fibonacci | Extensions | 4 | 425.514 | 102.880 | 4.14× | 61.79 | 20.46 |
| fibonacci | Extensions | 8 | 425.579 | 102.902 | 4.14× | 50.33 | 18.01 |

Host one-minute load ranged from **92.7 to 121.7**. These best available windows retain scheduler, cache and memory contention. They do not establish uncontended parallel throughput. The instruction and per-thread coverage evidence remains valid under that load.

| Fixture | Commitment | Lean observed 1→8 speedup | Rust observed 1→8 speedup |
| --- | --- | ---: | ---: |
| set | Initial | 0.48× | 1.36× |
| set | Extensions | 1.11× | 1.46× |
| fibonacci | Initial | 0.68× | 1.37× |
| fibonacci | Extensions | 1.09× | 0.88× |

## Per-thread instruction accounting

Non-inherited `instructions:u` and task-clock counters attach to every live TID before each acknowledged boundary. The worker pools are initialized before the first measured commitment. Every commitment interval rejects newly created threads or a per-thread sum differing by more than 0.1% from the independent inherited counter. The raw records retain TID names, all counters, coverage, in-process wall times, and load. The table shows active-thread instruction counts in descending order from the same run that supplies each best wall interval; management threads rounding to zero are omitted. The consumer is included. CPU ms sum per-thread task-clock; they are distinct from elapsed time.

| Fixture | Engine | Commitment | Workers | Active-thread M instructions, descending | Sum CPU ms | Wall ms |
| --- | --- | --- | ---: | --- | ---: | ---: |
| set | lean | Initial | 1 | 684.262 | 158.99 | 162.59 |
| set | lean | Initial | 2 | 347.921, 200.056, 183.887 | 287.06 | 216.07 |
| set | lean | Initial | 4 | 183.807, 145.441, 134.280, 134.220, 134.204 | 328.67 | 381.39 |
| set | lean | Initial | 8 | 183.802, 134.221, 69.736, 68.487, 68.371, 68.370, 68.369, 68.352, 2.475 | 394.80 | 340.95 |
| set | lean | Extensions | 1 | 390.662 | 48.79 | 54.68 |
| set | lean | Extensions | 2 | 146.420, 146.351, 133.035 | 62.11 | 62.19 |
| set | lean | Extensions | 4 | 133.022, 95.906, 73.799, 72.546, 50.515 | 63.37 | 69.38 |
| set | lean | Extensions | 8 | 133.033, 49.289, 49.197, 47.962, 37.539, 36.286, 36.281, 24.604, 11.689 | 67.65 | 49.39 |
| set | rust | Initial | 1 | 155.400 | 23.98 | 24.00 |
| set | rust | Initial | 2 | 95.641, 60.221 | 26.62 | 16.28 |
| set | rust | Initial | 4 | 55.632, 42.433, 40.483, 19.195 | 36.72 | 23.64 |
| set | rust | Initial | 8 | 40.058, 35.696, 35.064, 18.817, 17.895, 4.680, 4.368, 0.058 | 32.73 | 17.66 |
| set | rust | Extensions | 1 | 101.024 | 15.63 | 16.69 |
| set | rust | Extensions | 2 | 50.705, 50.516 | 15.44 | 7.70 |
| set | rust | Extensions | 4 | 51.031, 25.303, 17.357, 7.828 | 17.94 | 13.38 |
| set | rust | Extensions | 8 | 41.737, 26.248, 24.049, 8.769, 1.066, 0.058, 0.058, 0.058 | 19.14 | 11.45 |
| fibonacci | lean | Initial | 1 | 684.699 | 142.52 | 144.52 |
| fibonacci | lean | Initial | 2 | 279.726, 268.417, 184.262 | 313.71 | 291.41 |
| fibonacci | lean | Initial | 4 | 202.534, 184.360, 136.685, 136.668, 72.337 | 255.16 | 227.86 |
| fibonacci | lean | Initial | 8 | 184.239, 70.832, 69.873, 68.370, 68.370, 68.370, 68.369, 68.351, 65.905 | 254.92 | 213.66 |
| fibonacci | lean | Extensions | 1 | 390.698 | 54.91 | 54.78 |
| fibonacci | lean | Extensions | 2 | 146.425, 146.037, 133.042 | 64.28 | 56.74 |
| fibonacci | lean | Extensions | 4 | 133.046, 98.167, 72.547, 72.546, 49.190 | 62.67 | 61.79 |
| fibonacci | lean | Extensions | 8 | 133.051, 73.494, 62.200, 47.987, 36.286, 24.605, 24.604, 11.689, 11.685 | 70.29 | 50.33 |
| fibonacci | rust | Initial | 1 | 155.467 | 23.49 | 26.65 |
| fibonacci | rust | Initial | 2 | 78.205, 77.333 | 24.48 | 12.29 |
| fibonacci | rust | Initial | 4 | 42.834, 38.283, 37.576, 37.310 | 26.17 | 17.37 |
| fibonacci | rust | Initial | 8 | 35.696, 22.329, 21.322, 20.610, 20.454, 17.895, 17.895, 0.424 | 29.64 | 19.47 |
| fibonacci | rust | Extensions | 1 | 101.025 | 16.05 | 15.87 |
| fibonacci | rust | Extensions | 2 | 50.670, 50.517 | 16.59 | 8.29 |
| fibonacci | rust | Extensions | 4 | 65.835, 19.433, 17.554, 0.058 | 23.76 | 20.46 |
| fibonacci | rust | Extensions | 8 | 48.306, 17.560, 17.479, 17.479, 1.904, 0.058, 0.058, 0.058 | 24.46 | 18.01 |

## Validation and reproduction

`lake test` passes the global axiom audit, native witness/PCS/bus/table/Keccak/guest-reader regressions, complete SET/Fibonacci proof identity, certified byte verification, baseline-policy tests and all 48 instruction-gate entries. CompPoly passes its complete build, tests, style/import/docs checks and axiom sweep: 14,467 declarations in 548 modules, zero sorry or nonstandard-axiom taint. CompStark passes its native tests and 116-entry pre-push gate. Every Lake and Lean invocation runs under `systemd-run --user --scope -p MemoryMax=12G --`.

Build `proverStages` and the full native `.lake/prover-reference`, then run `python3 scripts/profile-ntt.py OUTPUT.json` for the phase/thread collection and `python3 scripts/profile-commit-functions.py OUTPUT_DIRECTORY` for function counts. Phase collection takes `/tmp/compstark-bench.lock`. Internal wall timers exclude acknowledgment waits; per-thread sums are checked against an independent inherited hardware counter. [The gate baseline](../bench/perf-baseline.json) retains the three-run medians and strict tolerances.

The aggregation and extraction benchmark entry points also build with the explicit worker count.

## Counter provenance

The [process-counter audit](prover-counter-audit.md) independently rechecks every complete-proof phase against live-TID sums at one worker and gives the current SET/Fibonacci table. The inherited-counter method and the native commitment denominators are confirmed. Callgrind function counts remain separate from hardware phase counts.

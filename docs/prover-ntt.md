# Production commitment instruction comparison

The reference is leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`, compiled with `-C target-cpu=native` on the Ryzen 7 3700X. The [CompPoly encoder comparison](https://github.com/mitschabaude-bot/CompPoly/blob/ntt-port/docs/bench-ntt-port.md) measures matched isolated encoders. This page measures complete production commitments, including preparation, input layout and authentication.

## Function map before the port

The [retained function records](prover-ntt-functions-before.json) contain the binary hashes, dependency pins and inclusive Callgrind counts from the complete SET prover at `a211ede`. Instrumentation is enabled only inside acknowledged `initial-commit` and `commit` boundaries. Every complete Lean proof matches the native Rust fixture and passes the certified verifier. Inclusive counts overlap and must not be added. These counts use Callgrind throughout; hardware-counter ratios are reported separately.

| Operation | Lean function | Native Rust function | Lean M instructions | Rust M instructions | Lean / Rust |
| --- | --- | --- | ---: | ---: | ---: |
| Initial commitment | `Commitment.fromBytes` | `pcs::commit` | 3,553.435 | 157.171 | 22.61× |
| Initial encoding, including input layout | `Commitment.encodeInitial` | `encode_lane_major` with streaming authentication | 2,507.203 | 156.846 | overlapping Rust work |
| Initial transform layers | `Bitsliced.forward` | `run_layers` | 820.515 | 44.630 | 18.38× |
| Initial input tiling | `Packed.tileRows` | first gathered pass, including butterflies | 1,415.612 | 13.305 | different work |
| First extension commitment | `PcsNative.commitExtension` | `ligero_commit_ext` | 1,409.682 | 76.312 | 18.47× |
| First extension transform layers | `Bitsliced.forward` | `run_layers` | 288.958 | 17.867 | 16.17× |
| First extension Merkle tree | `Merkle.commit` | `MerkleBuilder::absorb` | 210.805 | 51.084 | 4.13× |
| Second extension commitment | `PcsNative.commitExtension` | `ligero_commit_ext` | 636.438 | see raw record | see raw record |

Rust's encoder hands completed rows to the Merkle sink inside the deep pass; its encoder entry therefore includes authentication. Lean's input tiling repeatedly computes dimensions inside element callbacks, while Rust's first gathered pass reads the lane-major message directly. The extension path also pads and compacts physical lanes. These are distinct costs from butterfly arithmetic.

`scripts/profile-commit-functions.py OUTPUT_DIRECTORY` records the complete production function profiles. Build `proverStages` and the native `.lake/prover-reference` first. `scripts/profile-ntt.py OUTPUT.json` records hardware instructions, cycles and acknowledged elapsed intervals at one, two, four and eight workers, with one complete proof per engine, fixture and worker count. Each run verifies complete proof identity. The phase and scaling tool uses the shared benchmark lock; the function profiler records instruction counts without elapsed-time measurements. The phase tool restricts parallel runs to the eight physical cores and uses CPU 5 for single-thread runs. The instruction-only function profiler permits its single-worker process to migrate among those eight cores.

## Proved commitment path

The initial encoder tiles lane-major input directly into reversed physical word rows. Extension commitments encode their 48 physical limbs directly, avoiding a 64-lane padded intermediate and compaction pass. CompPoly supplies the approved CLMUL arithmetic, normalized-row byte tables and fused radix-four sweeps; all complete transform prefixes refine its packed additive NTT specification.

Generated Merkle subtrees slice the complete leaf bytes, hash contiguous batches and retain every payload and cached digest for later openings. Absolute row offsets avoid recursively composed index callbacks. `encodeInitial_code`, `commitInitial_code`, `commitExtension_code` and CompStark's `commitGenerated_eq` preserve the complete certified commitment objects.

The implementation has parallel Merkle subtree batches above 1,024 rows. The NTT sweeps are serial. Rust's gathered far passes, deep cache schedule, radix-eight kernels, transform-to-Merkle row sink and SIMD Keccak `hash_many` are distinct remaining structural work; these results do not establish a one-to-one port of that complete schedule.

## Function comparison after the port

The [complete after records](prover-ntt-functions-after.json) retain inclusive Callgrind 3.23.0 counts for the same complete SET proof and full native Rust build. Both engines regenerate the exact fixture. Scope totals include worker threads; a caller's inclusive count excludes work performed by spawned tasks. Recursive function contexts can exceed a scope total and are retained only in the raw record.

| Operation | Before Lean M | After Lean M | Native Rust M | After / Rust |
| --- | ---: | ---: | ---: | ---: |
| Initial commitment, all-thread scope | 3,553.444 | 692.783 | 157.176 | 4.41× |
| Initial transform layers: `Scalar.forwardFused` / `run_layers` | 820.515 | 117.813 | 44.630 | 2.64× |
| Initial layout and encoding: `encodeInitialScalar` | 2,507.203 | 147.304 | fused with other work | different work |
| Initial tiling: `Scalar.tileLanes` / gathered first pass | 1,415.612 | 29.492 | fused with other work | different work |
| First extension commitment, all-thread scope | 1,409.689 | 270.747 | 76.316 | 3.55× |
| First extension layers: `Scalar.forwardFused` / `run_layers` | 288.958 | 31.318 | 17.867 | 1.75× |
| Second extension commitment, all-thread scope | 636.445 | 126.227 | 34.119 | 3.70× |
| Second extension layers: `Scalar.forwardFused` / `run_layers` | 85.760 | 9.057 | 5.168 | 1.75× |

Initial leaf hashing costs 392.509 M instructions and internal joins cost 117.800 M. Their combined 510.309 M is 4.89× Rust's 104.403 M `MerkleBuilder::absorb`; generated-row traversal and task overhead are additional Lean work. First-extension leaf hashing and joins cost 207.310 M against Rust's 51.085 M (4.06×); second-extension leaves and joins cost 103.669 M against 25.547 M (4.06×). The serial hash kernels retain the remaining authentication gap.

Hardware counters, rather than Callgrind totals, decide the five-times production target below. Rust's fused encoder includes authentication, and a gathered first pass includes butterfly work; those entries cannot serve as denominators for Lean's isolated tiling or encoding functions.

The introduction diagnostic in the same raw record attributes the secondary instruction cost to cross-thread reclamation. Its second SET introduction interval costs 12.316 M instructions, of which `lean_dec_ref_cold` accounts for 11.320 M and `mi_free_block_mt` for 6.456 M (inclusive counts overlap). The three-run gate's summed SET introductions rise from 24.349 M to 31.055 M; Fibonacci rises from 22.262 M to 28.989 M. This cost is included in PCS, alongside the commitment savings. SET introduction reclamation varies by 9.4% across the gate samples, so the gate's existing four-times-variation rule gives that entry a 37.6% tolerance. Other entries retain their measured tolerances; the raw three-run medians and variations are in [`bench/perf-baseline.json`](../bench/perf-baseline.json).

## Complete production phase instructions

The [complete configuration records](prover-ntt-phases.json) retain one fresh, byte-checked proof per engine, fixture and worker count. The following tables use user-space hardware counters on CPU 5 with one worker. The before column is the three-run CLMUL median at `a211ede` from [the earlier complete-prover comparison](prover-clmul.json); after and native Rust are the matched fresh samples. CompPoly's matched encoder and both repositories' gate baselines retain three-run instruction measurements. PCS is inclusive of its child phases and must not be added to them.

The after prover also includes main's fused PCS survivors and residuals (`4e80092`), so changes outside commitment are the combined result with that merged work. The measured CompStark `c4a74e05` source is identical to gated pin `6b29d072` apart from its baseline and documentation. The binary hashes and exact measurement manifest are retained.

### SET

| Phase | Before Lean M | After Lean M | Native Rust M | After / Rust |
| --- | ---: | ---: | ---: | ---: |
| Initial commitment | 3,552.023 | 692.647 | 155.399 | 4.46× |
| Bus | 785.837 | 785.205 | 80.960 | 9.70× |
| Table sumcheck | 40.762 | 40.771 | 5.478 | 7.44× |
| Keccak GKR | 2,551.917 | 2,552.246 | 217.708 | 11.72× |
| PCS opening, inclusive | 7,456.198 | 5,011.796 | 502.204 | 9.98× |
| Ring switching | 2.468 | 2.468 | 0.849 | 2.91× |
| Basis | 1,856.767 | 1,212.606 | 88.819 | 13.65× |
| Initial lanes | 465.939 | 296.394 | 12.511 | 23.69× |
| Extension commitments, summed | 2,045.848 | 396.875 | 101.020 | 3.93× |
| Authentication | 26.964 | 26.990 | 50.612 | 0.53× |
| Induction | 338.768 | 338.283 | 5.354 | 63.18× |
| Introductions | 24.343 | 31.047 | 1.087 | 28.55× |
| Later scalar rounds | 19.945 | 19.953 | 1.139 | 17.52× |
| Terminal level | 3.812 | 3.810 | 3.305 | 1.15× |

### FIBONACCI

| Phase | Before Lean M | After Lean M | Native Rust M | After / Rust |
| --- | ---: | ---: | ---: | ---: |
| Initial commitment | 3,622.974 | 693.043 | 155.465 | 4.46× |
| Bus | 858.197 | 857.647 | 94.155 | 9.11× |
| Table sumcheck | 59.742 | 59.741 | 8.230 | 7.26× |
| Keccak GKR | 2,552.085 | 2,552.508 | 217.738 | 11.72× |
| PCS opening, inclusive | 8,080.225 | 5,427.173 | 532.021 | 10.20× |
| Ring switching | 2.467 | 2.466 | 0.849 | 2.90× |
| Basis | 2,157.321 | 1,311.028 | 88.673 | 14.78× |
| Initial lanes | 467.676 | 297.421 | 12.311 | 24.16× |
| Extension commitments, summed | 2,048.376 | 396.838 | 101.021 | 3.93× |
| Authentication | 27.045 | 26.964 | 52.051 | 0.52× |
| Induction | 339.973 | 339.463 | 5.327 | 63.72× |
| Introductions | 22.249 | 26.064 | 1.087 | 23.97× |
| Later scalar rounds | 18.463 | 18.457 | 1.141 | 16.17× |
| Terminal level | 3.802 | 3.804 | 3.197 | 1.19× |

The three-run instruction gate independently records SET initial/extension commitments at 692.657/396.888 M and Fibonacci at 693.043/396.888 M. Against the matched native Rust instructions above, all four commitments meet the five-times target. SET saves approximately 2.86 billion initial-commitment instructions and 1.65 billion extension-commitment instructions relative to the CLMUL baseline.

## Thread scaling diagnostics

Each entry below is an acknowledged elapsed interval in milliseconds from a complete accepted, byte-identical proof, under the shared benchmark lock. One worker is pinned to CPU 5; parallel runs use CPUs 0–7, one logical CPU from each physical core. Worker counts are passed to both native engines. Initial and extension commitments include all of their worker instructions.

| Fixture | Engine | Commitment | 1 worker ms | 2 workers ms | 4 workers ms | 8 workers ms | Observed 8-worker speedup |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| set | lean | Initial | 13,633.78 | 5,181.46 | 13,892.30 | 13,067.18 | 1.04× |
| set | lean | Extensions | 558.13 | 3,743.97 | 46.28 | 41.74 | 13.37× |
| set | rust | Initial | 25.47 | 173.79 | 27.71 | 22.83 | 1.12× |
| set | rust | Extensions | 16.43 | 20.54 | 23.26 | 7.80 | 2.11× |
| fibonacci | lean | Initial | 4,399.84 | 15,669.00 | 12,497.22 | 18,126.30 | 0.24× |
| fibonacci | lean | Extensions | 64.94 | 794.98 | 92.18 | 86.60 | 0.75× |
| fibonacci | rust | Initial | 24.92 | 28.57 | 6.75 | 15.23 | 1.64× |
| fibonacci | rust | Extensions | 15.44 | 49.88 | 5.71 | 8.86 | 1.74× |

The host's one-minute load ranged from 85.5 to 110.8. These elapsed intervals include severe descheduling and allocator/scheduler interference; the apparent speedups are not reliable parallel-scaling estimates. More loaded-host repetitions cannot establish quiet-host throughput, so collection retains one complete configuration pass. The NTT is serial and Merkle subtrees are parallel. A quiet-host run is still required to establish useful end-to-end thread scaling. Instruction counts, exact proof identity and the certified verifier result remain the reliable observations here.

## Validation

At leanvm `baf9641`, CompPoly `08a61676` and CompStark `6b29d072`, `lake test` passes, including the global axiom audit, native witness/PCS/bus/table/Keccak/guest-reader regressions, exact complete SET/Fibonacci proofs, certified byte-verifier acceptance and all 48 instruction-gate entries. All 16 engine/fixture/worker configurations in the retained phase records pass their full proof checks.

CompPoly's complete build, test suite, style/import/docs checks and `axiomsweep --check` pass; its sweep checks 14,355 declarations in 546 modules with zero `sorry` or nonstandard-axiom taint. Its five-round A/B screen reports `faster` with zero `SUSPECT` flags. CompStark's test suite and 113-entry pre-push instruction gate pass. Every Lake and Lean invocation runs inside a systemd scope capped at 12 GiB.

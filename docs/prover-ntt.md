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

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

`scripts/profile-commit-functions.py OUTPUT_DIRECTORY` records the complete production function profiles. Build `proverStages` and the native `.lake/prover-reference` first. `scripts/profile-ntt.py OUTPUT.json` records hardware instructions, cycles and acknowledged elapsed intervals at one, two, four and eight workers, with three alternating repetitions per engine and fixture. Each run verifies complete proof identity. The phase and scaling tool uses the shared benchmark lock; the function profiler records instruction counts without elapsed-time measurements. Parallel runs are restricted to the eight physical cores; single-thread runs use CPU 5.

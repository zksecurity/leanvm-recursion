# Production PCS comparison

The native SET and Fibonacci provers generate complete proofs identical to leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Each measured run constructs its witness from bytecode and advice, computes fresh commitments, runs bus/table and Keccak GKR proving, and checks every final proof byte. Expected fixtures are used only after generation.

## Method

Run `python3 scripts/profile-pcs.py docs/pcs-native-production.json`. The [native production measurements](pcs-native-production.json) contain 120 interleaved runs: three repetitions of ten phases, two fixtures and two implementations. Both binaries run with one worker on CPU 5 of the AMD Ryzen 7 3700X. Acknowledged perf FIFO boundaries count user instructions and cycles without multiplexing; native marks wrap the actual `openM` kernels and the Rust observer reads unchanged production tracing spans. The script holds `/tmp/compstark-bench.lock`. The Lake build is capped at 12 GiB. Source, binary and fixture hashes are recorded in the JSON.

These are loaded-host diagnostics: the one-minute load ranged from 3.33 to 7.51. Phase clocks include scheduling delays and tracing/measurement overhead. They do not establish quiet-host release performance or parallel scaling. Counts below are three-run medians in millions of instructions; ratios use the unrounded medians.

## Instructions

| Phase | SET Lean M | Rust M | Ratio | Fibonacci Lean M | Rust M | Ratio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| PCS open | 10,962.003 | 502.062 | 21.83× | 11,873.380 | 531.877 | 22.32× |
| Ring switch | 6.815 | 0.850 | 8.02× | 6.815 | 0.849 | 8.03× |
| Basis | 3,422.889 | 88.816 | 38.54× | 3,977.027 | 88.672 | 44.85× |
| Initial lane sumcheck | 2,156.281 | 12.506 | 172.42× | 2,179.951 | 12.307 | 177.13× |
| Extension Commit | 2,202.617 | 101.019 | 21.80× | 2,202.415 | 101.019 | 21.80× |
| Open | 26.963 | 50.610 | 0.53× | 27.022 | 52.050 | 0.52× |
| Induce | 372.410 | 5.354 | 69.56× | 373.886 | 5.332 | 70.11× |
| Introduce | 37.853 | 1.086 | 34.84× | 40.270 | 1.086 | 37.07× |
| Later Sumcheck | 36.453 | 1.136 | 32.09× | 39.905 | 1.136 | 35.12× |
| Final level | 12.136 | 3.304 | 3.67× | 12.146 | 3.194 | 3.80× |

## Phase clocks

| Phase | SET Lean ms | Rust ms | Fibonacci Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: |
| PCS open | 1,278.901 | 56.410 | 1,199.612 | 62.179 |
| Ring switch | 0.531 | 2.498 | 0.539 | 2.573 |
| Basis | 361.207 | 14.396 | 573.402 | 13.774 |
| Initial lane sumcheck | 198.312 | 1.933 | 214.058 | 1.958 |
| Extension Commit | 215.691 | 10.535 | 222.626 | 10.795 |
| Open | 3.138 | 6.000 | 3.793 | 6.687 |
| Induce | 32.648 | 0.592 | 31.246 | 0.575 |
| Introduce | 3.967 | 0.141 | 4.310 | 0.138 |
| Later Sumcheck | 2.704 | 0.144 | 2.877 | 0.142 |
| Final level | 1.009 | 0.339 | 0.969 | 0.298 |

## Scope and interpretation

`PCS open` includes the complete combined opening after the GKR claim. `Ring switch` samples six map challenges, prepares coordinate images and samples the shared batching scalar. `Basis` prepares compact point windows, binary ring columns and retained witness projections. The [dense baseline](pcs-production.json) materializes the combined weight; the native production path retains projected factors. Initial lane sumcheck covers the six blocked folds and residual lookahead. Extension Commit includes native bit-plane encoding, row framing and Merkle construction.

`Open`, `Induce`, `Introduce` and later `Sumcheck` aggregate the nonterminal levels. Introduce includes pending-weight accumulation. Final level starts after terminal query sampling and batching; it includes terminal authentication, query induction, claim introduction, weight gluing and closing rounds. Phase totals are not additive: total PCS also includes OOD work, grinding and transcript operations outside these subspans. Initial commitment, witness generation, bus/table proving and Keccak GKR are outside PCS.

The dominant gaps are projection setup, initial lane arithmetic, extension encoding and induction. Production dense induction uses a split-tensor mixed-dot kernel, and sparse induction enumerates occupied parent blocks. Its storage spans the full domain; Rust uses occupied windows and strips. Native authenticated transport uses fewer instructions than Rust on both fixtures.

The mapped-weight kernel in CompStark improved from 31.9× to 7.27× Rust’s instructions (4.39× fewer Lean instructions); that isolated improvement does not imply the same ratio for production Basis. The prepared accumulated-weight update shares one multiplication map over the complete table.

## Complete proof identity

| Fixture | Scalars | Merkle batches | Bytes | SHA-256 |
| --- | ---: | ---: | ---: | --- |
| set | 1,886 | 3 | 203,128 | `794b694bc4da753d303226a74c46cc32e4a5c8f32cad06a73247e380b57b83d9` |
| fibonacci | 1,889 | 3 | 208,712 | `84e69b0cf5d6fa8e865d1a0460b27e60068acfc46f16531fbde25ae5a4ff6ddc` |

The read-only Rust harness checks complete proof identity at one and sixteen Rust threads and verifies Rust acceptance. The production measurement checks complete identity on every measured run. Native parallel scaling is not measured here.

## Proof coverage

Kernel-checked refinements cover coordinate maps, packed ring folding, bitsliced E encoding, sparse/dense encoder transposes, accumulated updates, compressed round coefficients, witness/weight restrictions, production query decoding, complete framed duplex absorption/sampling and smallest-nonce grinding. `Pcs.proveWire_accepts` proves completeness for the existing explicit-coin causal protocol model.

`PcsNativeInitial.openM_refines` identifies every successful combined native PCS opening with the complete honest separated WHIR strategy, using the actual six lane-round coins, exact production query counts, native OOD introductions, complete successor codewords and terminal plaintext. `openM_accepts` transfers the existing WHIR completeness predicate for true supplied ring and point claims. The initial physical weight is identified with the exact ring-first batch after its lane coordinate permutation. The Keccak GKR native prover has a complete specification-refinement and completeness theorem. `Bus.Completeness.execute_bus_table_protocol_complete` supplies native bus/table totality and accepting protocol paths for capped executions. Whole-proof byte conformance is checked separately from these protocol theorems.

## Factored production Basis

The [factored Basis measurements](pcs-factored-basis.json) exercise compact point windows and the 192 shared binary-coordinate ring columns. The retained witness projections and lane coefficients drive all six lane rounds; the dense weight is reconstructed once at the residual boundary. `PcsNative.openM_code` proves equality with the dense production opener, and the existing native-driver completeness theorem transfers. The compiled fixture check compares all six messages, their challenges, the folded witness and weight, the duplex state and both complete proof byte strings.

Three-run instruction medians for SET are 18,101.147 M for PCS (36.05× Rust), 5,499.920 M for Basis (61.92×), and 2,824.095 M for the initial lane rounds (225.81×). Fibonacci uses 19,518.285 M (36.70×), 6,573.713 M (74.14×), and 2,845.160 M (231.16×), respectively. These counts include shared-window and binary-selection preparation. The factored representation reduces lane-round instructions but its projection setup raises the total relative to the dense implementation. Projection sharing and scalar-loop allocation remain optimization targets.

## Native lane accumulation

The [native accumulation measurements](pcs-lane-accumulators.json) retain the complete SET and Fibonacci byte checks on every run. Direct coordinate accumulators avoid the quadratic messages’ intermediate product lists. Three-run instruction medians are 2,191.194 M for SET’s initial lane phase and 2,212.806 M for Fibonacci, versus 3,499.318 M and 3,513.466 M in the dense baseline. That report measures Basis setup at 6,046.646 M and 7,093.391 M respectively; compact factors alone do not eliminate projection cost.

## Production sparse and dense induction

`PcsNativeDispatch.induce_code` proves complete native-array equality for occupied-block sparse induction and split-tensor dense induction. The production dispatch uses Rust’s dimension and query-density criterion. The [production induction measurements](pcs-induction.json) contain three interleaved repetitions with complete proof identity checked on every run. Nonterminal induction uses 550.980 M instructions for SET versus Rust’s 5.354 M (102.92×), and 552.745 M for Fibonacci versus 5.327 M (103.76×). The dense-transpose baseline uses 691.818 M and 694.676 M. Native PCS refinement and completeness transfer without a new hypothesis.

The [prepared-frontier measurements](pcs-frontier-induction.json) include native plan construction inside every production induction span. Direct twiddle sums and shared byte maps reduce the complete phase further: SET uses 372.479 M instructions against Rust’s 5.354 M (69.57×); Fibonacci uses 373.963 M instructions against Rust’s 5.327 M (70.20×). Every measured run regenerates and checks the complete proof. The plan-independent coordinate proof transfers the same native-driver completeness theorem.

## Packed extension leaf framing

`packedMerkleRow_eq` proves that a contiguous packed-byte slice equals the complete little-endian field-word leaf image. `extensionCommitRows_code` replaces all production extension rows before commitment callers are compiled, retaining the native commitment and completeness refinements. The [extension measurements](pcs-packed-extension.json) include encoding, row framing and Merkle construction: SET uses 2,202.593 M instructions against Rust’s 101.019 M (21.80×); Fibonacci uses 2,202.410 M instructions against Rust’s 101.019 M (21.80×). The dense baseline costs 6,225.849 M and 6,219.541 M respectively. Both complete proofs and certified verifier acceptance are checked on every run.

## Production instruction gate

`lake test` runs the complete SET and Fibonacci proof generator and gates 30 PCS phase entries, six verifier entries, two full-size program-image setup entries, and ten extraction-kernel entries. The PCS gate includes OOD work and smallest-nonce grinding, whose Rust work is included in the overall `PCS open` span. Its fifteen nonoverlapping regions are initial commitment, Bus reduction, table constraints, Keccak reduction, ring switching, Basis, initial lane sumcheck, extension commitment, OOD, grinding, authentication, induction, accumulated introductions, later scalar rounds and the terminal level. The setup workload separately counts serialization and version-tagged Keccak hashing of the 64 MiB program image; see the [commitment preparation measurements](commitment-performance.md). The committed baseline records three-run medians and observed variation; it rejects increases beyond the larger of 0.5% and four times the variation, and unrecorded improvements beyond 2%. Every run checks complete Rust proof bytes and certified native verifier acceptance. Baseline updates compare every existing phase with `origin/main:bench/perf-baseline.json` using main’s tolerances; missing phases and regressions leave the baseline unchanged. The test gate also checks measured counts directly against main’s tolerances.

The complete-proof gate retains `bus`, `tables` and `keccak` spans for each fixture under the `pcs-set` and `pcs-fibonacci` workloads. They surround the actual Bus prover, six-table sumcheck and Keccak reduction before PCS, including production preparation and transcript work.

`CompStark.Pcs.roundProduct_eq` certifies message-product specialization for zero, unit and base-field factors, with five base products for full extension factors. The production sparse plan includes direct twiddle accumulation and shared byte maps; packed leaf framing preserves all encoded row bytes. These compiler refinements retain the existing complete native driver and its protocol completeness theorem. The instruction ratios in the main table remain above Rust for several arithmetic phases; the gate locks in measured work, without imposing a competitive ratio.


The initial lane prover retains a certified reconstruction function in `OpeningBasis`. Its equality field identifies that function with the complete compact-column lift. `basisAdvanceLift_eq` transfers all six rounds, transcript writes and residual arrays to the reference lane prover; `factoredLaneRounds_code` selects this implementation for native execution. At the residual boundary, CompStark’s `liftPointBinary` shares 24 byte-image tables across the binary columns and accumulates the point windows separately. `liftPointBinary_eq` and its byte-map compiler refinement preserve every reconstructed extension element.

The [byte reconstruction measurements](pcs-byte-reconstruction.json) contain one fresh baseline capture and three optimized runs per fixture, using the existing complete PCS gate boundaries. The Rust column uses the three-run instruction medians from the identical pinned production fixtures. Counts are millions of user instructions; the phase includes all six lane rounds and residual reconstruction.

| Fixture | Lean before M | Lean after M | Rust M | Reduction |
| --- | ---: | ---: | ---: | ---: |
| SET | 2,156.310 | 1,600.626 | 12.506 | 25.77% |
| Fibonacci | 2,179.940 | 1,623.186 | 12.307 | 25.54% |

The resulting Lean/Rust instruction ratios are 127.99× and 131.89×. The performance gate retains these two improved lane medians and preserves the unrelated baselines. Complete byte identity, certified verifier acceptance, and the lane refinement are checked independently of the instruction comparison.

## Complete-prover phase counters

`python3 scripts/profile-clmul.py FROZEN_LEAN_BINARY OUTPUT.json` compares a frozen software Lean executable, the current `proverStages` executable and the native Rust reference in `.lake/prover-reference`. Build the Rust reference with `python3 tests/rust/generate-prover.py` and build Lean under `systemd-run --user --scope -p MemoryMax=12G -- lake build proverStages` before measuring. Keep `revision` and `lake-manifest.json` beside the frozen executable. The driver records source and binary hashes, both dependency manifests and the pinned Rust revision and flags.

The driver runs three alternating repetitions of complete SET and Fibonacci proofs for all three implementations on CPU 5 with one worker, holding `/tmp/compstark-bench.lock`. Every run must produce the pinned complete proof bytes. User instruction and cycle counters remain enabled throughout each process. Acknowledged `begin PHASE` and `end PHASE` messages delimit initial commitment, bus, tables, Keccak GKR and the complete PCS opening with its child phases. Repeated labels accumulate only their outermost interval, so nested PCS marks are counted once. PCS includes its children; parent and child rows must not be added together. Lean-only OOD and grinding rows remain separate from Rust phases. Elapsed boundary time includes scheduling and acknowledgment delays and is diagnostic on a loaded host.

The instruction gate retains separate bus, table-sumcheck and Keccak GKR entries for both complete prover fixtures, alongside its commitment and PCS child phases. These sibling phase marks are independent intervals, so the gate does not add nested PCS totals.

The [complete CLMUL phase comparison](prover-clmul.md) records three alternating runs of frozen software Lean, the merged projected CLMUL prover and full native Rust for SET and Fibonacci. It includes separate comparisons with the projected main baseline, all named proof phases, exact dependency manifests and byte-identity output. The 48-entry instruction gate retains the merged CLMUL medians.

## Counter provenance

The [process-counter audit](prover-counter-audit.md) identifies the counter source for each capture and provides the current SET/Fibonacci phase table, including separate native Rust grinding and OOD intervals. The published complete-PCS Rust denominator includes grinding and agrees with inherited process counts cross-checked against every live TID. The pinned Rust pool uses the caller as its sole worker at `LEANVM_NUM_THREADS=1`.

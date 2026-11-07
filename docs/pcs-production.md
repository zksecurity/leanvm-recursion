# Production PCS comparison

The native SET and Fibonacci provers generate complete proofs identical to leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Each measured run constructs its witness from bytecode and advice, computes fresh commitments, runs bus/table and Keccak GKR proving, and checks every final proof byte. Expected fixtures are used only after generation.

## Method

Run `python3 scripts/profile-pcs.py docs/pcs-production.json`. The [raw measurements](pcs-production.json) contain 120 interleaved runs: three repetitions of ten phases, two fixtures and two implementations. Both binaries run with one worker on CPU 5 of the AMD Ryzen 7 3700X. Acknowledged perf FIFO boundaries count user instructions and cycles without multiplexing; native marks wrap the actual `openM` kernels and the Rust observer reads unchanged production tracing spans. The script holds `/tmp/compstark-bench.lock`. The Lake build is capped at 12 GiB. Source, binary and fixture hashes are recorded in the JSON.

These are loaded-host diagnostics: the one-minute load ranged from 5.10 to 11.76. Phase clocks include scheduling delays and tracing/measurement overhead. They do not establish quiet-host release performance or parallel scaling. Counts below are three-run medians in millions of instructions; ratios use the unrounded medians.

## Instructions

| Phase | SET Lean M | Rust M | Ratio | Fibonacci Lean M | Rust M | Ratio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| PCS open | 14,662.083 | 502.064 | 29.20× | 15,058.643 | 531.876 | 28.31× |
| Ring switch | 6.836 | 0.849 | 8.05× | 6.835 | 0.849 | 8.05× |
| Basis | 1,345.672 | 88.816 | 15.15× | 1,407.191 | 88.664 | 15.87× |
| Initial lane sumcheck | 3,499.318 | 12.506 | 279.80× | 3,513.466 | 12.307 | 285.48× |
| Extension Commit | 6,225.849 | 101.019 | 61.63× | 6,219.541 | 101.020 | 61.57× |
| Open | 26.918 | 50.613 | 0.53× | 26.945 | 52.052 | 0.52× |
| Induce | 691.818 | 5.354 | 129.23× | 694.676 | 5.333 | 130.26× |
| Introduce | 49.267 | 1.086 | 45.35× | 49.259 | 1.086 | 45.35× |
| Later Sumcheck | 42.498 | 1.136 | 37.43× | 43.642 | 1.136 | 38.41× |
| Final level | 77.408 | 3.304 | 23.43× | 77.300 | 3.195 | 24.20× |

## Phase clocks

| Phase | SET Lean ms | Rust ms | Fibonacci Lean ms | Rust ms |
| --- | ---: | ---: | ---: | ---: |
| PCS open | 1,284.831 | 58.716 | 1,284.697 | 61.593 |
| Ring switch | 0.626 | 2.867 | 0.753 | 2.571 |
| Basis | 173.478 | 15.274 | 133.872 | 13.669 |
| Initial lane sumcheck | 437.007 | 2.519 | 278.941 | 1.881 |
| Extension Commit | 628.972 | 11.130 | 556.059 | 11.465 |
| Open | 2.784 | 5.822 | 3.057 | 8.157 |
| Induce | 58.163 | 0.580 | 66.287 | 0.558 |
| Introduce | 5.255 | 0.148 | 4.737 | 0.141 |
| Later Sumcheck | 3.097 | 0.142 | 3.271 | 0.181 |
| Final level | 6.770 | 0.327 | 6.806 | 0.342 |

## Scope and interpretation

`PCS open` includes the complete combined opening after the GKR claim. `Ring switch` samples six map challenges, prepares coordinate images and samples the shared batching scalar. `Basis` constructs the mapped ring tensor and scattered physical point tensors. The dense baseline materializes this weight; the factored production measurement below retains projected factors. Initial lane sumcheck covers the six blocked folds and residual lookahead. Extension Commit includes native bit-plane encoding, row framing and Merkle construction.

`Open`, `Induce`, `Introduce` and later `Sumcheck` aggregate the nonterminal levels. Introduce includes pending-weight accumulation. Final level starts after terminal query sampling and batching; it includes terminal authentication, query induction, claim introduction, weight gluing and closing rounds. Phase totals are not additive: total PCS also includes OOD work, grinding and transcript operations outside these subspans. Initial commitment, witness generation, bus/table proving and Keccak GKR are outside PCS.

The dominant gaps are projection setup, extension commits and induction. Production dense induction uses a split-tensor mixed-dot kernel, and sparse induction enumerates occupied parent blocks. Its storage spans the full domain; Rust uses occupied windows and strips. Native authenticated transport uses fewer instructions than Rust on both fixtures.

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

The [native accumulation measurements](pcs-lane-accumulators.json) retain the complete SET and Fibonacci byte checks on every run. Direct coordinate accumulators avoid the quadratic messages’ intermediate product lists. Three-run instruction medians are 2,191.194 M for SET’s initial lane phase and 2,212.806 M for Fibonacci, versus 3,499.318 M and 3,513.466 M in the dense baseline. Basis setup still costs 6,046.646 M and 7,093.391 M respectively; compact factors alone do not eliminate its projection cost.

## Production sparse and dense induction

`PcsNativeDispatch.induce_code` proves complete native-array equality for occupied-block sparse induction and split-tensor dense induction. The production dispatch uses Rust’s dimension and query-density criterion. The [production induction measurements](pcs-induction.json) contain three interleaved repetitions with complete proof identity checked on every run. Nonterminal induction uses 550.980 M instructions for SET versus Rust’s 5.354 M (102.92×), and 552.745 M for Fibonacci versus 5.327 M (103.76×). The dense-transpose baseline uses 691.818 M and 694.676 M. Native PCS refinement and completeness transfer without a new hypothesis.

The [prepared-frontier measurements](pcs-frontier-induction.json) include native plan construction inside every production induction span. Direct twiddle sums and shared byte maps reduce the complete phase further: SET uses 372.479 M instructions against Rust’s 5.354 M (69.57×); Fibonacci uses 373.963 M instructions against Rust’s 5.327 M (70.20×). Every measured run regenerates and checks the complete proof. The plan-independent coordinate proof transfers the same native-driver completeness theorem.

## Packed extension leaf framing

`packedMerkleRow_eq` proves that a contiguous packed-byte slice equals the complete little-endian field-word leaf image. `extensionCommitRows_code` replaces all production extension rows before commitment callers are compiled, retaining the native commitment and completeness refinements. The [extension measurements](pcs-packed-extension.json) include encoding, row framing and Merkle construction: SET uses 2,202.593 M instructions against Rust’s 101.019 M (21.80×); Fibonacci uses 2,202.410 M instructions against Rust’s 101.019 M (21.80×). The dense baseline costs 6,225.849 M and 6,219.541 M respectively. Both complete proofs and certified verifier acceptance are checked on every run.

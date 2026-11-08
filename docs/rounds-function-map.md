# Production rounds function map

The counters in [the baseline capture](rounds-function-baseline.json) measure the complete checked SET and Fibonacci drivers at leanvm `f364c67`, using pinned, unchanged leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Counts are millions of single-worker user-space instructions, summed across both fixtures. Linux hardware counters surround emitted functions at GDB entry and return breakpoints; unavailable or multiplexed counters reject the capture. Inclusive rows overlap and must not be added. Every measured Lean execution checks complete Rust proof bytes and certified native verifier acceptance; every Rust execution checks acceptance and its generated fixture files are compared with the repository fixtures.

Reproduce with `python3 scripts/profile-round-functions.py OUTPUT.json` after preparing `.lake/prover-reference` through the ordinary test driver. This requires Linux perf permissions, GDB with Python support, and `nm`. Every Lake invocation uses a 12 GiB systemd scope. The capture retains binary hashes, fixture metadata, emitted symbols, caller stacks and conformance output. The profiler measures instructions, not debugger wall time.

The production driver also checks dense versus factored initial lane rounds outside PCS. The PCS round/fold rows must be restricted to caller stacks containing `openBasisM`; the extra reference calls otherwise dominate their counts. Initial lanes and Basis are outside this pass. Rust's fused fold/message function includes both jobs; its inner closure is a subset, rather than an additional cost.

| Work | Lean function | Rust function | Lean M | Rust M | Ratio |
| --- | --- | --- | ---: | ---: | ---: |
| Sparse twiddle/plan setup | `sparseInductionPlan` | `AdditiveNttF64::standard (all transforms)` | 213.143 | 1.637 | 130.21× |
| Sparse transpose | `occupiedStage` | `sparse window + strip passes` | 385.968 | 7.423 | 51.99× |
| Complete sparse induction | `induceSparse` | `sparse window + strip passes (setup excluded)` | 675.202 | 7.423 | 90.96× |
| Complete dense induction | `induceDense` | `induce_basis` | 76.938 | 1.372 | 56.08× |
| Dense reconstruction subset | `splitDotRowsNative` | `induce_basis (inclusive)` | 54.711 | 1.372 | 39.88× |
| WHIR later messages + folds | `round + fold (production; lanes/OOD excluded)` | `SumcheckProver::fold (fused)` | 118.045 | 2.248 | 52.52× |
| Bus GKR | `proveGkr` | `prove_product_triple` | 3,099.849 | 95.318 | 32.52× |
| Bus message subset | `roundTailWordLoop` | `round_message_scalar + fold_and_message_scalar closures` | 1,916.119 | 91.257 | 21.00× |
| Table constraints | `proveTables` | `constraints::prove` | 211.811 | 13.547 | 15.63× |
| Keccak layers | `proveLayerM (specialized)` | `prove_layer` | 7,127.810 | 400.173 | 17.81× |
| Keccak early tensor/cofactor subset | `earlyValues` | `prove_layer (inclusive)` | 1,171.498 | 400.173 | 2.93× |

The sparse setup map is `sparseInductionPlan` against `AdditiveNttF64::standard`; Rust also uses the latter for other transforms, so its all-call total is a conservative denominator. Lean retains full-domain twiddle and multiplier arrays. Rust retains compact normalized subspace rows and three byte subset-sum tables per row. Lean's occupied stages use full-domain storage and per-stage occupied block lists; Rust's two sparse passes use occupied 1024-element windows and 16-column strips. Both use the same density dispatch criterion.

Dense induction maps to Rust's `induce_basis`. Both use split low/high tensors. Rust transposes low tensors, pads queries to eight, packs high-scaled extension weights in `Weights8`, and defers dot-product reduction. Lean's `splitDotRowsNative` computes separate base-field limb dots with query-major low tensors. `inductionFactors` evaluates cached polynomial prefixes separately; Rust's `normalized_sks_at` advances the subspace recurrence once per query.

Bus GKR maps `proveGkr` to `prove_product_triple`; Lean's `roundTailWordLoop` maps to the scalar message and fused fold/message closures. Rust additionally tracks identity-row runs and packs eight lanes. Table constraints map `proveTables` to `constraints::prove`; both group columns, delay joins, and transmit endpoint-compressed messages. Keccak maps the specialized native `proveLayerM` to `prove_layer`; the native `earlyValues` subset constructs the early ternary tensors and cofactors. Function inlining prevents assigning every Rust source helper an independent instruction count; the emitted enclosing symbols are the comparison boundaries.

## Phase baseline

These existing repeated or counter-marked phase captures give the production-workload context. PCS uses complete SET/Fibonacci proofs; bus uses Fibonacci N=50,000; Keccak uses the active fixture. Their sizes differ from the combined SET/Fibonacci function capture above. Counts are millions of user instructions.

| Phase | Lean M | Rust M | Lean / Rust | Evidence |
| --- | ---: | ---: | ---: | --- |
| SET WHIR induction | 372.400 | 5.354 | 69.56× | PCS gate; [Rust comparison](pcs-frontier-induction.json) |
| Fibonacci WHIR induction | 373.893 | 5.327 | 70.19× | PCS gate; [Rust comparison](pcs-frontier-induction.json) |
| SET later WHIR rounds | 36.463 | 1.136 | 32.10× | PCS gate; [Rust comparison](pcs-production.json) |
| Fibonacci later WHIR rounds | 39.914 | 1.136 | 35.14× | PCS gate; [Rust comparison](pcs-production.json) |
| Bus GKR N=50,000 | 6,826.148 | 279.554 | 24.42× | [Repeated bus comparison](../bench/bus-word-table.json) |
| Table constraints N=50,000 | 1,963.328 | 124.249 | 15.80× | [Repeated bus comparison](../bench/bus-word-table.json) |
| Active Keccak GKR | 4,027.690 | 291.411 | 13.82× | [Marked Keccak capture](keccak-gkr-phases-rounds-baseline.json); [Rust comparison](keccak-gkr-benchmark.json) |

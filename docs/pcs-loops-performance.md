# Scalar projection and lane endpoint loops

The isolated [phase records](pcs-loops-phases.json) compare frozen Lean `4e800925169cf2ffebb40cccedff711edb60a52e`, the scalar projection/lane candidate and full native Rust `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Three alternating before/after/Rust repetitions run complete SET and Fibonacci proofs with one worker on CPU 5. Every Lean run checks complete Rust proof-byte identity and certified byte-verifier acceptance. Every Rust run checks all committed binary fixtures and native verification. Counters exclude startup, differential replay and verification. Parent phase counts include their children; the PCS parent counts its nested marks once. Host load prevents wall-time claims.

The isolated PCS comparison uses CompPoly `5f494a0ffa3913ee41fd1ed2535351c2e1f38d3f` in both consumers. The integrated comparison below includes the shared main NTT/Merkle and rounds changes and converges both consumers on CompPoly `08a61676ebfa2eaea20538d841275bbaef82bc1f`. This pass changes shared PCS algorithms and production array access. Rust uses its complete native build, including PCLMUL; Lean C uses `-march=native`. The raw records retain manifests, fixture/binary/source hashes and complete conformance output. `python3 scripts/profile-pcs-comparison.py OUTPUT.json BEFORE_BINARY` repeats the matched comparison after building `proverStages` and the pinned native Rust reference.

## Production function map

The [before](pcs-loops-functions-before.json) and [integrated after](pcs-loops-integrated-functions.json) records sum inclusive Callgrind instructions over the marked Basis/lane intervals of SET plus Fibonacci. These are function aggregates, not disjoint hardware-counter phases. Runtime handlers affected by instrumentation-boundary counter wraparound are excluded from the diagnostic hot lists. Target-function counts remain unmodified.

| Function | Lean before M | Lean after M | Native Rust M | Before / Rust | After / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Projection | 1,789.490 | 738.284 | 170.465 | 10.50× | 4.33× |
| Lane folds | 63.243 | 28.634 | 2.545 | 24.85× | 11.25× |
| Standalone lane messages | 91.226 | 6.759 | 2.158 | 42.27× | 3.13× |
| Final survivors, weights and message | 372.560 | 372.580 | 20.264 | 18.39× | 18.39× |

The integrated profile includes both merged main updates and CompPoly `08a61676`. The [isolated after profile](pcs-loops-functions-after.json) holds those other implementations fixed.

Rust's `Terms::project` uses carry-less mixed dots for point patterns and F2-linear subset-sum lookup/XORs for the ring. `tensorWindowMatrixScalar` uses contiguous `uget` source/weight reads and six unreduced scalar accumulators; generated C allocates the point-dot result after its loop. Its high-block extension contractions defer reduction to the output. The point-matrix aggregate falls from 699.593M to 260.601M instructions.

`TensorRing` shares low-window subset-sum tables across high blocks, matching the ten-bit low/high factorization of the production Basis. `WindowFold` transposes retained physical source intervals directly into the lookup fold, avoiding the intermediate word-vector copy. Complete 64-word padding retains its source buffer. The lookup/XOR algorithm handles partial low blocks and zero high coefficients; kernel refinements identify all 192 binary columns with the complete ring projection.

`PcsBasisMachine` reads blocked lane endpoints through proved machine addresses and `uget` loads. Messages visit each pair once and retain twelve scalar unreduced accumulators for the two coefficients. Folds retain the source arrays and construct only their output vectors. Each fold output still requires its own polynomial reduction. Fold outputs remain boxed extension records, and the final survivor/weight kernel remains about 18.4× native Rust. These residual costs keep the complete lane phase above the common 5× target; projection and standalone messages are below it.

## Production phases

Values are three-run median millions of user instructions. Lean's OOD/grinding records are retained in the raw data; Rust includes that work within the PCS parent. These isolated measurements hold commitments, NTT, bus, table and Keccak implementations fixed. The integrated measurements separately include the upstream commitment/NTT changes.

### SET

| Phase | Lean before M | Lean after M | Native Rust M | Before / Rust | After / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 3,552.001 | 3,552.026 | 155.398 | 22.86× | 22.86× |
| Bus | 785.815 | 785.825 | 80.974 | 9.70× | 9.70× |
| Table sumcheck | 40.762 | 40.762 | 5.496 | 7.42× | 7.42× |
| Keccak GKR | 2,551.977 | 2,551.944 | 217.615 | 11.73× | 11.73× |
| PCS opening (inclusive) | 6,642.457 | 6,072.806 | 502.189 | 13.23× | 12.09× |
| Ring switching | 2.468 | 2.468 | 0.850 | 2.90× | 2.90× |
| Basis | 1,212.598 | 720.477 | 88.809 | 13.65× | 8.11× |
| Initial lanes | 296.395 | 236.524 | 12.511 | 23.69× | 18.91× |
| Extension commitment | 2,045.828 | 2,045.834 | 101.019 | 20.25× | 20.25× |
| Authentication | 26.965 | 26.959 | 50.609 | 0.53× | 0.53× |
| Induction | 338.767 | 338.751 | 5.354 | 63.27× | 63.27× |
| Introductions | 24.347 | 18.363 | 1.087 | 22.40× | 16.90× |
| Later scalar rounds | 19.946 | 14.364 | 1.138 | 17.53× | 12.62× |
| Terminal level | 3.812 | 3.777 | 3.304 | 1.15× | 1.14× |

### FIBONACCI

| Phase | Lean before M | Lean after M | Native Rust M | Before / Rust | After / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 3,622.996 | 3,622.981 | 155.464 | 23.30× | 23.30× |
| Bus | 858.210 | 858.234 | 94.175 | 9.11× | 9.11× |
| Table sumcheck | 59.744 | 59.743 | 8.232 | 7.26× | 7.26× |
| Keccak GKR | 2,552.114 | 2,552.097 | 217.721 | 11.72× | 11.72× |
| PCS opening (inclusive) | 7,064.136 | 6,434.863 | 532.010 | 13.28× | 12.10× |
| Ring switching | 2.467 | 2.467 | 0.849 | 2.91× | 2.91× |
| Basis | 1,311.141 | 752.745 | 88.671 | 14.79× | 8.49× |
| Initial lanes | 297.481 | 238.291 | 12.311 | 24.16× | 19.36× |
| Extension commitment | 2,048.334 | 2,048.274 | 101.020 | 20.28× | 20.28× |
| Authentication | 27.032 | 27.051 | 52.053 | 0.52× | 0.52× |
| Induction | 340.030 | 340.027 | 5.327 | 63.83× | 63.83× |
| Introductions | 22.258 | 18.352 | 1.087 | 20.49× | 16.89× |
| Later scalar rounds | 18.460 | 14.814 | 1.139 | 16.21× | 13.01× |
| Terminal level | 3.803 | 3.775 | 3.195 | 1.19× | 1.18× |

## Arithmetic kernels

The BF64 and extension arithmetic implementations are unchanged by this pass. These retained measurements come from the [scalar arithmetic report](pcs-fused-performance.md#arithmetic-kernels), with full native Rust as the reference. Dot values are instructions per product; other values are instructions per operation. Production high-block sums use deferred reduction. The independently reduced E-dot benchmark remains a reference, and scalar fold outputs retain their necessary individual reductions.

| Kernel | Lean instructions | Native Rust instructions | Lean / Rust |
| --- | ---: | ---: | ---: |
| K dependent multiply | 17.01 | 9.00 | 1.89× |
| K independent multiply | 5.76 | 8.33 | 0.69× |
| E multiply | 81.01 | 53.00 | 1.53× |
| K/E multiply | 48.10 | 41.02 | 1.17× |
| K square | 18.01 | 20.00 | 0.90× |
| K inverse | 1,217.94 | 747.20 | 1.63× |
| K Frobenius | 167.08 | 139.02 | 1.20× |
| E square | 50.09 | 58.02 | 0.86× |
| E q-Frobenius | 27.01 | 9.00 | 3.00× |
| E deferred dot | 64.61 | 36.70 | 1.76× |
| E independently reduced dot reference | 249.24 | 66.25 | 3.76× |

## Integrated production phases

The [integrated records](pcs-loops-integrated-phases.json) repeat all 18 alternating complete-proof comparisons after merging CompStark and both LeanVM main updates. Every Lean proof matches Rust byte for byte and passes certified verification; every native Rust proof is accepted and matches all committed binary fixtures. These tables include the upstream NTT, generated-Merkle, induction and round-fusion changes; those gains belong to their separate implementations. Values are three-run medians of millions of user instructions, with one worker on CPU 5. PCS includes its child phases.

The final shared dependency is gated `b481c101`, and CompPoly is `08a61676ebfa2eaea20538d841275bbaef82bc1f` in both consumers. Final manifests, source hashes and executable hashes are retained with the measurement metadata.

### SET

| Phase | Lean before M | Lean integrated M | Native Rust M | Before / Rust | Integrated / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 3,552.025 | 692.648 | 155.398 | 22.86× | 4.46× |
| Bus | 785.831 | 785.185 | 80.955 | 9.71× | 9.70× |
| Table sumcheck | 40.762 | 40.770 | 5.485 | 7.43× | 7.43× |
| Keccak GKR | 2,551.943 | 2,551.832 | 217.645 | 11.73× | 11.72× |
| PCS opening (inclusive) | 6,642.450 | 4,341.047 | 502.163 | 13.23× | 8.64× |
| Ring switching | 2.468 | 2.468 | 0.849 | 2.91× | 2.91× |
| Basis | 1,212.598 | 720.504 | 88.815 | 13.65× | 8.11× |
| Initial lanes | 296.395 | 236.523 | 12.511 | 23.69× | 18.91× |
| Extension commitment | 2,045.825 | 396.858 | 101.020 | 20.25× | 3.93× |
| Authentication | 26.964 | 26.944 | 50.578 | 0.53× | 0.53× |
| Induction | 338.764 | 239.527 | 5.354 | 63.27× | 44.74× |
| Introductions | 24.344 | 22.172 | 1.087 | 22.40× | 20.40× |
| Later scalar rounds | 19.945 | 14.796 | 1.138 | 17.52× | 13.00× |
| Terminal level | 3.812 | 3.781 | 3.306 | 1.15× | 1.14× |

### FIBONACCI

| Phase | Lean before M | Lean integrated M | Native Rust M | Before / Rust | Integrated / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 3,622.980 | 693.037 | 155.464 | 23.30× | 4.46× |
| Bus | 858.221 | 857.661 | 94.174 | 9.11× | 9.11× |
| Table sumcheck | 59.742 | 59.741 | 8.226 | 7.26× | 7.26× |
| Keccak GKR | 2,552.098 | 2,552.022 | 217.802 | 11.72× | 11.72× |
| PCS opening (inclusive) | 7,063.984 | 4,699.364 | 532.010 | 13.28× | 8.83× |
| Ring switching | 2.467 | 2.468 | 0.849 | 2.91× | 2.91× |
| Basis | 1,311.038 | 752.733 | 88.666 | 14.79× | 8.49× |
| Initial lanes | 297.449 | 238.271 | 12.312 | 24.16× | 19.35× |
| Extension commitment | 2,048.262 | 396.857 | 101.020 | 20.28× | 3.93× |
| Authentication | 27.031 | 26.966 | 52.053 | 0.52× | 0.52× |
| Induction | 340.031 | 241.408 | 5.328 | 63.82× | 45.31× |
| Introductions | 22.256 | 22.163 | 1.087 | 20.48× | 20.39× |
| Later scalar rounds | 18.460 | 13.890 | 1.139 | 16.21× | 12.20× |
| Terminal level | 3.803 | 3.775 | 3.196 | 1.19× | 1.18× |

## Validation and gates

CompStark’s standalone `lake test` and 116-entry pre-push gate pass at `b481c101`. LeanVM’s complete `lake test` passes with that immutable dependency: proof-library and axiom audits, compiled witness/PCS/bus/table/Keccak/guest-reader regressions, complete proof-byte identity, certified verification and the 48-entry gate. Every Lean/Lake invocation runs in a 12 GiB systemd scope. No externs, axioms or compiler-trusted proofs are added.

The [gate records](pcs-loops-gates.json) retain published main bounds, three-run measurements and the ratchets. No existing instruction bound is raised above main. Unchanged phase bounds retain main’s records; reduced bounds use the measured medians and the gate’s variation policy. The final gate also checks its baseline against published main using main’s tolerances.

| LeanVM gate phase | Main instructions | Final bound | Final / main |
| --- | ---: | ---: | ---: |
| SET basis | 1,212,618,858 | 720,602,502 | 0.594 |
| SET lanes | 296,403,530 | 236,528,614 | 0.798 |
| SET folds | 15,182,147 | 14,810,825 | 0.976 |
| FIBONACCI basis | 1,311,222,534 | 752,832,153 | 0.574 |
| FIBONACCI lanes | 297,427,609 | 238,276,352 | 0.801 |
| FIBONACCI folds | 14,144,970 | 14,144,970 | 1.000 |

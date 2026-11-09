# Scalar dots and fused projected PCS

The [complete phase records](pcs-fused-phases.json) compare frozen Lean `a211ede`, the fused projected opener, and unchanged leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Three alternating repetitions run each complete SET and Fibonacci proof with one worker on CPU 5. Every proof is byte-identical to the committed Rust fixture; every Lean proof passes the certified byte verifier and every Rust proof passes native verification. The records retain binary hashes, manifests, counters and complete conformance output. The raw `software` engine key denotes the pre-change CLMUL executable. Rust uses `-C target-cpu=native`, including PCLMUL, and Lean C uses `-march=native`.

The committed production adapter is `b4facfb9dcbfb0f8c723201dcb2bea5ffadd9fb8`, with CompStark `9803313c9974a1a7f06728c8e4dae53fa45c16a0`. Measurements were taken from the working sources on the recorded base revision; their recorded source hashes match the committed implementation. The immutable dependency location and report metadata were finalized afterwards.

The before pin is CompPoly `50601b6` with CompStark `2b79a572`; the scalar-dot pin is CompPoly `5f494a0`. Both final consumers select that same CompPoly revision. The [function records](pcs-fused-functions-after.json) retain hashes of every shared PCS source and the production adapter. [Projected opening performance](pcs-projected-performance.md#scalar-accumulation-and-fused-survivors) maps the functions to Rust and explains the inclusive scopes.

Counts below are medians of millions of user instructions. PCS opening contains its child rows, which must not be added to the parent. Witness execution, transcript seeding, conformance replay and verifier execution are outside these phase intervals. Lean's separate OOD/grinding records remain in the raw data; Rust includes that work in the PCS parent. Host load prevents wall-time conclusions.

## SET production phases

| Phase | Lean before M | Lean fused M | Native Rust M | Before / Rust | Fused / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 3,552.024 | 3,552.009 | 155.398 | 22.86× | 22.86× |
| Bus | 785.888 | 785.825 | 80.949 | 9.71× | 9.71× |
| Table sumcheck | 40.762 | 40.762 | 5.497 | 7.42× | 7.42× |
| Keccak GKR | 2,552.453 | 2,552.014 | 217.661 | 11.73× | 11.72× |
| PCS opening (inclusive) | 7,456.314 | 6,642.435 | 502.204 | 14.85× | 13.23× |
| Ring switching | 2.468 | 2.468 | 0.850 | 2.90× | 2.90× |
| Basis | 1,856.877 | 1,212.586 | 88.816 | 20.91× | 13.65× |
| Initial lanes | 465.954 | 296.422 | 12.511 | 37.24× | 23.69× |
| Extension commitment | 2,045.900 | 2,045.873 | 101.020 | 20.25× | 20.25× |
| Authentication | 26.966 | 26.965 | 50.612 | 0.53× | 0.53× |
| Induction | 338.768 | 338.762 | 5.354 | 63.27× | 63.27× |
| Introductions | 24.344 | 24.342 | 1.087 | 22.40× | 22.40× |
| Later scalar rounds | 19.945 | 19.946 | 1.138 | 17.53× | 17.53× |
| Terminal level | 3.810 | 3.810 | 3.305 | 1.15× | 1.15× |

## FIBONACCI production phases

| Phase | Lean before M | Lean fused M | Native Rust M | Before / Rust | Fused / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 3,622.972 | 3,622.968 | 155.464 | 23.30× | 23.30× |
| Bus | 858.171 | 858.165 | 94.175 | 9.11× | 9.11× |
| Table sumcheck | 59.742 | 59.742 | 8.229 | 7.26× | 7.26× |
| Keccak GKR | 2,552.302 | 2,552.173 | 217.791 | 11.72× | 11.72× |
| PCS opening (inclusive) | 8,080.174 | 7,064.018 | 532.022 | 15.19× | 13.28× |
| Ring switching | 2.467 | 2.467 | 0.849 | 2.91× | 2.91× |
| Basis | 2,157.363 | 1,311.100 | 88.671 | 24.33× | 14.79× |
| Initial lanes | 467.650 | 297.449 | 12.311 | 37.99× | 24.16× |
| Extension commitment | 2,048.275 | 2,048.322 | 101.021 | 20.28× | 20.28× |
| Authentication | 27.042 | 27.031 | 52.053 | 0.52× | 0.52× |
| Induction | 339.969 | 340.025 | 5.334 | 63.74× | 63.75× |
| Introductions | 22.246 | 22.256 | 1.088 | 20.45× | 20.46× |
| Later scalar rounds | 18.462 | 18.460 | 1.139 | 16.21× | 16.21× |
| Terminal level | 3.802 | 3.802 | 3.196 | 1.19× | 1.19× |

## Arithmetic kernels

The [CompPoly scalar-dot report](https://github.com/mitschabaude-bot/CompPoly/blob/5f494a0/docs/bench-bf64-clmul.md#scalar-deferred-dot-accumulation) records three alternating native-counter repetitions and five A/B rounds with matching sinks and no suspect rows. Values are instructions per operation; dot values are per product and exclude setup. The scalar dot retains ten unreduced `UInt64` accumulators and a machine loop index. Generated C and native instructions show scalar updates and machine-offset loads, with the result allocated once after the loop.

| Kernel | Lean before instructions/product | Lean scalar instructions/product | Native Rust instructions/product | Scalar / Rust |
| --- | ---: | ---: | ---: | ---: |
| K dependent multiply | 17.01 | 17.01 | 9.00 | 1.89× |
| K independent multiply | 5.76 | 5.76 | 8.33 | 0.69× |
| E multiply | 81.01 | 81.01 | 53.00 | 1.53× |
| K/E multiply | 48.09 | 48.10 | 41.02 | 1.17× |
| K square | 18.01 | 18.01 | 20.00 | 0.90× |
| K inverse | 1,217.94 | 1,217.94 | 747.20 | 1.63× |
| K Frobenius | 167.12 | 167.08 | 139.02 | 1.20× |
| E square | 50.09 | 50.09 | 58.02 | 0.86× |
| E q-Frobenius | 27.01 | 27.01 | 9.00 | 3.00× |
| E deferred dot | 385.41 | 64.61 | 36.70 | 1.76× |
| E reduced dot | 249.24 | 249.24 | 66.25 | 3.76× |

The deferred dot meets its 2× native target. Basis and initial lanes improve by approximately 35–39% and 36%, respectively, but remain above the common 5× phase target. Lane folding, tensor coefficient preparation and scalar buffer traversal remain visible costs; arithmetic-kernel parity does not establish phase parity.

## Validation and gates

The refinements identify every projected coefficient, both survivor vectors, reconstructed weights and both residual-message coefficients with the reference definitions. The shared gate measures tensor-plan preparation and fused survivors separately and compares complete weights/messages outside the counters. The [LeanVM gate samples](pcs-fused-gate.json) retain the three-run workload measurements used to ratchet its baseline.

The immutable-pin `lake test` passes the complete test library and axiom audit, native witness/PCS/bus/table/Keccak/guest-reader regressions, both complete-proof byte comparisons, certified byte verification and the 48-entry instruction gate. CompStark’s standalone `lake test` and its 112-entry pre-push gate pass. Every Lean/Lake process runs under a 12 GiB systemd scope. The gate ratchets retain the measured three-run medians without changing the tolerance policy.

| LeanVM gate entry | Before instructions | Fused instructions | Fused / before |
|---|---:|---:|---:|
| `pcs-set/basis` | 1,856,109,517 | 1,212,690,283 | 0.653 |
| `pcs-set/lanes` | 465,942,642 | 296,420,685 | 0.636 |
| `pcs-fibonacci/basis` | 2,157,139,554 | 1,311,252,381 | 0.608 |
| `pcs-fibonacci/lanes` | 467,655,695 | 297,486,002 | 0.636 |

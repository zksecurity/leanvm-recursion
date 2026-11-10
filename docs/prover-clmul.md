# Carry-less multiplication in the complete prover

The [raw records](prover-clmul.json) compare the frozen software adapter based on `9680345`, the merged CLMUL adapter at `0fc64fc`, and unchanged native leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. The software executable pins CompPoly `f2fab06` and CompStark `56e59c8f`; the CLMUL executable pins CompPoly `50601b6` and gated CompStark `2b79a572`. Both manifests, binary hashes, counter-source hashes, revision identifiers and complete verification output are retained in the records. The after column includes the merged structural point-pattern and deferred-lane implementation, so the complete-prover comparison measures their combined effect with CLMUL. The [shared kernel gate](https://github.com/zksecurity/CompStark/blob/2b79a572/docs/clmul-kernels.md) separately compares the shared implementation against `56e59c8f`.

Three alternating repetitions run complete SET and Fibonacci proofs on CPU 5 of the Ryzen 7 3700X with one worker, holding the shared benchmark lock. Rust uses `-C target-cpu=native`, including PCLMUL; Lean C uses `-march=native`. Every run must regenerate the complete committed proof bytes. Counts below are medians of millions of user instructions. Host load is recorded per sample; cycle counts and boundary elapsed times are diagnostic. These fixtures do not establish performance on the larger aggregation parent node.

PCS opening includes its child rows, which must not be added to the parent. The named phases exclude witness execution, transcript seeding, conformance checks and verifier execution. Lean records OOD and grinding separately inside PCS; Rust includes their work in its PCS parent interval. The full-size program serialization and seed hash remain separate workloads in the instruction gate.

## SET production phases

| Phase | Lean software M | Lean CLMUL M | Native Rust M | Before / Rust | After / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 3,554.395 | 3,552.023 | 155.399 | 22.87× | 22.86× |
| Bus | 1,937.137 | 785.837 | 80.969 | 23.92× | 9.71× |
| Table sumcheck | 85.228 | 40.762 | 5.491 | 15.52× | 7.42× |
| Keccak GKR | 4,020.874 | 2,551.917 | 217.682 | 18.47× | 11.72× |
| PCS opening (inclusive) | 9,838.813 | 7,456.198 | 502.207 | 19.59× | 14.85× |
| Ring switching | 6.814 | 2.468 | 0.850 | 8.02× | 2.90× |
| Basis | 2,999.569 | 1,856.767 | 88.820 | 33.77× | 20.90× |
| Initial lanes | 1,600.563 | 465.939 | 12.512 | 127.93× | 37.24× |
| Extension commitment | 2,048.792 | 2,045.848 | 101.020 | 20.28× | 20.25× |
| Authentication | 26.960 | 26.964 | 50.607 | 0.53× | 0.53× |
| Induction | 372.412 | 338.768 | 5.355 | 69.54× | 63.26× |
| Introductions | 37.850 | 24.343 | 1.088 | 34.80× | 22.38× |
| Later scalar rounds | 36.455 | 19.945 | 1.139 | 32.01× | 17.51× |
| Terminal level | 12.135 | 3.812 | 3.306 | 3.67× | 1.15× |

## FIBONACCI production phases

| Phase | Lean software M | Lean CLMUL M | Native Rust M | Before / Rust | After / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 3,625.392 | 3,622.974 | 155.464 | 23.32× | 23.30× |
| Bus | 2,186.530 | 858.197 | 94.161 | 23.22× | 9.11× |
| Table sumcheck | 126.627 | 59.742 | 8.227 | 15.39× | 7.26× |
| Keccak GKR | 4,020.888 | 2,552.085 | 217.791 | 18.46× | 11.72× |
| PCS opening (inclusive) | 10,748.391 | 8,080.225 | 532.008 | 20.20× | 15.19× |
| Ring switching | 6.813 | 2.467 | 0.849 | 8.03× | 2.91× |
| Basis | 3,552.246 | 2,157.321 | 88.671 | 40.06× | 24.33× |
| Initial lanes | 1,623.264 | 467.676 | 12.311 | 131.85× | 37.99× |
| Extension commitment | 2,048.749 | 2,048.376 | 101.020 | 20.28× | 20.28× |
| Authentication | 27.026 | 27.045 | 52.048 | 0.52× | 0.52× |
| Induction | 373.894 | 339.973 | 5.328 | 70.18× | 63.81× |
| Introductions | 40.264 | 22.249 | 1.087 | 37.04× | 20.47× |
| Later scalar rounds | 39.903 | 18.463 | 1.138 | 35.05× | 16.22× |
| Terminal level | 12.144 | 3.802 | 3.196 | 3.80× | 1.19× |

## CLMUL on the projected Basis and lane baseline

The [projected baseline](pcs-projected-final.json) already includes the structural Basis and survivor-lane port. Its three-run phase medians isolate the additional improvement relative to that merged main implementation. The native Rust denominator is the fresh matched median from the complete-prover records above.

| Fixture | Phase | Projected software M | Projected CLMUL M | Native Rust M | Before / Rust | After / Rust |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| set | basis | 2,150.073 | 1,856.767 | 88.820 | 24.21× | 20.90× |
| set | lanes | 663.220 | 465.939 | 12.512 | 53.01× | 37.24× |
| fibonacci | basis | 2,581.962 | 2,157.321 | 88.671 | 29.12× | 24.33× |
| fibonacci | lanes | 670.624 | 467.676 | 12.311 | 54.47× | 37.99× |

Basis and initial lanes remain above the five-times native Rust target. The [matched CompPoly kernel report](https://github.com/mitschabaude-bot/CompPoly/blob/50601b6/docs/bench-bf64-clmul.md) places dependent base multiplication at 1.89× Rust and cubic multiplication at 1.53×, but its packed deferred dot remains at 10.50×. Scalar-kernel parity does not imply phase parity.

`lake build LeanVmSecurityTests proverStages fastWitnessTests pcsTests busTests keccakGkrTests guestReaderTests verifierBench commitSetupBench extractionKernels` and `lake test` pass under the 12 GiB systemd scope. The imported axiom audit passes. Both complete proofs are byte-identical to Rust and accepted by the certified byte verifier. The instruction gate retains three-run medians for all 48 entries, including bus, table sumcheck and Keccak GKR for both fixtures, at its standard 0.5% tolerance. Leanvm and CompStark retain the same CompPoly commit, `50601b6`.

## Counter provenance

The [process-counter audit](prover-counter-audit.md) confirms that these Rust phase denominators include all process threads; their ratios remain valid for the recorded Lean revisions. It supplies the current SET/Fibonacci comparison and separate native grinding/OOD counts. The archived standalone 1.26× grinding comparison in CompStark lacks verified native dependency flags and worker-count provenance; the audit replaces its denominator.

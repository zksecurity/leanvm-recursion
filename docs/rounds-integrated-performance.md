# Integrated structural rounds ports

The integrated tree merges LeanVM main `4e80092` and uses CompStark `9803313c9974a1a7f06728c8e4dae53fa45c16a0` with CompPoly `5f494a0ffa3913ee41fd1ed2535351c2e1f38d3f`. Rust is the full native build of leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Counts are millions of user instructions with one worker. Host load precludes wall-time conclusions.

The sparse port uses normalized byte subset rows and occupied windows/strips; dense induction uses transposed low tensors, eight-query padding, paired high-scaled weights and deferred reduction. Later WHIR rounds fuse restriction with the next message. Bus GKR retains identity intervals and transposed eight-lane closures. Table constraints use eight-row factors and canonical greedy edge grouping. Keccak retains shared physical rows, repeated endpoint runs, transposed eight-position closures and local fused restriction/message passes. Every production replacement has complete-output equality theorems. The carry-less multiplication comes from the separately published CompPoly implementation; this rounds pass adds no extern.

## Function counts

[The complete function capture](rounds-integrated-functions.json) checks complete SET and Fibonacci proofs in both engines. Every Lean proof is byte-identical to Rust and passes the certified byte verifier. Inclusive rows overlap and must not be added. The later-WHIR row excludes initial Basis/lane rounds and OOD work through caller stacks and includes the terminal restriction. The sparse Rust denominator covers its window/strip closures and excludes setup/scatter/collapse, as in [the function map](rounds-function-map.md).

| Work | Lean M | Native Rust M | Lean / Rust |
| --- | ---: | ---: | ---: |
| Sparse induction | 445.822 | 7.424 | 60.05× |
| Dense induction | 40.241 | 1.372 | 29.33× |
| Later WHIR messages and folds | 42.411 | 2.246 | 18.88× |
| Bus GKR | 1,736.642 | 95.307 | 18.22× |
| Table constraints | 127.330 | 13.569 | 9.38× |
| Keccak layers | 6,692.634 | 400.245 | 16.72× |

## Phase counts

The complete-proof phases use the three-run [instruction gate](../bench/perf-baseline.json), with native Rust medians from [the complete PCS comparison](pcs-fused-phases.json). The independent [N=50,000 Bus capture](rounds-integrated-bus-phases.json) runs three alternating repeats and checks all complete transcript bytes; it snapshots both executables and records their hashes. The complete-proof Rust phase medians come from the recorded native binary in the PCS capture; its observer supports nested phase labels. The function capture uses the original native harness with the same pinned prover modules. The complete Bus phase includes GKR. Workload and function boundaries differ, so phase and function rows are not additive.

| Work | Lean M | Native Rust M | Lean / Rust |
| --- | ---: | ---: | ---: |
| SET WHIR induction | 239.815 | 5.354 | 44.79× |
| FIBONACCI WHIR induction | 241.771 | 5.334 | 45.33× |
| SET Later WHIR folds | 15.214 | 1.138 | 13.37× |
| FIBONACCI Later WHIR folds | 14.190 | 1.139 | 12.46× |
| SET Keccak reduction | 3,567.995 | 217.661 | 16.39× |
| FIBONACCI Keccak reduction | 3,566.391 | 217.791 | 16.38× |
| N=50,000 complete Bus | 6,509.549 | 556.363 | 11.70× |
| N=50,000 Bus GKR | 4,004.300 | 279.532 | 14.33× |
| N=50,000 table constraints | 2,196.688 | 124.269 | 17.68× |

## Phase changes against the rounds baseline

The baseline phases are recorded in [the original map](rounds-function-map.md#phase-baseline) and its cited captures. These changes include the published hardware field kernel and merged PCS work as well as the structural ports. The complete-proof Keccak phase has no matching baseline in that map; its independent active/heavy comparison is recorded separately below.

| Phase | Baseline Lean M | Integrated Lean M | Change |
| --- | ---: | ---: | ---: |
| SET WHIR induction | 372.400 | 239.815 | -35.60% |
| FIBONACCI WHIR induction | 373.893 | 241.771 | -35.34% |
| SET Later WHIR folds | 36.463 | 15.214 | -58.27% |
| FIBONACCI Later WHIR folds | 39.914 | 14.190 | -64.45% |
| N=50,000 complete Bus | 10,463.916 | 6,509.549 | -37.79% |
| N=50,000 Bus GKR | 6,826.148 | 4,004.300 | -41.34% |
| N=50,000 table constraints | 1,963.328 | 2,196.688 | +11.89% |

The N=50,000 table phase regresses despite the lower table function count on the smaller complete-proof fixtures. This is a workload-dependent result, not an improvement claim for that phase.

Full `lake test`, byte identity, certified acceptance, the axiom audit, the three-run baseline update and the final gate pass on the integrated tree. The ports do not meet the ≤5× instruction target, and no Lean limitation is claimed. The shared-row Keccak function port increases instructions relative to the preceding CLMUL function capture; [the detailed Keccak capture](rounds-function-map.md#shared-row-keccak-restrictions-and-messages) records that regression and the independent active/heavy phase breakdown.

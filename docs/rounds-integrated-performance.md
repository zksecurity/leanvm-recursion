# Structural rounds ports without main regressions

The measured branch includes published LeanVM main `f95c7b25d35879e75d54bbe8dfe577d9a832a64f`, CompStark `6b29d07212c2d891bf9b31fb0ca3c4b036490a86` and CompPoly `08a61676ebfa2eaea20538d841275bbaef82bc1f`. Sparse induction retains compact byte-subset rows and occupied windows/strips; dense induction retains transposed low tensors, eight-query padding, paired weights and deferred reduction. Continuing WHIR rounds retain fused restriction and next-message computation. Production Bus GKR, table constraints, Keccak and scalar fold arithmetic use main's implementations. Terminal induction uses main's scalar dense kernel; nonterminal dense induction uses the packed kernel. The equality proofs for the retained production replacements remain kernel-checked. This pass adds no externs.

## Comparison with main

The three-run branch medians below compare every entry with `origin/main:bench/perf-baseline.json`. Main's tolerance controls acceptance independently of the branch tolerance. All 48 entries pass. Baseline updates reject missing phases and increases beyond main's tolerance before writing the baseline. The test gate also compares measured counts directly with main. The guard rejects all eight regressing entries in the `37b1e64` capture and leaves the baseline unchanged; main-equivalent data passes.

| Gate entry | Main M | Branch M | Change | Main tolerance | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| verifier/proof | 500.273 | 500.273 | +0.000% | 0.50% | PASS |
| verifier/merkle-sibling | 498.801 | 498.800 | -0.000% | 0.50% | PASS |
| verifier/zero-count-root | 174.899 | 174.899 | -0.000% | 0.50% | PASS |
| verifier-fibonacci/proof | 569.721 | 569.746 | +0.004% | 0.50% | PASS |
| verifier-fibonacci/merkle-sibling | 567.960 | 567.974 | +0.002% | 0.50% | PASS |
| verifier-fibonacci/zero-count-root | 204.095 | 204.094 | -0.001% | 0.50% | PASS |
| pcs-set/initial-commit | 692.657 | 692.647 | -0.001% | 0.50% | PASS |
| pcs-set/bus | 785.191 | 785.211 | +0.003% | 0.50% | PASS |
| pcs-set/tables | 40.773 | 40.773 | -0.000% | 0.50% | PASS |
| pcs-set/keccak | 2,551.887 | 2,551.879 | -0.000% | 0.50% | PASS |
| pcs-set/ring | 2.469 | 2.469 | -0.002% | 0.50% | PASS |
| pcs-set/basis | 1,212.724 | 1,212.619 | -0.009% | 0.50% | PASS |
| pcs-set/lanes | 296.404 | 296.404 | -0.000% | 0.50% | PASS |
| pcs-set/commit | 396.888 | 396.884 | -0.001% | 0.50% | PASS |
| pcs-set/ood | 11.930 | 11.934 | +0.032% | 0.50% | PASS |
| pcs-set/grind | 2,637.028 | 2,637.027 | -0.000% | 0.50% | PASS |
| pcs-set/open | 26.951 | 26.951 | -0.000% | 0.50% | PASS |
| pcs-set/induce | 338.302 | 239.694 | -29.148% | 0.50% | PASS |
| pcs-set/introduce | 31.055 | 31.054 | -0.002% | 37.60% | PASS |
| pcs-set/folds | 19.959 | 15.182 | -23.934% | 0.50% | PASS |
| pcs-set/final | 3.816 | 3.807 | -0.228% | 0.50% | PASS |
| pcs-fibonacci/initial-commit | 693.043 | 693.027 | -0.002% | 0.50% | PASS |
| pcs-fibonacci/bus | 857.676 | 857.676 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/tables | 59.748 | 59.748 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/keccak | 2,552.043 | 2,552.038 | -0.000% | 0.50% | PASS |
| pcs-fibonacci/ring | 2.469 | 2.469 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/basis | 1,311.139 | 1,311.223 | +0.006% | 0.50% | PASS |
| pcs-fibonacci/lanes | 297.428 | 297.428 | -0.000% | 0.50% | PASS |
| pcs-fibonacci/commit | 396.888 | 396.888 | -0.000% | 0.50% | PASS |
| pcs-fibonacci/ood | 9.872 | 9.874 | +0.018% | 0.50% | PASS |
| pcs-fibonacci/grind | 2,960.385 | 2,960.365 | -0.001% | 0.50% | PASS |
| pcs-fibonacci/open | 26.968 | 26.970 | +0.008% | 0.50% | PASS |
| pcs-fibonacci/induce | 339.484 | 241.419 | -28.886% | 0.50% | PASS |
| pcs-fibonacci/introduce | 28.989 | 28.987 | -0.008% | 0.50% | PASS |
| pcs-fibonacci/folds | 18.472 | 14.145 | -23.425% | 0.50% | PASS |
| pcs-fibonacci/final | 3.807 | 3.792 | -0.401% | 0.50% | PASS |
| commit-setup/program | 7,485.509 | 7,485.528 | +0.000% | 0.50% | PASS |
| commit-setup/hash | 6,313.102 | 6,313.123 | +0.000% | 0.50% | PASS |
| extraction/inverse | 2,420.820 | 2,420.820 | +0.000% | 0.50% | PASS |
| extraction/candidate-image | 1,914.481 | 1,914.483 | +0.000% | 0.50% | PASS |
| extraction/generic-agreement | 40,301.602 | 40,301.617 | +0.000% | 0.50% | PASS |
| extraction/packed-agreement | 6,845.011 | 6,845.011 | +0.000% | 0.50% | PASS |
| extraction/dense-tensor | 233,568.223 | 233,568.092 | -0.000% | 0.50% | PASS |
| extraction/compressed-tensor | 2,306.817 | 2,306.817 | +0.000% | 0.50% | PASS |
| extraction/field-inner-product | 7,155.087 | 7,155.041 | -0.001% | 0.50% | PASS |
| extraction/word-inner-product | 1,753.894 | 1,753.894 | +0.000% | 0.50% | PASS |
| extraction/index-list | 6,298.331 | 6,298.331 | +0.000% | 0.50% | PASS |
| extraction/index-loop | 3,512.776 | 3,512.776 | +0.000% | 0.50% | PASS |

## Terminal dispatch experiment

[The diagnostic capture](rounds-terminal-dispatch.json), measured against main `4e800925169cf2ffebb40cccedff711edb60a52e`, changes only terminal dense induction after restoring the other main kernels. Both complete proofs retain byte identity and certified acceptance. Generated `PcsNativeDispatch.c` calls `induceSplitRowsPacked` from the packed path and `induceSplitRows` from the scalar path; the terminal-dimension branch selects the scalar path. Generated `PcsNative.c` retains the fused `advanceMNative` specialization in both captures. The extra terminal work comes from the packed induction path, whose padding, weight packing and deferred accumulator setup do not pay off on this small domain. These single-run diagnostic counts identify the dispatch change; the complete table above uses three-run gate medians.

| Terminal phase | Packed dense M | Scalar dense M |
| --- | ---: | ---: |
| SET | 4.354 | 3.804 |
| FIBONACCI | 4.339 | 3.789 |

## Function counts against native Rust

[The fresh function capture](rounds-main-functions.json) checks both complete SET and Fibonacci proofs in each engine. Counts are millions of user instructions with one worker; inclusive functions overlap and must not be added. The dense row sums the disjoint scalar terminal and packed nonterminal calls. The sparse Rust denominator covers its window/strip closures and excludes setup/scatter/collapse. Caller stacks exclude initial lanes and OOD work from the later-WHIR count; nested restrictions already counted by the fused function are excluded.

| Work | Lean M | Native Rust M | Lean / Rust |
| --- | ---: | ---: | ---: |
| Sparse induction | 445.716 | 7.430 | 59.99× |
| Dense induction | 38.955 | 1.372 | 28.39× |
| Later WHIR messages and folds | 42.325 | 2.244 | 18.86× |
| Bus GKR | 881.908 | 95.285 | 9.26× |
| Table constraints | 100.465 | 13.567 | 7.41× |
| Keccak layers | 4,664.139 | 400.157 | 11.66× |

## Phase counts against native Rust

Lean uses the three-run [gate baseline](../bench/perf-baseline.json). Rust uses the three-run full native build in [the complete PCS comparison](pcs-fused-phases.json), with its recorded binary hash and pinned prover revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. The phase-aware Rust observer differs from the function harness; both run the same pinned native prover. These per-fixture phase boundaries differ from the combined function capture. Host load precludes wall-time conclusions.

| Work | Lean M | Native Rust M | Lean / Rust |
| --- | ---: | ---: | ---: |
| SET/bus | 785.211 | 80.949 | 9.70× |
| SET/tables | 40.773 | 5.497 | 7.42× |
| SET/keccak | 2,551.879 | 217.661 | 11.72× |
| SET/induce | 239.694 | 5.354 | 44.77× |
| SET/folds | 15.182 | 1.138 | 13.34× |
| SET/final | 3.807 | 3.305 | 1.15× |
| FIBONACCI/bus | 857.676 | 94.175 | 9.11× |
| FIBONACCI/tables | 59.748 | 8.229 | 7.26× |
| FIBONACCI/keccak | 2,552.038 | 217.791 | 11.72× |
| FIBONACCI/induce | 241.419 | 5.334 | 45.26× |
| FIBONACCI/folds | 14.145 | 1.139 | 12.42× |
| FIBONACCI/final | 3.792 | 3.196 | 1.19× |

Full `lake test`, complete Rust byte identity, certified acceptance, the axiom audit, the three-run update and the final gate pass on this tree. The ≤5× native Rust instruction target remains unmet; no Lean limitation is claimed. The earlier capture files record their own source and binary hashes and are historical measurements, not this production configuration.

# Projected opening performance

The [pre-change records](pcs-projected-baseline.json) measure leanvm `b995d91` against leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Both complete SET and Fibonacci proofs are regenerated and checked against the committed Rust bytes; Lean also checks certified verifier acceptance. All workloads use one worker. Host load exceeds 90, so clocks do not establish wall-time performance.

## Function map

Counts below are inclusive Callgrind instruction references, summed over SET and Fibonacci. Lean's test driver runs the projected kernels twice (its dense differential and the production opener); its totals are divided by two. Rust runs each proof once. Callgrind instruction references and the hardware user-instruction counts in the phase table are distinct measurements. Reproduce the function profile with `python3 scripts/profile-pcs-functions.py OUTPUT.json /path/to/valgrind/bin` after building `proverStages` under the memory scope and generating `.lake/prover-reference` with `tests/rust/generate-prover.py`.

| Work | Lean function | Rust function | Lean M Ir | Rust M Ir | Ratio |
| --- | --- | --- | ---: | ---: | ---: |
| Projection matrix | `projectColumnsContiguous` | `Terms::project` | 5,480.059 | 170.468 | 32.15× |
| Lane folds | `foldMatrix` | `fold_blocks` | 916.537 | 2.542 | 360.56× |
| Final reconstruction | `liftPointBinaryBytes` | `fold_all_lanes (fused)` | 2,144.364 | 20.264 | 105.82× |
| Lane messages | `round` | `round_msg_blocks` | 130.565 | 2.158 | 60.50× |

The projection row includes point windows, binary selections and all witness lanes. Rust groups claims by their low ten factors and projects 64-word transposes through shared byte tables. Lean shares complete point windows but scans every binary column independently. Rust's `fold_blocks` folds only the projected matrices; Lean's `foldMatrix` also folds the full padded witness at every lane round. Rust's final function fuses witness materialization, weight lifting and the residual message, so the reconstruction ratio is a conservative comparison against a larger Rust workload. Lean's `round` includes the residual message, while Rust authors it in that fused function. These two rows describe the fusion mismatch and are not disjoint equivalent subphases.

Additional Lean setup functions cost 286.703 M Ir for `pointBasisWindow` and 198.501 M Ir for `openingBasisCell`; Rust's equality-table construction (`extend_table`) costs 6.197 M Ir and byte-table preparation (`BitFold::new`) 2.652 M Ir. These are components of different setup decompositions, not like-for-like ratios.

## Phase baseline

The phase intervals use the production gate's acknowledged hardware counters. Rust references are the matched three-run medians in [production PCS](pcs-production.md). Counts are millions of user instructions.

| Fixture | Phase | Lean before M | Rust M | Before / Rust |
| --- | --- | ---: | ---: | ---: |
| set | basis | 2,999.532 | 88.816 | 33.77× |
| set | lanes | 1,600.707 | 12.506 | 128.00× |
| fibonacci | basis | 3,552.230 | 88.672 | 40.06× |
| fibonacci | lanes | 1,623.205 | 12.307 | 131.89× |

The phase target is at most 5× Rust for both Basis and initial lanes. The committed baseline precedes implementation changes.

## Carry-less multiplication control

The [arithmetic control records](pcs-hardware-comparison.json) measure the unchanged pinned Rust prover on the same complete SET and Fibonacci fixtures, with one worker and instruction counters around the production Basis and initial Sumcheck spans. Each run reproduces every committed fixture byte and passes Rust verification. The native build uses `-C target-cpu=native`; the second build also disables `avx512f,vpclmulqdq`; the software build additionally disables `pclmulqdq`. The records retain every binary hash and exact instruction count. Counts below are millions of hardware user instructions.

| Fixture | Phase | Native Rust | Wide SIMD disabled | PCLMUL also disabled | Software / native |
| --- | --- | ---: | ---: | ---: | ---: |
| set | basis | 88.812 | 88.805 | 13,489.203 | 151.88× |
| set | lanes | 12.506 | 12.507 | 2,654.848 | 212.28× |
| fibonacci | basis | 88.664 | 88.669 | 13,143.018 | 148.23× |
| fibonacci | lanes | 12.307 | 12.307 | 2,645.999 | 215.00× |

On this AMD Ryzen 7 3700X, disabling the wide SIMD features leaves the instruction counts essentially unchanged. Disabling scalar carry-less multiplication causes the large increase shown above. Native Rust remains the performance target. This control quantifies the hardware arithmetic advantage while algorithm and data-layout costs are assessed separately by the function profile.

## Projected execution

The production opener factors point columns at the low ten-bit boundary, shares each low pattern across claims, and caches projections only on its active high blocks. Ring coordinates share one transposed byte-fold plan over the occupied ring interval. Eight mixed-dot weights use the paired first/second limbs and consecutive third limbs of Rust's `Weights8`; the scalar implementation accumulates unreduced polynomial coordinates and reduces each output coordinate once. The six lane rounds fold the small `P` and `A` matrices. Their challenges contract the retained base witness once, and compact point/ring factors reconstruct the surviving weight.

`combineOpeningBasisTensor_eq` proves complete Basis equality, including every coefficient, projection, witness entry and lift. `factoredLaneRoundsLift_code` identifies the deferred lane result with the reference execution; shared materialization and reconstruction have compiler equality theorems. Compiled tests compare complete projected and dense lane results, all transcript state, every proof byte, and certified verifier acceptance on SET and Fibonacci. The axiom audit checks the imported kernels and production adapter.

The scalar paired layout and deferred reduction reduce arithmetic and repeated witness movement while retaining pure Lean multiplication. Native Rust remains the denominator for the phase target. The diagnostic software Rust build does not change that target. Ring low/high fold fusion and fused reconstruction/message evaluation remain separate opportunities; these measurements do not claim instruction parity or the completion of the 5× target.

## Native function and phase results

The [projected records](pcs-projected-final.json) retain source revisions, binary hashes, complete-proof verification output, inclusive function instruction references, and the three-run production phase gate. The native Rust build uses the pinned source and all native CPU features, including PCLMUL. Function counts sum both fixtures and divide Lean's duplicate differential/production replay by two, as in the baseline. Inclusive rows overlap and cannot be summed.

| Work | Lean function | Rust function | Lean before M Ir | Lean projected M Ir | Native Rust M Ir | Projected / Rust |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Projection matrix | `projectTensorPointWindow` | `Terms::project` | 5,480.059 | 3,639.473 | 170.462 | 21.35× |
| Lane folds | `foldMatrix` | `fold_blocks` | 916.537 | 93.402 | 2.542 | 36.75× |
| Weight reconstruction | `liftTensorPointBinaryScatter` | `fold_all_lanes (fused)` | 2,144.364 | 450.426 | 20.264 | 22.23× |
| Lane messages | `round` | `round_msg_blocks` | 130.565 | 130.580 | 2.158 | 60.51× |

Weight reconstruction excludes survivor-witness contraction, which costs 446.477 M Ir in `materializeWordLanes`. The two operations account for separate parts of Rust's fused `fold_all_lanes` workload. The lane-message row retains the baseline fusion mismatch: Lean includes the residual message, and Rust computes that message in its fused survivor function.

| Fixture | Phase | Lean before M instructions | Lean projected M instructions | Native Rust M instructions | Projected / Rust |
| --- | --- | ---: | ---: | ---: | ---: |
| set | basis | 2,999.532 | 2,150.073 | 88.816 | 24.21× |
| set | lanes | 1,600.707 | 663.220 | 12.506 | 53.03× |
| fibonacci | basis | 3,552.230 | 2,581.962 | 88.672 | 29.12× |
| fibonacci | lanes | 1,623.205 | 670.624 | 12.307 | 54.49× |

The gate ratchets Basis and lanes independently. Both phases improve against the recorded baseline; both remain above 5× native Rust. Wall times are discarded because the host is loaded.

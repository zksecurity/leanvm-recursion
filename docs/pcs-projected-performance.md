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

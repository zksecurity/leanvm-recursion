# GKR closures and shared retained rows

The measured tree includes LeanVM main `14805dba1224802fc535f59b8010303fd49d8bf9`, CompStark `b481c1010d364b0b820ea98eadbf29b9d1a27009` and CompPoly `08a61676ebfa2eaea20538d841275bbaef82bc1f`. All 48 instruction-gate entries pass main's own tolerances. Complete SET and Fibonacci proofs retain every Rust byte and pass the certified verifier. Every compiler replacement has a kernel-checked equality theorem; this change adds no externs.

## Generated C

The rejected shared-row source (`3b98263`) performs a witness-layer lookup and `lean_nat_pow(2, nLog)` inside each of 6,400 `blockWords` callbacks per raw block. Its callback allocates a boxed default word, unboxes the selected word, and its boxed callback wrapper allocates the returned word again. `foldSharedRow` also materializes a boxed scalar array before packing it, and generic row reuse calls its renderer through `lean_apply_1`.

`blockWordsDirect` in `Keccak/SharedTable.lean` captures the layer, stride and base once. Its tail loop copies existing boxed word references directly through `lean_array_get_borrowed`, `lean_inc` and `lean_array_set`; the loop contains no `lean_box_uint64`, `lean_nat_pow` or `lean_apply_*`. Specialized row generation uses three UInt64 accumulation parameters, writes directly to packed storage, and expands shared physical rows once at the pack boundary. The reference definitions remain available to proofs; unused emitted reference symbols are excluded from the hot-path interpretation.

The bus message C loop contains sixteen constructor-allocation sites on main. Eight construct equality operands for derived decidable equality. `equalWords` compares three UInt64 coordinates directly, reducing the loop to eight constructor sites and removing its decidable-equality calls. Four remaining sites construct the final accumulated coefficients; four belong to general interpolation results. Explicit interpolation shift expressions remove the local helper boundary. `foldChildrenFour` specializes the packed fill before compilation, keeping native indices and constant four-column pair addressing in one loop. These are static C call-site counts, not dynamic allocation totals. Actual whole-proof instruction measurements determine acceptance.

## Controlled shared-row experiments

Both complete fixtures check byte identity and certified acceptance in each experiment. The baseline remains unchanged for the regressing experiments. Source and executable hashes and C call-site counts are in [the experiment capture](gkr-closure-experiments.json).

| Shared-row experiment | SET Keccak M | Fibonacci Keccak M |
| --- | ---: | ---: |
| Specialized row cache with boxed render and expansion | 3,110.011 | 3,109.034 |
| Specialized row cache, direct packed render and expansion, three-word byte-map accumulator | 2,932.865 | 2,932.476 |
| Direct shared rows with layer, group count, and base hoisted out of the source-word callback | 2,604.903 | 2,604.797 |
| Hoisted direct boxed-reference source copy | 2,503.118 | 2,503.236 |

## Per-function comparison

Millions of user-space instructions, one worker, complete SET and Fibonacci proofs combined. Entry/return GDB counters include callees; inclusive rows overlap. Main's capture is `9dc35d498118a528beb5778cd2cc1825dd9be845`; all 94 captured bus/Keccak source files match current main byte for byte, CompPoly is unchanged, and the intervening CompStark changes leave sumcheck and Keccak code unchanged. [Main capture](gkr-main-functions.json), [branch capture](gkr-closure-functions.json), [comparison data](gkr-closure-comparison.json).

Rust is the full native build at `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`, with the unchanged executable hash recorded in both captures. Individual Keccak subkernels are inlined into native `prove_layer`, so their native cells are unavailable. The combined bus message/fold row compares Lean's message loop plus child folds with Rust's standalone message and fused fold/message closures; a separate native fold denominator is unavailable.

| Function / phase | Main M | Branch M | Change | Native Rust M | Branch / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Keccak product | 994.982 | 995.004 | +0.00% | — | — |
| Keccak early values | 1,079.436 | 1,079.436 | +0.00% | — | — |
| Keccak retained table | 430.152 | 332.324 | -22.74% | — | — |
| Keccak endpoints | 104.361 | 104.362 | +0.00% | — | — |
| Keccak packed folds | 95.581 | 95.585 | +0.00% | — | — |
| Keccak position rows | 41.422 | 41.422 | +0.00% | — | — |
| Keccak array folds | 38.388 | 38.386 | -0.00% | — | — |
| Keccak layers (inclusive) | 4,664.774 | 4,567.082 | -2.09% | 400.233 | 11.41× |
| Bus message loop | 345.562 | 242.033 | -29.96% | — | — |
| Bus child fold | 188.960 | 156.460 | -17.20% | — | — |
| Bus messages + child folds | 534.522 | 398.493 | -25.45% | 91.256 | 4.37× |
| Bus GKR (inclusive) | 881.979 | 746.025 | -15.41% | 95.298 | 7.83× |
| Table constraints (inclusive) | 100.466 | 100.386 | -0.08% | 13.568 | 7.40× |

## Complete phases

Three-run branch medians versus current main's published baseline. Native phase medians use the unchanged full native Rust harness in [the paired phase capture](pcs-fused-phases.json).

| Function / phase | Main M | Branch M | Change | Native Rust M | Branch / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| pcs-set/bus | 785.211 | 716.236 | -8.78% | 80.949 | 8.85× |
| pcs-set/tables | 40.773 | 40.748 | -0.06% | 5.497 | 7.41× |
| pcs-set/keccak | 2,551.879 | 2,503.120 | -1.91% | 217.661 | 11.50× |
| pcs-fibonacci/bus | 857.676 | 790.609 | -7.82% | 94.175 | 8.40× |
| pcs-fibonacci/tables | 59.748 | 59.694 | -0.09% | 8.229 | 7.25× |
| pcs-fibonacci/keccak | 2,552.038 | 2,503.234 | -1.91% | 217.791 | 11.49× |

## Every gate entry against main

Main's tolerances control every row independently of the branch tolerance. The guarded three-run update refuses any missing entry or regression beyond main's tolerance. The final test gate also compares its fresh measurements directly with main.

| Gate entry | Main M | Branch M | Change | Main tolerance | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| verifier/proof | 500.273 | 500.272 | -0.000% | 0.50% | PASS |
| verifier/merkle-sibling | 498.800 | 498.800 | +0.000% | 0.50% | PASS |
| verifier/zero-count-root | 174.899 | 174.899 | +0.000% | 0.50% | PASS |
| verifier-fibonacci/proof | 569.746 | 569.721 | -0.004% | 0.50% | PASS |
| verifier-fibonacci/merkle-sibling | 567.974 | 567.985 | +0.002% | 0.50% | PASS |
| verifier-fibonacci/zero-count-root | 204.094 | 204.094 | +0.000% | 0.50% | PASS |
| pcs-set/initial-commit | 692.647 | 692.643 | -0.001% | 0.50% | PASS |
| pcs-set/bus | 785.211 | 716.236 | -8.784% | 0.50% | PASS |
| pcs-set/tables | 40.773 | 40.748 | -0.062% | 0.50% | PASS |
| pcs-set/keccak | 2,551.879 | 2,503.120 | -1.911% | 0.50% | PASS |
| pcs-set/ring | 2.469 | 2.470 | +0.007% | 0.50% | PASS |
| pcs-set/basis | 720.603 | 720.658 | +0.008% | 0.50% | PASS |
| pcs-set/lanes | 236.529 | 236.559 | +0.013% | 0.50% | PASS |
| pcs-set/commit | 396.884 | 396.882 | -0.000% | 0.50% | PASS |
| pcs-set/ood | 5.974 | 5.976 | +0.046% | 0.50% | PASS |
| pcs-set/grind | 2,637.027 | 2,637.003 | -0.001% | 0.50% | PASS |
| pcs-set/open | 26.951 | 26.952 | +0.005% | 0.50% | PASS |
| pcs-set/induce | 239.694 | 239.541 | -0.064% | 0.50% | PASS |
| pcs-set/introduce | 25.095 | 25.096 | +0.002% | 44.13% | PASS |
| pcs-set/folds | 14.811 | 14.816 | +0.035% | 0.50% | PASS |
| pcs-set/final | 3.807 | 3.786 | -0.561% | 0.50% | PASS |
| pcs-fibonacci/initial-commit | 693.027 | 693.012 | -0.002% | 0.50% | PASS |
| pcs-fibonacci/bus | 857.676 | 790.609 | -7.820% | 0.50% | PASS |
| pcs-fibonacci/tables | 59.748 | 59.694 | -0.090% | 0.50% | PASS |
| pcs-fibonacci/keccak | 2,552.038 | 2,503.234 | -1.912% | 0.50% | PASS |
| pcs-fibonacci/ring | 2.469 | 2.470 | +0.005% | 0.50% | PASS |
| pcs-fibonacci/basis | 752.832 | 752.847 | +0.002% | 0.50% | PASS |
| pcs-fibonacci/lanes | 238.276 | 238.277 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/commit | 396.888 | 396.880 | -0.002% | 0.50% | PASS |
| pcs-fibonacci/ood | 5.973 | 5.972 | -0.009% | 0.50% | PASS |
| pcs-fibonacci/grind | 2,960.365 | 2,960.368 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/open | 26.970 | 26.969 | -0.002% | 0.50% | PASS |
| pcs-fibonacci/induce | 241.419 | 241.419 | -0.000% | 0.50% | PASS |
| pcs-fibonacci/introduce | 23.622 | 22.165 | -6.168% | 24.78% | PASS |
| pcs-fibonacci/folds | 14.145 | 13.908 | -1.673% | 0.50% | PASS |
| pcs-fibonacci/final | 3.792 | 3.778 | -0.362% | 0.50% | PASS |
| commit-setup/program | 7,485.528 | 7,485.524 | -0.000% | 0.50% | PASS |
| commit-setup/hash | 6,313.123 | 6,313.121 | -0.000% | 0.50% | PASS |
| extraction/inverse | 2,420.820 | 2,420.816 | -0.000% | 0.50% | PASS |
| extraction/candidate-image | 1,914.483 | 1,914.480 | -0.000% | 0.50% | PASS |
| extraction/generic-agreement | 40,301.617 | 40,301.630 | +0.000% | 0.50% | PASS |
| extraction/packed-agreement | 6,845.011 | 6,845.011 | -0.000% | 0.50% | PASS |
| extraction/dense-tensor | 233,568.092 | 233,567.851 | -0.000% | 0.50% | PASS |
| extraction/compressed-tensor | 2,306.817 | 2,306.815 | -0.000% | 0.50% | PASS |
| extraction/field-inner-product | 7,155.041 | 7,154.924 | -0.002% | 0.50% | PASS |
| extraction/word-inner-product | 1,753.894 | 1,753.895 | +0.000% | 0.50% | PASS |
| extraction/index-list | 6,298.331 | 6,298.342 | +0.000% | 0.50% | PASS |
| extraction/index-loop | 3,512.776 | 3,512.776 | +0.000% | 0.50% | PASS |

## Validation

`systemd-run --user --scope -p MemoryMax=12G -- env LEAN_NUM_THREADS=3 lake test` passes the compiled regressions, complete Rust byte comparisons, certified acceptance, kernel axiom audits and instruction gate. The guarded three-run `scripts/perf-gate --update` passes before the baseline is recorded. The native function capture independently checks both complete Lean and Rust proofs. All Lake and Lean processes inherit a 12 GiB systemd scope.

## Counter provenance

The [process-counter audit](prover-counter-audit.md) confirms the complete bus/Keccak hardware phase denominators and provides the current phase table. The GDB entry/return function captures attach non-inherited counters to the entering TID: they are inclusive on that thread, not process-wide measurements of arbitrary parallel calls. The pinned Rust one-worker pool executes on its caller, so these native function counts do not omit pool workers at that setting.

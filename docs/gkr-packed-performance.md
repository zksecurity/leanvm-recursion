# Packed GKR loops and scalar table continuations

The comparison uses main `dca21e65842e23f00c9f39a5e4601aeb138b22eb`, CompStark `264f7c841d2ba2a50ab83867bf29b1472d56e8c0` and CompPoly `14330de845bfeea480f865b5fb71c5e728ccee98`. All 48 published baseline entries stay at or below main, and no tolerance increases. The guarded three-run baseline update and full `lake test` pass, including complete SET/Fibonacci byte identity, certified acceptance and kernel axiom audits. Every fast compiler replacement has a kernel-checked equality theorem. There are no new externs.

## Generated-C census

[`scripts/census-gkr-c.py`](../scripts/census-gkr-c.py) builds a statement control-flow graph for each emitted bus/Keccak function and counts runtime API sites in reachable cyclic components. Exit-only allocations are excluded. It joins exact emitted symbols with inclusive instruction counts, follows direct calls and closure pointers, and ranks unmeasured helpers by their nearest measured caller contexts. A helper's context count is not its own instruction count. Zero-site wrappers remain in the call graph. The five parser regressions cover exits, forward joins, switch backedges, native loops and balanced function extraction.

Run `python3 scripts/census-gkr-c.py docs/gkr-packed-functions.json docs/gkr-sites-after.json` after building and profiling. [Before census](gkr-sites-before.json), [after census](gkr-sites-after.json), [function capture](gkr-packed-functions.json), [complete comparison data](gkr-packed-comparison.json). These are static call-site counts, not dynamic allocation totals. Acyclic callees may allocate even when a caller's own cyclic component has no allocation sites; the JSON retains total sites and the reachable call graph.

| Loop | UInt64 box | Constructor | Apply | Nat | Boxed array |
| --- | ---: | ---: | ---: | ---: | ---: |
| Product payload | 0 → 0 | 0 → 0 | 0 → 0 | 2 → 0 | 3 → 0 |
| Shared source copy | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 1 |
| Payload scatter | 0 → 0 | 0 → 0 | 0 → 0 | 2 → 0 | 0 → 0 |
| Early-values inner loop | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 |
| Bus message loop | 0 → 0 | 4 → 0 | 0 → 0 | 0 → 0 | 8 → 0 |
| Table factor loop | 0 → 0 | 15 → 0 | 0 → 0 | 0 → 0 | 4 → 12 |
| Table outer sum | 0 → 0 | 10 → 7 | 0 → 0 | 0 → 0 | 0 → 0 |

The source-copy loop reads one boxed witness word while copying a raw column into packed storage; four binary packs share that column. Each product payload then reads only packed words. Native countdowns remove Nat induction from payload materialization and scatter. The shared source copy is an added loop, so its before column is zero.

Both main's early-position loop and the scalar row loop have zero sites in the five categories. Main nevertheless writes three packed coordinates for every position/ternary-row pair and executes six `lean_sarray_ensure_exclusive` sites. The row loop carries three UInt64 sums and writes them once on exit; it has zero such exclusivity sites. The [checked-read/recomputed-neighbor variant](gkr-packed-experiments.json) measured 1,239.124M against main's 1,079.436M and is excluded. Shared packed neighbor indices, proof-erased tensor bounds and native row coordinates remove that overhead. Passing neighbor offsets as native values also removes two `lean_usize_once` sites and one `lean_usize_of_nat` site from each row iteration.

The bus message uses named quartic fields and branch-local scalar projection, so the coefficient vector exists only at the result boundary. For table factors, dispatched multiplication invokes a specialized scalar-word continuation inside each dispatch branch. It keeps clmul arithmetic unchanged and removes the scalar constructors at conditional joins. Coordinate-plane loads account for the factor loop's additional static boxed-column-array read sites; those sites fetch packed buffers, not boxed scalar words. The table outer loop carries six scalar accumulator words.

## Per-function instructions

Millions of user-space instructions, one worker, complete SET and Fibonacci proofs combined. Entry/return counters include callees; inclusive rows overlap. Main's function capture is [gkr-closure-functions.json](gkr-closure-functions.json): all 97 captured bus/Keccak source files match the merged main, and the dependency BF64 arithmetic and Sumcheck sources are unchanged. Native Rust is the full native build at `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`; executable/source hashes accompany the capture. The phase capture uses main's all-phase marker executable, identified by its published hash; the function capture uses the unchanged function-profiling executable. Both compile the same pinned native arithmetic and prover modules. Individual Keccak product and early-value kernels are inlined into native `prove_layer`, so separate native denominators are unavailable. The combined bus message/fold denominator includes Rust's standalone message and fused fold/message closures; a standalone native fold denominator is unavailable.

| Function / phase | Main M | Branch M | Change | Native Rust M | Branch / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Keccak product | 995.004 | 756.422 | -23.98% | — | — |
| Keccak early values | 1,079.436 | 889.548 | -17.59% | — | — |
| Keccak retained table | 332.324 | 332.368 | +0.01% | — | — |
| Keccak endpoints | 104.362 | 104.361 | -0.00% | — | — |
| Keccak packed folds | 95.585 | 95.849 | +0.28% | — | — |
| Keccak position rows | 41.422 | 41.423 | +0.00% | — | — |
| Keccak array folds | 38.386 | 38.403 | +0.04% | — | — |
| Keccak layers (inclusive) | 4,567.082 | 4,138.566 | -9.38% | 400.215 | 10.34× |
| Bus message loop | 242.033 | 159.753 | -34.00% | — | — |
| Bus child fold | 156.460 | 156.453 | -0.00% | — | — |
| Bus messages + child folds | 398.493 | 316.206 | -20.65% | 91.257 | 3.47× |
| Bus GKR (inclusive) | 746.025 | 663.815 | -11.02% | 95.317 | 6.96× |
| Table constraints (inclusive) | 100.386 | 98.752 | -1.63% | 13.565 | 7.28× |

## Complete phases

Guarded three-run baseline ceilings versus merged main. Unchanged entries retain the smaller published ceiling. Native phase medians come from three complete byte-checked, accepted full-native runs per fixture in [the native phase capture](gkr-packed-native-phases.json).

| Function / phase | Main M | Branch M | Change | Native Rust M | Branch / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| pcs-set/bus | 716.236 | 677.072 | -5.47% | 80.969 | 8.36× |
| pcs-set/tables | 40.745 | 40.454 | -0.71% | 5.496 | 7.36× |
| pcs-set/keccak | 2,503.077 | 2,288.867 | -8.56% | 217.668 | 10.52× |
| pcs-set/induce | 239.541 | 239.541 | +0.00% | 5.362 | 44.67× |
| pcs-set/folds | 14.811 | 14.811 | +0.00% | 1.151 | 12.87× |
| pcs-set/final | 3.779 | 3.779 | -0.00% | 3.306 | 1.14× |
| pcs-fibonacci/bus | 790.609 | 748.588 | -5.32% | 94.187 | 7.95× |
| pcs-fibonacci/tables | 59.694 | 58.354 | -2.25% | 8.229 | 7.09× |
| pcs-fibonacci/keccak | 2,503.234 | 2,289.012 | -8.56% | 217.898 | 10.50× |
| pcs-fibonacci/induce | 241.419 | 241.419 | +0.00% | 5.329 | 45.30× |
| pcs-fibonacci/folds | 13.908 | 13.908 | +0.00% | 1.151 | 12.09× |
| pcs-fibonacci/final | 3.775 | 3.775 | -0.00% | 3.197 | 1.18× |

## Every baseline entry against main

Each row uses main's tolerance independently. The update preserves the smaller prior/main count and never widens tolerance. The final fresh test gate independently checks all entries.

| Gate entry | Main M | Branch M | Change | Main tolerance | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| verifier/proof | 500.272 | 500.272 | +0.000% | 0.50% | PASS |
| verifier/merkle-sibling | 498.800 | 498.800 | -0.000% | 0.50% | PASS |
| verifier/zero-count-root | 174.899 | 174.899 | -0.000% | 0.50% | PASS |
| verifier-fibonacci/proof | 569.721 | 569.721 | +0.000% | 0.50% | PASS |
| verifier-fibonacci/merkle-sibling | 567.974 | 567.960 | -0.002% | 0.50% | PASS |
| verifier-fibonacci/zero-count-root | 204.094 | 204.094 | +0.000% | 0.50% | PASS |
| pcs-set/initial-commit | 684.271 | 684.267 | -0.001% | 0.50% | PASS |
| pcs-set/bus | 716.236 | 677.072 | -5.468% | 0.50% | PASS |
| pcs-set/tables | 40.745 | 40.454 | -0.715% | 0.50% | PASS |
| pcs-set/keccak | 2,503.077 | 2,288.867 | -8.558% | 0.50% | PASS |
| pcs-set/ring | 2.469 | 2.469 | +0.000% | 0.50% | PASS |
| pcs-set/basis | 720.603 | 720.603 | +0.000% | 0.50% | PASS |
| pcs-set/lanes | 236.513 | 236.513 | +0.000% | 0.50% | PASS |
| pcs-set/commit | 390.671 | 390.671 | -0.000% | 0.50% | PASS |
| pcs-set/ood | 5.974 | 5.974 | +0.000% | 0.50% | PASS |
| pcs-set/grind | 2,637.003 | 2,637.003 | +0.000% | 0.50% | PASS |
| pcs-set/open | 26.951 | 26.951 | +0.000% | 0.50% | PASS |
| pcs-set/induce | 239.541 | 239.541 | +0.000% | 0.50% | PASS |
| pcs-set/introduce | 18.366 | 18.366 | -0.001% | 0.50% | PASS |
| pcs-set/folds | 14.811 | 14.811 | +0.000% | 0.50% | PASS |
| pcs-set/final | 3.779 | 3.779 | -0.002% | 0.50% | PASS |
| pcs-fibonacci/initial-commit | 684.695 | 684.690 | -0.001% | 0.50% | PASS |
| pcs-fibonacci/bus | 790.609 | 748.588 | -5.315% | 0.50% | PASS |
| pcs-fibonacci/tables | 59.694 | 58.354 | -2.245% | 0.50% | PASS |
| pcs-fibonacci/keccak | 2,503.234 | 2,289.012 | -8.558% | 0.50% | PASS |
| pcs-fibonacci/ring | 2.469 | 2.469 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/basis | 752.832 | 752.832 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/lanes | 238.276 | 238.275 | -0.000% | 0.50% | PASS |
| pcs-fibonacci/commit | 390.707 | 390.707 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/ood | 5.972 | 5.972 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/grind | 2,960.365 | 2,960.365 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/open | 26.969 | 26.969 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/induce | 241.419 | 241.419 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/introduce | 18.347 | 18.343 | -0.020% | 0.50% | PASS |
| pcs-fibonacci/folds | 13.908 | 13.908 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/final | 3.775 | 3.775 | -0.004% | 0.50% | PASS |
| commit-setup/program | 7,485.523 | 7,485.486 | -0.000% | 0.50% | PASS |
| commit-setup/hash | 6,313.121 | 6,312.949 | -0.003% | 0.50% | PASS |
| extraction/inverse | 2,420.816 | 2,420.816 | -0.000% | 0.50% | PASS |
| extraction/candidate-image | 1,914.480 | 1,914.477 | -0.000% | 0.50% | PASS |
| extraction/generic-agreement | 40,301.577 | 40,301.577 | +0.000% | 0.50% | PASS |
| extraction/packed-agreement | 6,845.011 | 6,845.011 | +0.000% | 0.50% | PASS |
| extraction/dense-tensor | 233,567.658 | 233,567.658 | +0.000% | 0.50% | PASS |
| extraction/compressed-tensor | 2,306.778 | 2,306.766 | -0.000% | 0.50% | PASS |
| extraction/field-inner-product | 7,154.924 | 7,154.922 | -0.000% | 0.50% | PASS |
| extraction/word-inner-product | 1,753.894 | 1,753.894 | -0.000% | 0.50% | PASS |
| extraction/index-list | 6,298.308 | 6,298.308 | -0.000% | 0.50% | PASS |
| extraction/index-loop | 3,512.776 | 3,512.776 | +0.000% | 0.50% | PASS |

## Validation

All Lake/Lean commands run under `systemd-run --user --scope -p MemoryMax=12G --`. `LEAN_NUM_THREADS=3 lake test` passes compiled prover regressions, complete Rust byte comparisons, certified acceptance, kernel axiom audits and the instruction gate. Measurements use one worker. The census parser tests and `git diff --check` pass. Function capture sources and executables are hash-checked against the final tree. Every baseline entry and tolerance is independently checked against main.

## Counter provenance

The [process-counter audit](prover-counter-audit.md) confirms the complete bus/Keccak hardware phase denominators and provides the current phase table. GDB function counts cover the entering TID and its callees; they do not promise process-wide attribution for parallel calls. The pinned native Rust one-worker pool executes on the caller.

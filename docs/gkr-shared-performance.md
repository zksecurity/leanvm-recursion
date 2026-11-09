# Keccak GKR constant blocks and native retained loops

The comparison uses main `e8de5987ca26a3c22561926af8c808d02db2c558`, CompStark `8fecf317aa88fa8ead0b0456292ec93896ff9e24` and CompPoly `14330de845bfeea480f865b5fb71c5e728ccee98`. Complete SET/Fibonacci proof bytes match native Rust and the certified verifier accepts them. The active/heavy Keccak reductions also match every Rust witness layer, message, challenge, claim and opening. All fast replacements have kernel-checked equality proofs, the full `lake test` and axiom audit pass, and the three-run gate ratchet leaves every published count at or below main with no tolerance increase. This pass adds no externs.

## Function counts

Millions of user instructions, one worker, one SET/Fibonacci pair. The Lean harness executes staged and retained proofs of each fixture, so its raw counts are divided by two; native Rust executes each fixture once. Inclusive rows overlap. [Main capture](gkr-shared-main-functions.json), [branch capture](gkr-shared-functions.json), [comparison data](gkr-shared-comparison.json). Main is measured with its exact sources and the same profiling selectors and package pins as the branch. Source and executable hashes identify both captures. Selected emitted functions with no calls are explicitly recorded as zero; their symbol lists distinguish zero work from missing instrumentation.

| Function / phase | Main M | Branch M | Change | Native Rust M | Branch / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Keccak weight-map preparation | 1,616.642 | 0.000 | -100.00% | — | — |
| Keccak product | 756.462 | 726.543 | -3.96% | — | — |
| Product bucket weighting (included in product) | 532.951 | 503.040 | -5.61% | — | — |
| Keccak early values | 889.488 | 0.000 | -100.00% | — | — |
| Mixed embeddings (included in early values) | 284.594 | 0.000 | -100.00% | — | — |
| Keccak retained table | 332.338 | 290.048 | -12.73% | — | — |
| Keccak endpoints | 103.985 | 103.985 | -0.00% | — | — |
| Keccak packed folds | 95.586 | 95.588 | +0.00% | — | — |
| Keccak position rows | 41.423 | 41.423 | +0.00% | — | — |
| Keccak array folds | 38.411 | 38.393 | -0.05% | — | — |
| Keccak layers (inclusive) | 4,132.179 | 1,692.393 | -59.04% | 400.120 | 4.23× |
| Bus message loop | 159.751 | 159.751 | +0.00% | — | — |
| Bus child fold | 156.498 | 156.477 | -0.01% | — | — |
| Bus messages and child folds | 316.249 | 316.228 | -0.01% | 91.253 | 3.47× |
| Bus GKR (inclusive) | 663.777 | 663.727 | -0.01% | 95.304 | 6.96× |
| Table constraints (inclusive) | 98.739 | 98.736 | -0.00% | 13.571 | 7.28× |

Native Rust uses the full native build at `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Product and early-value orchestration inline into `prove_layer`, so individual native denominators are unavailable. Bus closure counts combine standalone messages and fused fold/message closures; standalone native fold counts are unavailable.

| Native helper | Instructions M |
| --- | ---: |
| Rust mixed-product block kernel | 0.000 |
| Rust shared polynomial evaluation tables | 13.681 |

## Work skipped and remaining instruction mix

Rust `Layer::skip_sums` schedules `segments × written_blocks` mixed-product tasks. It excludes padding blocks because their sixteen pack vertices agree and every extension with an infinity coordinate vanishes. The complete SET/Fibonacci fixtures contain constant pack blocks. The emitted native `SkipBlock::run` has no calls on these fixtures. Lean's eager path builds a 7,372,800-word weighted-map buffer, 58,982,400 bytes, at each of twelve layer challenges and evaluates all 65 nonbinary ternary points at every position regardless of this constancy.

`UniformBlock` checks all sixteen vertices at each of 1,600 positions, and `UniformLayer` checks every retained block of both source segments. `ternaryLift_constant`, `uniform_factor`, `uniform_product` and `early_uniform` prove that mixed contributions are zero while preserving every finite endpoint copied from the retained product polynomials. The layer fast path skips both map preparation and the mixed embedding/tensor passes only after this data check. `proveLayerMUniform_eq` preserves the entire layer, transcript writer, next claim and observer effects. Nonconstant layers run the complete tensor algorithm.

The executable check compares scalar UInt64 vertices. Source-word offsets and shifts are prepared once per block; source index arithmetic uses USize. `uniformVertex_eq`, the row/block check equivalences and `uniformBlock_dec_code` prove agreement with the finite proposition. Its inner loop has no extension constructors, UInt64 boxing or callback sites. The layer decision is inlined into `proveLayerMUniform`, so its cost is included in the layer row rather than reported as an independently measured function. A generic finite-quantifier check measures approximately 1,719M instructions per complete Keccak phase; the scalar check brings that phase to approximately 1,060M. This difference is guard overhead, not a different condition or weaker endpoint check.

The benefit depends on data constancy. The active/heavy fixtures exercise nonconstant blocks, and their separate measurements below show the cost outside the constant-layer case. The retained-table and product-bucket loop improvements apply to both paths. Mixed layers still build their weight maps and process padding blocks; this pass does not implement per-block skipping within such layers.

Where allocation sites are absent, the generated C and Rust assembly show different work. Each Lean position at each mixed point performs two embedding loads, four RMFE product-table reads, eighteen weighted-map reads, and three scalar XOR accumulations. Weight-map preparation builds six 256-entry, three-coordinate tables for each position and fresh layer challenge. Its steady extension loop already has no allocation, callback or Nat sites. Tables depend on fresh challenge weights, so sharing one layer's completed tables does not remove preparation for the next.

Rust converts position/block weights to the challenge's power basis once, embeds five neighboring columns once per row/slice, accumulates unreduced polynomial products and evaluates accumulated results through shared `PolyEval` tables. The emitted `SkipBlock::run` has 24 byte-shuffle, 90 vector-XOR and 40 carry-less-multiply static sites. These are function-wide assembly sites, not dynamic counts or per-element estimates; the helper is uncalled on SET/Fibonacci. Lean's corresponding evaluated-position loop uses scalar indexed table loads. The common RMFE product tables are prepared once for all twelve layers.

Product accumulation also moves data differently. Lean scatters six payload bytes into three-coordinate buckets, eighteen indexed read/modify/write updates per position and pack. Rust groups positions by the 24 weight bytes once per layer, reads contiguous groups and holds packed-payload sums in registers. On this AVX2 host its part carries sixteen packs in twelve words, operated on as three 256-bit vectors; four 48-bit products occupy three words. The retained product change uses a native bucket countdown and keeps the full bucket buffer plus scalar accumulators equal to the reference (`reduceBucketColumnU_eq`). The next-ranked retained-table change uses native row/term addresses and scalar accumulators for all sixteen byte-map terms (`blockValueWordsU_eq`), removing seven Nat sites from that loop. These measurements do not establish a Lean limitation for grouped packed product accumulation or shared power-basis mixed rows.

OOD evaluation uses a separately proved three-coordinate accumulator (`oodDotWords_eq`, `ood_dot_code`), eliminating the accumulator constructor in its inner loop. This keeps the complete gate below main after the constant-layer path changes allocation behavior.

## Static loop sites

[Main census](gkr-shared-sites-before.json), [branch census](gkr-shared-sites-after.json). Counts are runtime API sites inside reachable cyclic control-flow components, not dynamic allocation totals. Exit-only result constructors are excluded. The census joins measured inclusive functions with the direct call graph and ranks unmeasured helpers by their nearest measured caller; context counts are not helper instruction estimates. Skipped functions retain their static sites but have zero measured calls.

| Loop | UInt64 box | Constructor | Apply | Nat | Boxed array |
| --- | ---: | ---: | ---: | ---: | ---: |
| Product bucket reduction | 0 → 0 | 0 → 0 | 0 → 0 | 2 → 0 | 0 → 0 |
| Retained byte-map accumulation | 0 → 0 | 0 → 0 | 0 → 0 | 7 → 0 | 4 → 4 |
| Weight-map extension | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 |
| Early position sums | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 |
| Payload scatter | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 |
| Added scalar uniform-row check | 0 | 0 | 0 | 2 | 3 |

## Complete phases

Three-run guarded baseline ceilings compared entry by entry with main; unchanged entries retain the smaller published ceiling. Native medians use the full native, byte-checked, accepted [phase capture](gkr-packed-native-phases.json), whose observer executable marks all phases. Both native captures use the same pinned prover source. The native observer does not expose a separate OOD phase, so that denominator is left blank.

| Function / phase | Main M | Branch M | Change | Native Rust M | Branch / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| pcs-set/bus | 677.072 | 677.057 | -0.00% | 80.969 | 8.36× |
| pcs-set/tables | 40.446 | 40.446 | +0.00% | 5.496 | 7.36× |
| pcs-set/keccak | 2,288.782 | 1,059.910 | -53.69% | 217.668 | 4.87× |
| pcs-set/ood | 5.974 | 5.770 | -3.41% | — | — |
| pcs-set/induce | 239.541 | 239.541 | +0.00% | 5.362 | 44.67× |
| pcs-set/folds | 14.811 | 14.807 | -0.02% | 1.151 | 12.87× |
| pcs-set/final | 3.713 | 3.713 | -0.00% | 3.306 | 1.12× |
| pcs-fibonacci/bus | 748.565 | 748.565 | +0.00% | 94.187 | 7.95× |
| pcs-fibonacci/tables | 58.343 | 58.343 | +0.00% | 8.229 | 7.09× |
| pcs-fibonacci/keccak | 2,289.012 | 1,059.729 | -53.70% | 217.898 | 4.86× |
| pcs-fibonacci/ood | 5.970 | 5.736 | -3.91% | — | — |
| pcs-fibonacci/induce | 241.419 | 241.419 | +0.00% | 5.329 | 45.30× |
| pcs-fibonacci/folds | 13.908 | 13.908 | +0.00% | 1.151 | 12.09× |
| pcs-fibonacci/final | 3.710 | 3.710 | +0.00% | 3.197 | 1.16× |

## Nonconstant reduction fixtures

One-worker complete reduction instruction probes with witness construction excluded and all Rust byte comparisons checked. These are diagnostic single runs rather than gate medians. [Main probes](gkr-shared-main-active.json), [branch/native probes](gkr-shared-active.json). Native Rust is compiled with `-C target-cpu=native` and thin LTO from the same pinned source.

| Function / phase | Main M | Branch M | Change | Native Rust M | Branch / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| active | 2,365.256 | 2,308.355 | -2.41% | 291.408 | 7.92× |
| heavy | 6,400.901 | 6,172.984 | -3.56% | 796.302 | 7.75× |

## Excluded experiments

[Complete diagnostic probe counts](gkr-shared-experiments.json) include byte identity and certified acceptance. Single-run arithmetic/layout probes compare with the approximately 2,289M main phase. An unweighted shared six-byte map followed by a field product per position measures approximately 2,974M; native four-bit maps with checked reads 3,068M; proof-erased six-bit maps 2,427M; scalar power recurrence with six-bit maps 2,433M; eight-bit maps with packed power recurrence 2,331M. These regress and are excluded. The small-chunk experiments retain the original FixedWords allocation envelope, so they claim no smaller allocation. A disjoint-coordinate preload rewrite emits six 32-bit stores and three extra shifts rather than three combined 64-bit stores and is also excluded. No additional multiply-avoidance table variant is retained.

## Every baseline entry against main

All 49 counts and tolerances are checked independently. No published count exceeds main. The independently recorded three-run medians are also compared against main's tolerance; retained ceilings are never raised to hide measurement increases.

| Gate entry | Main ceiling M | Branch ceiling M | Measured median M | Measured change | Main tolerance | Result |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| verifier/proof | 500.270 | 500.268 | 500.268 | -0.000% | 0.50% | PASS |
| verifier/merkle-sibling | 498.432 | 498.432 | 498.432 | -0.000% | 0.50% | PASS |
| verifier/zero-count-root | 174.772 | 174.772 | 174.772 | +0.000% | 0.50% | PASS |
| verifier-fibonacci/proof | 556.319 | 556.319 | 556.320 | +0.000% | 0.50% | PASS |
| verifier-fibonacci/merkle-sibling | 554.494 | 554.494 | 554.494 | -0.000% | 0.50% | PASS |
| verifier-fibonacci/zero-count-root | 190.627 | 190.626 | 190.626 | -0.000% | 0.50% | PASS |
| pcs-set/initial-commit | 684.251 | 684.250 | 684.250 | -0.000% | 0.50% | PASS |
| pcs-set/bus | 677.072 | 677.057 | 677.057 | -0.002% | 0.50% | PASS |
| pcs-set/tables | 40.446 | 40.446 | 40.446 | +0.000% | 0.50% | PASS |
| pcs-set/keccak | 2,288.782 | 1,059.910 | 1,059.910 | -53.691% | 0.50% | PASS |
| pcs-set/ring | 2.468 | 2.468 | 2.468 | -0.000% | 0.50% | PASS |
| pcs-set/basis | 720.603 | 720.603 | 720.693 | +0.013% | 0.50% | PASS |
| pcs-set/lanes | 236.513 | 236.511 | 236.511 | -0.001% | 0.50% | PASS |
| pcs-set/commit | 390.670 | 390.668 | 390.668 | -0.000% | 0.50% | PASS |
| pcs-set/ood | 5.974 | 5.770 | 5.770 | -3.406% | 0.50% | PASS |
| pcs-set/grind | 1,151.760 | 1,151.760 | 1,151.761 | +0.000% | 0.50% | PASS |
| pcs-set/open | 26.682 | 26.682 | 26.685 | +0.011% | 0.50% | PASS |
| pcs-set/induce | 239.541 | 239.541 | 239.804 | +0.110% | 0.50% | PASS |
| pcs-set/introduce | 18.366 | 18.366 | 18.370 | +0.022% | 0.50% | PASS |
| pcs-set/folds | 14.811 | 14.807 | 14.807 | -0.025% | 0.50% | PASS |
| pcs-set/final | 3.713 | 3.713 | 3.713 | -0.002% | 0.50% | PASS |
| pcs-fibonacci/initial-commit | 684.690 | 684.690 | 684.711 | +0.003% | 0.50% | PASS |
| pcs-fibonacci/bus | 748.565 | 748.565 | 748.567 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/tables | 58.343 | 58.343 | 58.343 | +0.000% | 0.50% | PASS |
| pcs-fibonacci/keccak | 2,289.012 | 1,059.729 | 1,059.729 | -53.704% | 0.50% | PASS |
| pcs-fibonacci/ring | 2.468 | 2.468 | 2.468 | -0.001% | 0.50% | PASS |
| pcs-fibonacci/basis | 752.832 | 752.832 | 752.928 | +0.013% | 0.50% | PASS |
| pcs-fibonacci/lanes | 238.275 | 238.275 | 238.302 | +0.011% | 0.50% | PASS |
| pcs-fibonacci/commit | 390.704 | 390.702 | 390.702 | -0.000% | 0.50% | PASS |
| pcs-fibonacci/ood | 5.970 | 5.736 | 5.736 | -3.908% | 0.50% | PASS |
| pcs-fibonacci/grind | 1,332.862 | 1,332.862 | 1,332.875 | +0.001% | 0.50% | PASS |
| pcs-fibonacci/open | 26.749 | 26.749 | 26.825 | +0.284% | 0.50% | PASS |
| pcs-fibonacci/induce | 241.419 | 241.419 | 241.674 | +0.106% | 0.50% | PASS |
| pcs-fibonacci/introduce | 18.343 | 18.343 | 18.346 | +0.015% | 0.50% | PASS |
| pcs-fibonacci/folds | 13.908 | 13.908 | 13.913 | +0.034% | 0.50% | PASS |
| pcs-fibonacci/final | 3.710 | 3.710 | 3.710 | +0.004% | 0.50% | PASS |
| commit-setup/load | 1,002.063 | 1,002.017 | 1,002.017 | -0.005% | 0.50% | PASS |
| commit-setup/program | 225.124 | 225.124 | 225.124 | -0.000% | 0.50% | PASS |
| commit-setup/hash | 2,884.613 | 2,884.613 | 2,884.626 | +0.000% | 0.50% | PASS |
| extraction/inverse | 2,420.816 | 2,420.816 | 2,420.816 | +0.000% | 0.50% | PASS |
| extraction/candidate-image | 1,914.458 | 1,914.458 | 1,914.458 | +0.000% | 0.50% | PASS |
| extraction/generic-agreement | 40,301.577 | 40,301.491 | 40,301.747 | +0.000% | 0.50% | PASS |
| extraction/packed-agreement | 6,845.010 | 6,845.010 | 6,845.010 | +0.000% | 0.50% | PASS |
| extraction/dense-tensor | 233,567.658 | 233,566.818 | 233,567.573 | -0.000% | 0.50% | PASS |
| extraction/compressed-tensor | 2,306.716 | 2,306.716 | 2,306.817 | +0.004% | 0.50% | PASS |
| extraction/field-inner-product | 7,154.907 | 7,154.907 | 7,154.922 | +0.000% | 0.50% | PASS |
| extraction/word-inner-product | 1,753.894 | 1,753.894 | 1,753.894 | +0.000% | 0.50% | PASS |
| extraction/index-list | 6,298.308 | 6,298.308 | 6,298.367 | +0.001% | 0.50% | PASS |
| extraction/index-loop | 3,512.776 | 3,512.776 | 3,512.776 | +0.000% | 0.50% | PASS |

All Lake/Lean commands run under `systemd-run --user --scope -p MemoryMax=12G --`. Builds use three workers and measurements one worker. The five census-parser regressions and `git diff --check` pass. Host load excludes wall-time conclusions.

## Counter provenance

The [process-counter audit](prover-counter-audit.md) confirms the complete bus/Keccak hardware phase denominators and provides the current phase table. The function table uses non-inherited GDB counters on the entering TID, rather than a whole-process counter. Rust has no background pool worker at the recorded one-worker setting; Lean raw staged/retained counts still require the stated division by two.

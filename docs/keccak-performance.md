# Keccak and program-image performance

The [kernel and component measurements](https://github.com/zksecurity/CompStark/blob/8fecf317aa88fa8ead0b0456292ec93896ff9e24/docs/keccak-performance.md) include the permutation, Merkle, duplex and grinding comparisons. All references use unchanged leanMultisig revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. The complete-prover and program-image references compile every dependency with `target-cpu=native`. At the linked CompStark revision, the standalone component builder does not enforce native dependency flags, and its benchmark instruction pass does not enforce the Rust worker count. The archived twenty-bit grinding denominator cannot establish a one-worker full-native comparison; the other component instruction counts agree with the audited native rebuild. The [counter and build audit](prover-counter-audit.md) gives the corrected native grinding comparison and current complete phase table. Leanvm uses the certified packed sponge for transcript seeds and program-image hashing, and its PCS transport uses prepared nonce probes with deterministic parallel chunks. `hash_native`, `programBytes_direct_code`, `grind_prepared_code` and `open_prepared_code` preserve the canonical hash, serialized image, complete smallest-nonce grinding result and authenticated opening.

## Public program image

The SET fixture has `2^19` instructions and a 64 MiB column-major image. `Commit.LoadedProgram` pairs the semantic program with its immutable slot image and a kernel-checked equality proof. `LoadedProgram.load` encodes a semantic program once; `LoadedProgram.decode` retains the supplied canonical image after validation. `Retained.proveRetainedM` and `Wire.productionVerifier` consume this representation. Per-proof serialization is a direct read of the retained `ByteArray`; it performs no image allocation or copy. `LoadedProgram.bytes_eq` proves complete byte equality, and `LoadedProgram.slot_eq` recovers `programSlot` at every slot and row, composing with `programSlot_eq` and `programSlotWord_eq`.

The table uses millions of user instructions, one worker, and medians of three acknowledged FIFO measurements. Main is `e629bdae`; its serialization is charged on every proof. The one-time main column shows the same encoder's cost when called once. [Raw measurements](program-image-performance.json) include all samples and binary hashes.

| Phase | Main M | Loaded M | Native Rust M | Loaded/main | Loaded/Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Prepare slot image, once per program | 6,528.156 | 1,001.956 | 44.868 | 0.1535× | 22.33× |
| Serialize image, per proof | 6,528.156 | ≤0.000226 | 7.399 | <0.000001× | <0.000031× |
| Hash framed image | 2,884.613 | 2,884.634 | 2,343.270 | 1.000× | 1.23× |

The Lean per-proof bound includes a loop iteration, `IO.lazyPure`, the image read and its size assertion. The gate measures one million such reads (225.124M instructions total) to keep FIFO and scheduler noise below its tolerance; the table divides that count by one million. The production read is a structure projection. Hashing remains a separate phase, including prefix allocation/copying and Keccak-256. The small hash-count difference is measurement noise within the existing 0.5% ceiling; no published baseline or tolerance is raised.

The native reference is the unchanged pinned Rust production `cpu::layout::bytecode_table`, followed by a copy of its prepared image. Both engines start from the repeated SET instruction with operand one and zero immediate. Rust's source offset zero maps to field address one. Native Rust uses `target-cpu=native` and `LEANVM_NUM_THREADS=1`. Its 7.399M serialization measurement is a `to_vec` copy of the prepared 64 MiB buffer; the 75.515M number in [the earlier capture](keccak-performance.json) measures a word-at-a-time serialization loop over precomputed slot values. The one-time Rust row includes its public-column encoder and stacked-table construction, but excludes instruction-vector construction, as does the semantic-program constructor on the Lean side. Lean's loader also materializes its function-valued semantic instructions. Rebuild the reference with `python3 tests/rust/build-commit-setup.py /path/to/leanMultisig` and measure `.lake/commit-setup-reference` through the shared `commit-setup` FIFO runner.

Both implementations assert the full image digest `9788726f9934e0ff38382e0bc083ba7cd8903bb06274014657dec86623fd9dcd`. Compiled complete SET/Fibonacci proofs also pass through `LoadedProgram.decode` and the retained prover and match every Rust byte. The small instruction-family regression includes all six opcodes, every DEREF mode, Keccak flags, all slots and malformed image rejection.

### One-time allocation and boxing census

The loader materializes `prog.code` once per instruction and borrows those instructions across the sixteen column traversals. `WordBuffer.storeNative` keeps byte offsets in machine arithmetic while retaining logical indices only in erased proofs. The borrowed, non-inlined `programSlotWord` returns an unboxed word and prevents field ownership traffic from spreading into the writer loop. The stores use the approved little-endian accessors and preserve the single output allocation.

| Writer-loop static runtime API sites | Main | Loaded |
| --- | ---: | ---: |
| UInt64 boxing | 0 | 0 |
| Constructor allocation | 0 | 0 |
| Closure application | 5 | 0 |
| Nat operations | 41 | 2 |
| Boxed-array operations | 3 | 1 |
| Semantic instruction reads per program | `16 × 2^19` | `2^19` |

These are call sites in cyclic components of emitted C, not dynamic allocation counts or counts of executed branches. The remaining boxed-array site borrows a cached instruction. Slot selection and field-word conversion reside in the borrowed helper; its straight-line runtime calls are retained in the raw census. The one-time loader remains 22.33× native Rust, despite using 84.65% fewer instructions than main's encoder. The retained image uses 64 MiB per loaded program; the temporary instruction vector is released after encoding.

`scripts/census-gkr-c.py` covers the program loader as well as the bus and Keccak modules. [Main's census](program-load-census-main.json) and [the loaded census](program-load-census.json) retain call-site details and generated-C hashes. The [measurement context](program-load-functions.json) assigns the acknowledged loader phase to its entry symbol for static reachability; it does not claim a separate per-function timing. Reproduce the join with `python3 scripts/census-gkr-c.py docs/program-load-functions.json /tmp/program-load-census.json`. Address-size fallback branches are included in static reachability and are not exercised by the production fixture.

## Production phases

Values are millions of user instructions. Main's phase values use the published `be2d8743` gate baseline. Main's inclusive PCS values use the three one-worker runs in [the complete NTT phase capture](prover-ntt-followup-phases.json), whose source revision is `f20e7524`. The later GKR changes leave those PCS algorithms unchanged. Candidate phase rows use medians of three single-worker gate runs. Inclusive PCS uses one complete candidate proof per fixture on CPU 5 with one worker; the native Rust rows use one complete proof per fixture with the same affinity and worker count. Every candidate proof matches every Rust byte and passes the certified verifier. Every Rust proof passes native verification and matches all committed binary fixtures. [Raw records](keccak-performance.json) retain binary hashes, dependency pins, complete outputs and counters.

PCS includes its child phases; parent and children must not be added. This capture includes Rust grinding and out-of-domain work inside PCS without separate child marks. The [counter audit](prover-counter-audit.md) adds acknowledged instrumentation-only marks around those exact calls.

### SET

| Phase | Main M | Prepared M | Native Rust M | Prepared/main | Prepared/Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 684.267 | 684.254 | 155.401 | 1.000× | 4.40× |
| Bus | 677.072 | 677.082 | 80.979 | 1.000× | 8.36× |
| Table sumcheck | 40.454 | 40.446 | 5.497 | 1.000× | 7.36× |
| Keccak GKR | 2,288.867 | 2,288.782 | 217.599 | 1.000× | 10.52× |
| PCS opening, inclusive | 4,317.334 | 2,827.149 | 502.237 | 0.655× | 5.63× |
| Ring switching | 2.469 | 2.468 | 0.851 | 1.000× | 2.90× |
| Basis | 720.603 | 720.676 | 88.813 | 1.000× | 8.11× |
| Initial lanes | 236.513 | 236.513 | 12.519 | 1.000× | 18.89× |
| Extension commitment | 390.671 | 390.670 | 101.024 | 1.000× | 3.87× |
| Out-of-domain | 5.974 | 5.990 | in PCS | 1.003× | — |
| Grinding | 2,637.003 | 1,151.762 | in PCS | 0.437× | — |
| Authentication | 26.951 | 26.682 | 50.616 | 0.990× | 0.53× |
| Induction | 239.541 | 239.805 | 5.362 | 1.001× | 44.72× |
| Introductions | 18.366 | 18.366 | 1.089 | 1.000× | 16.86× |
| Later scalar rounds | 14.811 | 14.821 | 1.147 | 1.001× | 12.92× |
| Terminal level | 3.779 | 3.713 | 3.305 | 0.983× | 1.12× |

### FIBONACCI

| Phase | Main M | Prepared M | Native Rust M | Prepared/main | Prepared/Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial commitment | 684.690 | 684.708 | 155.465 | 1.000× | 4.40× |
| Bus | 748.588 | 748.597 | 94.172 | 1.000× | 7.95× |
| Table sumcheck | 58.354 | 58.343 | 8.225 | 1.000× | 7.09× |
| Keccak GKR | 2,289.012 | 2,289.153 | 217.912 | 1.000× | 10.50× |
| PCS opening, inclusive | 4,672.654 | 3,043.142 | 532.045 | 0.651× | 5.72× |
| Ring switching | 2.469 | 2.468 | 0.850 | 1.000× | 2.90× |
| Basis | 752.832 | 752.938 | 88.666 | 1.000× | 8.49× |
| Initial lanes | 238.275 | 238.275 | 12.321 | 1.000× | 19.34× |
| Extension commitment | 390.707 | 390.704 | 101.024 | 1.000× | 3.87× |
| Out-of-domain | 5.972 | 5.970 | in PCS | 1.000× | — |
| Grinding | 2,960.365 | 1,332.876 | in PCS | 0.450× | — |
| Authentication | 26.969 | 26.749 | 52.050 | 0.992× | 0.51× |
| Induction | 241.419 | 241.658 | 5.329 | 1.001× | 45.35× |
| Introductions | 18.343 | 18.344 | 1.090 | 1.000× | 16.83× |
| Later scalar rounds | 13.908 | 13.910 | 1.151 | 1.000× | 12.09× |
| Terminal level | 3.775 | 3.710 | 3.198 | 0.983× | 1.16× |

SET grinding uses 43.7% of main's instructions and Fibonacci uses 45.0%. Inclusive PCS uses 65.5% and 65.1%, respectively. The complete PCS phases remain above the common five-times-native target. Merkle authentication and terminal induction each compute their domain once per query batch. Bus, table, Keccak GKR, Basis and the other PCS algorithms use merged main's implementations; their remaining ratios are not gains from this Keccak pass.

## Measurement and trust

All measurements ran on a shared sixteen-CPU host. The raw records retain load averages for complete-proof runs; earlier setup and parallel-grinding runs exceeded load 100. Instruction counts support the comparison; these phase clocks do not establish quiet-host latency. The standalone twenty-bit grinding comparison in CompStark records locked one- and sixteen-worker wall times, with the same loaded-host limitation. The permutation is about 1.60× native Rust and misses the 1.5× target.

All Lean compilation and test commands run under `systemd-run --user --scope -p MemoryMax=12G --`. The fast definitions have kernel-checked equality proofs. The implementation adds no externs, axioms or compiler-trusted proofs.

## Validation

Full `lake build` and `lake test` pass, including proof/axiom checks, compiled conformance, complete SET/Fibonacci byte identity, certified verification and the 49-entry performance gate. Three complete gate repetitions ratchet the baseline. Every committed instruction ceiling and tolerance is at or below merged main. Raw gate repetitions are retained before baseline clamping in the JSON. The pinned CompStark revision also passes its full build, tests and 116-entry gate.

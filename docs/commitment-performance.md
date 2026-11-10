# Commitment preparation and Basis

The [instruction records](commitment-performance.json) separate program-image serialization from Keccak hashing and compare production PCS phases before and after the commitment preparation changes. Production runs generate complete SET and Fibonacci proofs and compare every byte with leanMultisig revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Each workload uses one worker. Host load exceeded 80 during these diagnostics, so instruction counts are the comparison; phase clocks do not establish wall-time speedups or thread scaling.

## Program image and verifier reuse

`Commit.programBytesStream` traverses the sixteen bytecode columns directly and appends each word's eight little-endian bytes to one buffer. `programSlot` reads operands and flags without constructing the eleven-entry instruction vector and sixteen-slot encoding vector. `programSlot_eq`, `programBytes_code` and `leafBytes_code` prove exact agreement with the public encodings. The compiled regression covers every opcode, all dereference modes, high operand bits, Keccak flags and empty leaf serialization.

| 64 MiB program image phase | Before instructions | After instructions | Reduction |
| --- | ---: | ---: | ---: |
| Serialization | 38,371,467,323 | 7,493,932,816 | 80.47% |
| Keccak-256, including version tag | 6,313,670,588 | 6,313,079,216 | <0.01% |

Serialization and hashing are medians of three samples. The synthetic program has `2^19` identical SET instructions and produces the same 64 MiB table shape as the aggregation guest. This isolates allocation and conversion overhead; it is not a separate Rust serialization comparison. Peak RSS in the direct-serialization screening sample was about 316 MiB, compared with about 2.06 GiB for the list-based serializer.

`Wire.productionVerifier loaded` receives a `Commit.LoadedProgram` with its canonical image and equality proof. Aggregation creates the loaded program once and shares its image with the retained prover, all three heterogeneous verifier announcements and the root check. Announcement-dependent parameters are checked for each proof. `productionFastSetupFromImage_eq` and `productionVerifier_eq` identify the retained setup and every verification decision with their public definitions. The closure captures the image; per-proof serialization reads this immutable buffer. [The program-image measurements](keccak-performance.md#public-program-image) separate one-time encoding from per-proof reads and compare both with native Rust.

The `commit-setup/load`, `commit-setup/program` and `commit-setup/hash` phases are part of `scripts/perf-gate` and `lake test`. The read phase batches one million reads for a stable counter interval. Build the standalone workload with `systemd-run --user --scope -p MemoryMax=12G -- lake build commitSetupBench`. Its FIFO counter protocol is the same one used by the production prover and verifier gates.

## NTT plan preparation

The [CompPoly plan measurements](https://github.com/mitschabaude-bot/CompPoly/blob/f2fab061b77b08eedcb7a9927419a963959f375a/docs/bench-additive-ntt.md#shared-subset-sum-plan-preparation) compare complete small scalar plans at alternating log domains 6 and 7: five alternating A/B rounds are 5.25× faster, with matching digests, stable controls and no SUSPECT rows. The production-size counter intervals include executable startup, complete plan preparation and one input word, ending before the transform: log domain 18 drops from 5,516,381,500 to 533,775,692 instructions, and log domain 19 from 11,209,263,791 to 646,855,268. Startup is included on both sides. These are Lean-to-Lean preparation comparisons; the transform's 15–26× Rust gap remains unchanged.

## Production PCS

CompStark prepares contiguous binary selection arrays once, then uses machine-size witness addresses and one unboxed XOR accumulator inside each projection. Point-window projections and their existing sharing are retained. `projectionXorArray_code` proves the indexing refinement and `projectColumns_code` proves equality of the entire projection matrix.

| Phase | Before Lean M instructions | After Lean M instructions | Rust M instructions | Before / Rust | After / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| SET Basis | 3,422.691 | 2,999.611 | 88.816 | 38.54× | 33.77× |
| Fibonacci Basis | 3,977.029 | 3,552.201 | 88.672 | 44.85× | 40.06× |
| SET extension commitments | 2,202.676 | 2,048.902 | 101.019 | 21.80× | 20.28× |
| Fibonacci extension commitments | 2,202.489 | 2,048.817 | 101.019 | 21.80× | 20.28× |

The pinned CompStark revision also includes the shared binary reconstruction from its main branch. This table isolates the contiguous projection and twiddle preparation changes before incorporating that additional optimization. Final integrated counts are ratcheted in `bench/perf-baseline.json` and copied into the instruction records. All changed setup, Basis and commitment phases retain the gate’s 0.5% tolerance. The SET ring-switching phase had 1.01% variation in the three samples, giving it a 4.03% tolerance under the existing four-times-variation rule.

These PCS rows are one instruction-counter replay per fixture on each side; the committed performance gate independently ratchets three-run medians. Rust medians come from the [matched production PCS measurements](pcs-production.md). The opening phase totals include every nested extension commitment. The production gate also counts the initial commitment, including its plan preparation and Merkle construction, before any PCS opening. Its pinned three-run medians are 3,554.420 M instructions for SET and 3,625.372 M for Fibonacci; a matched before/Rust instruction interval was not captured for this phase. The extension improvement comes from CompPoly's shared subset-sum twiddle preparation, whose refinement preserves every plan multiplier. The transform arithmetic and streaming Merkle implementation are unchanged.

## Remaining work

The NTT transform itself remains about 15–26× Rust, as documented in CompPoly's additive NTT breakdown. Table preparation and matrix application dominate its inner loop; the existing breakdown bounds the total benefit of eliminating long-span movement/control at about 17%, before accounting for work retained by tile fusion. This pass improves plan preparation rather than implementing stage fusion. Merkle remains about 4× Rust without batched hashing. Basis remains above the 5× target despite its instruction reduction. This pass does not establish production aggregation wall times or improved multi-thread scaling.

## Counter provenance

The [process-counter audit](prover-counter-audit.md) traces the Rust PCS denominators here to `pcs-native-production.json`, confirms inherited thread coverage, and gives the current phase comparison. The program-image rows above contain only Lean measurements. Commitment function captures use combined-thread Callgrind `Ir`; those counts are distinct from the hardware phase denominators.

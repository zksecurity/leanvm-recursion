# Keccak and program-image performance

The [kernel and component measurements](https://github.com/zksecurity/CompStark/blob/8fecf317aa88fa8ead0b0456292ec93896ff9e24/docs/keccak-performance.md) include the permutation, Merkle, duplex and grinding comparisons. The reference is unchanged leanMultisig revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`, compiled with `target-cpu=native`. Leanvm uses the certified packed sponge for transcript seeds and program-image hashing, and its PCS transport uses prepared nonce probes with deterministic parallel chunks. `hash_native`, `programBytes_direct_code`, `grind_prepared_code` and `open_prepared_code` preserve the canonical hash, serialized image, complete smallest-nonce grinding result and authenticated opening.

## Public program image

The SET fixture has `2^19` instructions and a 64 MiB column-major image. The serializer allocates one byte buffer and writes each word through two adjacent little-endian stores using CompPoly's approved accessor. The fixed-size invariant is erased in generated C; the inner store loop contains no bounds checks or intermediate lane arrays.

| Phase | Main instructions | Direct instructions | Native Rust instructions | Direct/main | Direct/Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Serialize 64 MiB | 7,485,486,398 | 6,528,156,357 | 75,515,263 | 0.872× | 86.45× |
| Hash framed image | 6,312,948,599 | 2,884,612,904 | 2,343,270,498 | 0.457× | 1.23× |

Rust's serialization reference writes the sixteen precomputed field-slot values of the same repeated SET instruction into its output buffer. Lean also reads each semantic instruction and selects its slot. This reference isolates native serialization cost; it is not a measurement of Rust's whole production setup. Both hash measurements include prefix allocation/copying and production Keccak-256. The reference is `tests/rust/commit-setup.rs`, linked against the unchanged pinned `primitives` crate.

Both implementations check the full image digest `9788726f9934e0ff38382e0bc083ba7cd8903bb06274014657dec86623fd9dcd`. The recurring `commit-setup` gate asserts this digest alongside the image-size check. The direct-store serializer remains far above the goal of a few instructions per byte. Its generated loop retains semantic instruction reads, reference-count operations and Nat index arithmetic.

## Production phases

Values are millions of user instructions. Main's phase values use the published `be2d8743` gate baseline. Main's inclusive PCS values use the three one-worker runs in [the complete NTT phase capture](prover-ntt-followup-phases.json), whose source revision is `f20e7524`. The later GKR changes leave those PCS algorithms unchanged. Candidate phase rows use medians of three single-worker gate runs. Inclusive PCS uses one complete candidate proof per fixture on CPU 5 with one worker; the native Rust rows use one complete proof per fixture with the same affinity and worker count. Every candidate proof matches every Rust byte and passes the certified verifier. Every Rust proof passes native verification and matches all committed binary fixtures. [Raw records](keccak-performance.json) retain binary hashes, dependency pins, complete outputs and counters.

PCS includes its child phases; parent and children must not be added. Rust includes grinding and out-of-domain work inside PCS and exposes no separate phase boundary for them.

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

Full `lake build` and `lake test` pass, including proof/axiom checks, compiled conformance, complete SET/Fibonacci byte identity, certified verification and the 48-entry performance gate. Three complete gate repetitions ratchet the baseline. Every committed instruction ceiling and tolerance is at or below merged main. Raw gate repetitions are retained before baseline clamping in the JSON. The pinned CompStark revision also passes its full build, tests and 116-entry gate.

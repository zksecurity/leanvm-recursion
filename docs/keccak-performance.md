# Keccak and program-image performance

The kernel and component measurements are in CompStark's `docs/keccak-performance.md`. They compare the compiled Lean implementations with unchanged leanMultisig revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`, including its native CPU dispatch. Leanvm uses the same certified packed sponge for transcript seeds, program-image hashing and Merkle hashing, and its PCS transport uses prepared nonce probes with deterministic parallel chunks. `hash_native`, `programBytes_direct_code` and `grind_prepared_code` preserve the canonical hash, serialized image and complete smallest-nonce grinding result.

## Public program image

The SET fixture has `2^19` instructions and a 64 MiB column-major image. The serializer allocates one byte buffer, reads each word through a borrowed instruction and an unboxed result, and writes both little-endian halves through CompPoly's approved accessor. Its fixed-size invariant is erased in generated C; the inner store loop contains no bounds checks or intermediate lane arrays.

| Phase | Main instructions | Packed instructions | Native Rust instructions | Packed/main | Packed/Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Serialize 64 MiB | 7,485,524,157 | 6,528,189,418 | 75,515,263 | 0.872× | 86.45× |
| Hash framed image | 6,313,120,582 | 2,884,626,342 | 2,343,270,498 | 0.457× | 1.23× |

Rust's serialization reference writes the sixteen precomputed field-slot values of the same repeated SET instruction into its output buffer. Lean also reads each semantic instruction and selects its slot. This reference isolates native serialization cost; it is not a measurement of Rust's whole production setup. Both hash measurements include prefix allocation/copying and production Keccak-256. The reference is `tests/rust/commit-setup.rs`, linked against the unchanged pinned `primitives` crate built with `target-cpu=native`.

Both implementations check the full image digest `9788726f9934e0ff38382e0bc083ba7cd8903bb06274014657dec86623fd9dcd`. The recurring `commit-setup` gate asserts this digest, alongside the image-size check. The direct-store serializer remains far above the goal of a few instructions per byte; kernel-checked refinement and a smaller allocation footprint do not close that gap.

Host load exceeded 100 on sixteen CPUs during these measurements. Instruction counts are the comparison; these phase clocks do not establish quiet-host latency. All Lean compilation runs use `systemd-run --user --scope -p MemoryMax=12G --`.

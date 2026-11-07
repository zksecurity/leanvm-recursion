# Packed ring-switch known answers

The external read-only harness in `tests/rust/pcs-fixture.rs` consumes each witness fixture’s `q-keccak.bin` at leanMultisig revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. Each input contains 32,768 polynomial-basis base-field words in canonical little-endian order. SET and Fibonacci share the padded Keccak region; Keccak includes live rows.

The deterministic field value at index `i` has limbs `0x123456789abcdef0 + 31*i`, `0xfedcba9876543210 + i*i`, and `0x8000000000000001 + 17*i`, with wrapping 64-bit arithmetic. The 15 equality-point coordinates use indices `101..115`; the six map challenges use `19..24`. These chosen challenges exercise preparation independently of Fiat–Shamir sampling.

`slices.bin` contains 64 extension values in increasing bit order, with constant, linear and quadratic limbs encoded little-endian. `target.bin` contains the six-map target recombined with the original polynomial-basis powers. `tests/rust/generate-pcs.py /path/to/leanMultisig` regenerates both files, compares Rust’s outputs exactly with one and sixteen threads, and leaves the source checkout untouched. The compiled `pcsTests` executable checks Lean against the complete output bytes.

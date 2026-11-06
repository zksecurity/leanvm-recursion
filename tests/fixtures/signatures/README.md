# Pinned signature known answers

These fixtures are copied from leanEthereum/leanMultisig revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`, copyright (c) 2026 leanEthereum, under Apache-2.0. XMSS comes from `crates/signatures/tests/signatures/ethlib/xmss/verify/verify_valid_known_answer/data.yaml`. SPHINCS comes from `crates/signatures/src/lean_sphincs/known_answer.hex`, with message byte `i` equal to `7*i + 3`, as in that scheme's Rust `known_answer` test. The binary files preserve exactly the key, message and signature bytes of those sources.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `xmss_key.bin` | 32 | `81bb16ac20ad23aeaedb4a3e16a5225ff61740884688c89fb0e4e2c3e54e67dd` |
| `xmss_message.bin` | 32 | `ab5f8b5cb9435354c7b58603592d5faf081e17ceb05f7a7c67f4b666f12ca457` |
| `xmss_signature.bin` | 2404 | `163562b05d7f365f8e1552f1e46ef5433017370afc3e98fd3b8af44e0ba2398b` |
| `sphincs_key.bin` | 32 | `5bffb02cfdb5d5a8f97ab721ab382f472d20fed081e3b37922ab2fd57814b0b5` |
| `sphincs_message.bin` | 32 | `ab5f8b5cb9435354c7b58603592d5faf081e17ceb05f7a7c67f4b666f12ca457` |
| `sphincs_signature.bin` | 7740 | `dbbdeafac5f8b46fe3736c08f4c4fa498964b9b9fb1e1f942d28c86b53c72531` |

# Guest function inventory

Compiler/source revision: `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. All 120 guest functions and 992 compiled ranges are included in [the machine-readable inventory](../tests/fixtures/guest-translation/inventory.json). The [compiled call graph](../tests/fixtures/guest-translation/compiled-calls.dot) includes specialized functions, recursive loop helpers and jump-table-dispatched calls; the [source graph](../tests/fixtures/guest-translation/source-calls.dot) retains inline calls.

The guest emits 488,806 instructions and pads to 524,288. Bytecode occupies 64 MiB in the production sixteen-slot tensor; one instruction contributes 128 bytes. “Own slots” counts instructions attributed by compiler source-line metadata, including repeated inline expansions. The JSON gives every exact entry and length; source ownership of anonymous loop helpers is an attribution by majority nonzero source line, not a proof of correspondence. Effort is estimated person-days for each helper after the common VC framework; shared lemmas overlap, so rows must not be added as independent project estimates.

| Function | Line | Own slots | Compiled ranges | Spec obligation | Days |
| --- | ---: | ---: | ---: | --- | --- |
| `pack64x2` (inline) | 530 | 8882 | 0 | Field.Basic: IsCanonical128, E.ofLimbs, exact limb serialization | 0.5–2 |
| `assert_canonical` | 535 | 8 | 1 | Field.Basic: IsCanonical128, E.ofLimbs, exact limb serialization | 0.5–2 |
| `canonical_limbs` (inline) | 546 | 8 | 0 | Field.Basic: IsCanonical128, E.ofLimbs, exact limb serialization | 0.5–2 |
| `pack_pair` (inline) | 556 | 97 | 0 | Field.Basic: IsCanonical128, E.ofLimbs, exact limb serialization | 0.5–2 |
| `challenge_from_state` (inline) | 570 | 3695 | 0 | Transcript.{Duplex,Correspondence}: exact scalar packing, sponge state and cursor | 1–4 |
| `fs_pack` (inline) | 593 | 6838 | 1 | Transcript.{Duplex,Correspondence}: exact scalar packing, sponge state and cursor | 1–4 |
| `fs_perm` (inline) | 605 | 1882 | 0 | Transcript.{Duplex,Correspondence}: exact scalar packing, sponge state and cursor | 1–4 |
| `fs_perm4` (inline) | 624 | 12 | 0 | Transcript.{Duplex,Correspondence}: exact scalar packing, sponge state and cursor | 1–4 |
| `fs_absorb_nonce` (inline) | 633 | 0 | 0 | Transcript.{Duplex,Correspondence}: exact scalar packing, sponge state and cursor | 0 (not emitted) |
| `fs_perm_pending` (inline) | 642 | 18 | 0 | Transcript.{Duplex,Correspondence}: exact scalar packing, sponge state and cursor | 1–4 |
| `fs_cap` (inline) | 650 | 1410 | 0 | Transcript.{Duplex,Correspondence}: exact scalar packing, sponge state and cursor | 1–4 |
| `fs_load` (inline) | 657 | 1450 | 0 | Transcript.{Duplex,Correspondence}: exact scalar packing, sponge state and cursor | 1–4 |
| `fs_store` (inline) | 664 | 765 | 0 | Transcript.{Duplex,Correspondence}: exact scalar packing, sponge state and cursor | 1–4 |
| `fs_next` (inline) | 672 | 1119 | 0 | Transcript.{Duplex,Correspondence}: exact scalar packing, sponge state and cursor | 1–4 |
| `squeeze` (inline) | 683 | 0 | 0 | Transcript.{Duplex,Correspondence}: exact scalar packing, sponge state and cursor | 0 (not emitted) |
| `exponent_tables` | 694 | 408 | 1 | Field.Generator; Wire.{Announcement,Opening}: bounded exponents, query windows and grinding | 1–4 |
| `g_power_of_word` | 722 | 48 | 1 | Field.Generator; Wire.{Announcement,Opening}: bounded exponents, query windows and grinding | 1–4 |
| `assert_small_g_power` | 738 | 57 | 1 | Field.Generator; Wire.{Announcement,Opening}: bounded exponents, query windows and grinding | 1–4 |
| `log2_ceil_in_the_exponent` (Const template) | 756 | 81 | 2 | Field.Generator; Wire.{Announcement,Opening}: bounded exponents, query windows and grinding | 1–4 |
| `assert_window` (inline) | 775 | 6593 | 0 | Field.Generator; Wire.{Announcement,Opening}: bounded exponents, query windows and grinding | 1–4 |
| `query_window` (inline) | 797 | 3940 | 0 | Field.Generator; Wire.{Announcement,Opening}: bounded exponents, query windows and grinding | 1–4 |
| `query_window_split` (inline) | 807 | 533 | 0 | Field.Generator; Wire.{Announcement,Opening}: bounded exponents, query windows and grinding | 1–4 |
| `decode_query_windows` (Const template) | 825 | 6724 | 45 | Field.Generator; Wire.{Announcement,Opening}: bounded exponents, query windows and grinding | 1–4 |
| `grind_check` (Const template) | 889 | 150 | 1 | Field.Generator; Wire.{Announcement,Opening}: bounded exponents, query windows and grinding | 1–4 |
| `eq_weight` (inline) | 922 | 90 | 0 | Protocol.{TableSumcheck,Bus}; Pcs: equality tensors, row weights and compressed round checks | 1–4 |
| `eqtree` (inline) | 944 | 258 | 0 | Protocol.{TableSumcheck,Bus}; Pcs: equality tensors, row weights and compressed round checks | 1–4 |
| `eqtree_frame` (inline) | 962 | 520 | 0 | Protocol.{TableSumcheck,Bus}; Pcs: equality tensors, row weights and compressed round checks | 1–4 |
| `eq_prefix_chain` | 982 | 16 | 1 | Protocol.{TableSumcheck,Bus}; Pcs: equality tensors, row weights and compressed round checks | 1–4 |
| `eq_prefix_run` (Const template) | 992 | 4264 | 41 | Protocol.{TableSumcheck,Bus}; Pcs: equality tensors, row weights and compressed round checks | 1–4 |
| `plus_one_run` (Const template) | 1001 | 1785 | 34 | Protocol.{TableSumcheck,Bus}; Pcs: equality tensors, row weights and compressed round checks | 1–4 |
| `rs_eq_rows` (Const template) | 1007 | 8015 | 9 | Protocol.{TableSumcheck,Bus}; Pcs: equality tensors, row weights and compressed round checks | 1–4 |
| `rs_eq_run` | 1029 | 93 | 2 | Protocol.{TableSumcheck,Bus}; Pcs: equality tensors, row weights and compressed round checks | 1–4 |
| `fold_final_msg` (Const template) | 1058 | 282 | 4 | Protocol.{TableSumcheck,Bus}; Pcs: equality tensors, row weights and compressed round checks | 1–4 |
| `sumcheck_round4` | 1079 | 12 | 1 | Protocol.{TableSumcheck,Bus}; Pcs: equality tensors, row weights and compressed round checks | 1–4 |
| `gkr_rounds` (Const template) | 1098 | 230 | 5 | Protocol.{TableSumcheck,Bus}; Pcs: equality tensors, row weights and compressed round checks | 1–4 |
| `batch_sumcheck` (Const template) | 1124 | 191 | 1 | Protocol.{TableSumcheck,Bus}; Pcs: equality tensors, row weights and compressed round checks | 1–4 |
| `verify_merkle_path` (inline) | 1145 | 0 | 0 | Commit.{Merkle,Bytes}; Semantics.Keccak: ordered digest pairs and authenticated paths/caps | 0 (not emitted) |
| `verify_merkle_cap` (Const template) | 1163 | 5426 | 5 | Commit.{Merkle,Bytes}; Semantics.Keccak: ordered digest pairs and authenticated paths/caps | 2–5 |
| `opening_fold` | 1220 | 18 | 1 | Pcs.{Verifier,Weights}; Wire.{Readers,ScalarMerkle}: transcript order, queried rows, shared caps and terminal claims | 3–8 |
| `opening_ood_point` (Const template) | 1236 | 357 | 17 | Pcs.{Verifier,Weights}; Wire.{Readers,ScalarMerkle}: transcript order, queried rows, shared caps and terminal claims | 3–8 |
| `opening_final_message` (Const template) | 1250 | 112 | 4 | Pcs.{Verifier,Weights}; Wire.{Readers,ScalarMerkle}: transcript order, queried rows, shared caps and terminal claims | 3–8 |
| `opening_row_weights` (Const template) | 1272 | 28 | 2 | Pcs.{Verifier,Weights}; Wire.{Readers,ScalarMerkle}: transcript order, queried rows, shared caps and terminal claims | 3–8 |
| `walk_window` (inline) | 1297 | 36142 | 0 | Pcs.{Verifier,Weights}; Wire.{Readers,ScalarMerkle}: transcript order, queried rows, shared caps and terminal claims | 3–8 |
| `walk_path` (Const template) | 1312 | 19761 | 45 | Pcs.{Verifier,Weights}; Wire.{Readers,ScalarMerkle}: transcript order, queried rows, shared caps and terminal claims | 3–8 |
| `opening_query` (inline) | 1351 | 15325 | 56 | Pcs.{Verifier,Weights}; Wire.{Readers,ScalarMerkle}: transcript order, queried rows, shared caps and terminal claims | 3–8 |
| `opening_queries` (Const template) | 1397 | 2921 | 56 | Pcs.{Verifier,Weights}; Wire.{Readers,ScalarMerkle}: transcript order, queried rows, shared caps and terminal claims | 3–8 |
| `residual_query` (inline) | 1423 | 63006 | 128 | Pcs.{Verifier,Weights}; Wire.{Readers,ScalarMerkle}: transcript order, queried rows, shared caps and terminal claims | 3–8 |
| `open_stacked` (Const template) | 1434 | 73779 | 172 | Pcs.{Verifier,Weights}; Wire.{Readers,ScalarMerkle}: transcript order, queried rows, shared caps and terminal claims | 12–20 |
| `verify_bus_gkr` | 1772 | 550 | 4 | Protocol.Bus; Wire: bus GKR transcript and emitted algebraic claims | 8–15 |
| `index_mle` (Const template) | 1947 | 2874 | 34 | Arithmetization; Wire: selector weights, six instruction tables and public-input cells | 1–4 |
| `sel_eq_nibble` (inline) | 1960 | 116 | 1 | Arithmetization; Wire: selector weights, six instruction tables and public-input cells | 1–4 |
| `sel_g_nibble` (inline) | 1978 | 66 | 0 | Arithmetization; Wire: selector weights, six instruction tables and public-input cells | 1–4 |
| `sel_partial_nibble` (Const template) | 1992 | 12 | 4 | Arithmetization; Wire: selector weights, six instruction tables and public-input cells | 1–4 |
| `shared_selector_tables` | 1999 | 93 | 1 | Arithmetization; Wire: selector weights, six instruction tables and public-input cells | 1–4 |
| `assert_digit` (inline) | 2026 | 514 | 0 | Arithmetization; Wire: selector weights, six instruction tables and public-input cells | 1–4 |
| `block_selector_tab` (Const template) | 2039 | 1141 | 34 | Arithmetization; Wire: selector weights, six instruction tables and public-input cells | 1–4 |
| `block_selector` (Const template) | 2061 | 5680 | 34 | Arithmetization; Wire: selector weights, six instruction tables and public-input cells | 1–4 |
| `padding_weight` (Const template) | 2079 | 3810 | 29 | Arithmetization; Wire: selector weights, six instruction tables and public-input cells | 1–4 |
| `verify_tables` | 2113 | 4148 | 2 | Arithmetization; Wire: selector weights, six instruction tables and public-input cells | 12–20 |
| `carry_step` (inline) | 2543 | 49 | 0 | Keccak.Gkr; Wire: packed-lane shifts, carries and exact Keccak reduction transcript | 2–5 |
| `carry_wrap` (inline) | 2561 | 20 | 0 | Keccak.Gkr; Wire: packed-lane shifts, carries and exact Keccak reduction transcript | 2–5 |
| `keccak_shifts_eq` (inline) | 2574 | 151 | 0 | Keccak.Gkr; Wire: packed-lane shifts, carries and exact Keccak reduction transcript | 2–5 |
| `fold_node` (inline) | 2631 | 1080 | 0 | Keccak.Gkr; Wire: packed-lane shifts, carries and exact Keccak reduction transcript | 2–5 |
| `fold_shifts` (inline) | 2642 | 6 | 0 | Keccak.Gkr; Wire: packed-lane shifts, carries and exact Keccak reduction transcript | 2–5 |
| `keccak_form` (inline) | 2659 | 428 | 0 | Keccak.Gkr; Wire: packed-lane shifts, carries and exact Keccak reduction transcript | 2–5 |
| `slice_weight` (inline) | 2689 | 94 | 0 | Keccak.Gkr; Wire: packed-lane shifts, carries and exact Keccak reduction transcript | 2–5 |
| `keccak_layer` (Const template) | 2698 | 2209 | 6 | Keccak.Gkr; Wire: packed-lane shifts, carries and exact Keccak reduction transcript | 2–5 |
| `keccak_plain_rounds` (Const template) | 2882 | 82 | 2 | Keccak.Gkr; Wire: packed-lane shifts, carries and exact Keccak reduction transcript | 2–5 |
| `keccak_slot_lanes` (inline) | 2911 | 150 | 0 | Keccak.Gkr; Wire: packed-lane shifts, carries and exact Keccak reduction transcript | 2–5 |
| `verify_keccak` | 2927 | 1056 | 4 | Keccak.Gkr; Wire: packed-lane shifts, carries and exact Keccak reduction transcript | 12–20 |
| `ring_map` (inline) | 3097 | 606 | 1 | Protocol.RingSwitch; Compiled.Terminal: placement, selectors and opening endpoint | 2–6 |
| `ring_switch_target` | 3106 | 68 | 1 | Protocol.RingSwitch; Compiled.Terminal: placement, selectors and opening endpoint | 2–6 |
| `ring_switch_weight` | 3126 | 339 | 1 | Protocol.RingSwitch; Compiled.Terminal: placement, selectors and opening endpoint | 2–6 |
| `certify_placement` | 3138 | 481 | 1 | Protocol.RingSwitch; Compiled.Terminal: placement, selectors and opening endpoint | 2–6 |
| `column_selector` (Const template) | 3185 | 1096 | 29 | Protocol.RingSwitch; Compiled.Terminal: placement, selectors and opening endpoint | 2–6 |
| `selector_tables` | 3215 | 465 | 1 | Protocol.RingSwitch; Compiled.Terminal: placement, selectors and opening endpoint | 2–6 |
| `check_opening_terminal` | 3238 | 1807 | 2 | Protocol.RingSwitch; Compiled.Terminal: placement, selectors and opening endpoint | 2–6 |
| `verify_sub` | 3325 | 1176 | 1 | Recursion.verifyDeferred: exact announced layout and fresh emitted bytecode claim | 8–15 |
| `is_child` (inline) | 3529 | 798 | 0 | Signatures.{Xmss.Scheme,Verify}: byte-exact leanXMSS address, WOTS and Merkle folds | 2–5 |
| `chain_tip` (inline) | 3541 | 0 | 0 | Signatures.{Xmss.Scheme,Verify}: byte-exact leanXMSS address, WOTS and Merkle folds | 0 (not emitted) |
| `walk` (inline) | 3548 | 62706 | 1 | Signatures.{Xmss.Scheme,Verify}: byte-exact leanXMSS address, WOTS and Merkle folds | 2–5 |
| `walk_group` (inline) | 3577 | 26983 | 0 | Signatures.{Xmss.Scheme,Verify}: byte-exact leanXMSS address, WOTS and Merkle folds | 2–5 |
| `leaf_word` (inline) | 3587 | 0 | 0 | Signatures.{Xmss.Scheme,Verify}: byte-exact leanXMSS address, WOTS and Merkle folds | 0 (not emitted) |
| `wots_leaf` (inline) | 3599 | 215 | 0 | Signatures.{Xmss.Scheme,Verify}: byte-exact leanXMSS address, WOTS and Merkle folds | 2–5 |
| `lx_levels` (inline) | 3609 | 27904 | 0 | Signatures.{Xmss.Scheme,Verify}: byte-exact leanXMSS address, WOTS and Merkle folds | 2–5 |
| `lx_window` (inline) | 3636 | 2295 | 0 | Signatures.{Xmss.Scheme,Verify}: byte-exact leanXMSS address, WOTS and Merkle folds | 2–5 |
| `lx_top_window` (inline) | 3645 | 256 | 0 | Signatures.{Xmss.Scheme,Verify}: byte-exact leanXMSS address, WOTS and Merkle folds | 2–5 |
| `verify_lean_xmss` (inline) | 3652 | 16041 | 0 | Signatures.{Xmss.Scheme,Verify}: byte-exact leanXMSS address, WOTS and Merkle folds | 8–15 |
| `sp_from_bytes` (inline) | 3731 | 126 | 0 | Signatures.{Sphincs.Scheme,Verify}: byte-exact FORS/WOTS/hypertree verification | 2–5 |
| `sp_bit` (inline) | 3751 | 0 | 0 | Signatures.{Sphincs.Scheme,Verify}: byte-exact FORS/WOTS/hypertree verification | 0 (not emitted) |
| `sp_shifts` (inline) | 3762 | 506 | 0 | Signatures.{Sphincs.Scheme,Verify}: byte-exact FORS/WOTS/hypertree verification | 2–5 |
| `sp_place` (inline) | 3772 | 82 | 0 | Signatures.{Sphincs.Scheme,Verify}: byte-exact FORS/WOTS/hypertree verification | 2–5 |
| `sp_fors_tree` (inline) | 3792 | 1039 | 0 | Signatures.{Sphincs.Scheme,Verify}: byte-exact FORS/WOTS/hypertree verification | 2–5 |
| `sp_wots` | 3816 | 1484 | 1 | Signatures.{Sphincs.Scheme,Verify}: byte-exact FORS/WOTS/hypertree verification | 2–5 |
| `sp_path` (inline) | 3847 | 85 | 0 | Signatures.{Sphincs.Scheme,Verify}: byte-exact FORS/WOTS/hypertree verification | 2–5 |
| `sp_upper_layer` (inline) | 3868 | 22 | 0 | Signatures.{Sphincs.Scheme,Verify}: byte-exact FORS/WOTS/hypertree verification | 2–5 |
| `verify_sig_lean_sphincs` | 3881 | 378 | 1 | Signatures.{Sphincs.Scheme,Verify}: byte-exact FORS/WOTS/hypertree verification | 8–15 |
| `statement_digest` | 3973 | 88 | 1 | Recursion.Statement.publicInput: hash the guest-decoded lists, DA and carried claim to the actual VM input | 3–6 |
| `zero_state` (inline) | 4015 | 42 | 0 | Recursion.{Statement,Coverage}: ordered digest with multiplicities and positional support coverage of decoded lists | 2–6 |
| `list_split` | 4021 | 33 | 1 | Recursion.{Statement,Coverage}: ordered digest with multiplicities and positional support coverage of decoded lists | 2–6 |
| `claim_list_digest` | 4039 | 1539 | 3 | Recursion.{Statement,Coverage}: ordered digest with multiplicities and positional support coverage of decoded lists | 2–6 |
| `claim_list_last` (Const template) | 4073 | 1603 | 17 | Recursion.{Statement,Coverage}: ordered digest with multiplicities and positional support coverage of decoded lists | 2–6 |
| `child_claims` (inline) | 4085 | 3756 | 2 | Recursion.{Statement,Coverage}: ordered digest with multiplicities and positional support coverage of decoded lists | 2–6 |
| `child_claim_list_digest` | 4101 | 62 | 1 | Recursion.{Statement,Coverage}: ordered digest with multiplicities and positional support coverage of decoded lists | 2–6 |
| `child_claim_list_any` | 4125 | 909 | 1 | Recursion.{Statement,Coverage}: ordered digest with multiplicities and positional support coverage of decoded lists | 2–6 |
| `child_claims_mono` (inline) | 4149 | 2962 | 2 | Recursion.{Statement,Coverage}: ordered digest with multiplicities and positional support coverage of decoded lists | 2–6 |
| `child_claim_list_mono` | 4170 | 886 | 1 | Recursion.{Statement,Coverage}: ordered digest with multiplicities and positional support coverage of decoded lists | 2–6 |
| `child_claim_list_mono_last` (Const template) | 4204 | 1160 | 17 | Recursion.{Statement,Coverage}: ordered digest with multiplicities and positional support coverage of decoded lists | 2–6 |
| `child_claim_list_last` (Const template) | 4220 | 1059 | 17 | Recursion.{Statement,Coverage}: ordered digest with multiplicities and positional support coverage of decoded lists | 2–6 |
| `da_verify` | 4238 | 206 | 5 | GuestInterface.DaChecked: direct DA dual-code membership and digest; separate leanDA specification bridge required | 3–8 |
| `da_row_shape` | 4281 | 29 | 1 | GuestInterface.DaChecked: direct DA dual-code membership and digest; separate leanDA specification bridge required | 3–8 |
| `da_verify_column` | 4293 | 64 | 2 | GuestInterface.DaChecked: direct DA dual-code membership and digest; separate leanDA specification bridge required | 3–8 |
| `da_verify_cell` | 4310 | 922 | 1 | GuestInterface.DaChecked: direct DA dual-code membership and digest; separate leanDA specification bridge required | 3–8 |
| `da_levels` (Const template) | 4325 | 2499 | 66 | GuestInterface.DaChecked: direct DA dual-code membership and digest; separate leanDA specification bridge required | 3–8 |
| `da_vector` | 4336 | 70 | 1 | GuestInterface.DaChecked: direct DA dual-code membership and digest; separate leanDA specification bridge required | 3–8 |
| `da_factors` (Const template) | 4358 | 1528 | 2 | GuestInterface.DaChecked: direct DA dual-code membership and digest; separate leanDA specification bridge required | 3–8 |
| `da_expand` (Const template) | 4369 | 1958 | 2 | GuestInterface.DaChecked: direct DA dual-code membership and digest; separate leanDA specification bridge required | 3–8 |
| `da_column_offsets` | 4385 | 628 | 8 | GuestInterface.DaChecked: direct DA dual-code membership and digest; separate leanDA specification bridge required | 3–8 |
| `main` | 4406 | 1100 | 5 | GuestChecks on GuestData.statement; decoded statement.publicInput = execution input; signature/child/coverage/DA composition | 10–20 |
| `aggregate_claims` | 4585 | 512 | 3 | Recursion.Batch: transcript, fresh-before-carried powers, compressed sumcheck and leaf zero-point arm | 6–12 |

Builtin calls are compiler syntax, rather than imported Python implementations. The `builtins` field records every used name and static source occurrence count; `snark_lib.py` supplies editor stubs and contributes no separately linked bytecode. Advice builtins contribute unconstrained memory choices; source assertions and ISA relations must justify every property. `StackBuf`, `HeapBuf`, slices, loops, matches and arithmetic require compiler-layout/operation contracts rather than proofs of the Python stubs.

## Compiler builtin stubs

| Builtin | Line | Guest callers | Contract |
| --- | ---: | ---: | --- |
| `f192` | 51 | 0 | Compiler lowering and frame/heap layout; no linked Python implementation |
| `hint_decompose_bits` | 61 | 4 | Universally quantified committed-memory advice; no semantic guarantee from the hint |
| `hint_decompose_bits_exponent` | 68 | 5 | Universally quantified committed-memory advice; no semantic guarantee from the hint |
| `hint_decompose_digits_exponent` | 75 | 3 | Universally quantified committed-memory advice; no semantic guarantee from the hint |
| `hint_windows_exponent` | 83 | 2 | Universally quantified committed-memory advice; no semantic guarantee from the hint |
| `hint_log2_ceil` | 91 | 1 | Universally quantified committed-memory advice; no semantic guarantee from the hint |
| `const` | 101 | 47 | Compiler lowering and frame/heap layout; no linked Python implementation |
| `log` | 114 | 26 | Compiler lowering and frame/heap layout; no linked Python implementation |
| `inline` | 123 | 0 | Compiler lowering and frame/heap layout; no linked Python implementation |
| `match` | 127 | 14 | Compiler lowering and frame/heap layout; no linked Python implementation |
| `mul_range` | 140 | 19 | Compiler lowering and frame/heap layout; no linked Python implementation |
| `unroll` | 149 | 79 | Compiler lowering and frame/heap layout; no linked Python implementation |
| `HeapBuf` | 157 | 23 | Compiler lowering and frame/heap layout; no linked Python implementation |
| `StackBuf` | 168 | 66 | Compiler lowering and frame/heap layout; no linked Python implementation |
| `addr` | 176 | 3 | Compiler lowering and frame/heap layout; no linked Python implementation |
| `hint_witness` | 186 | 25 | Universally quantified committed-memory advice; no semantic guarantee from the hint |
| `assert_in_k` | 204 | 7 | Semantics.Step.executeWith.jump: all three operands are base-field values even on fall-through |
| `assert_gpow` | 210 | 1 | Semantics.Step.executeWith.deref and MemImage.read: bounded exponent address |
| `hint_f192_limbs` | 216 | 6 | Universally quantified committed-memory advice; no semantic guarantee from the hint |
| `keccak` | 223 | 18 | Semantics.Keccak: exact byte padding, cell layouts and permutation constraints |
| `keccak_cells` | 254 | 12 | Semantics.Keccak: exact byte padding, cell layouts and permutation constraints |

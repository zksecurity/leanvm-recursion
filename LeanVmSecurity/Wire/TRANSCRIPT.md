# Production transcript and typed-model alignment

The production source is leanEthereum/leanMultisig revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`. This table describes `verifier::verify_execution`, including every absorbed scalar and every squeeze on an accepting execution. Rejected executions consume a prefix. The comparison is against this repository's `Compiled.presentation`, its observer, the composed protocols, and the pinned ArkLib fork. The byte-level codec, acceptance transfer and soundness wrappers are described in [the wire interface](README.md).

## Conventions and source map

`A` absorbs one extension-field element `E = (c0,c1,c2)`; `S` returns one `E` from lanes 0–2 after a Keccak-f permutation. All ordinary absorptions use `DS_OBSERVE = 1`; the grinding nonce uses `DS_POW_NONCE = 4`. A scalar occupies four rate lanes `(c0,c1,c2,tag)`. Four scalars fit in the rate; absorbing a fifth first permutes the pending four. Every `S` permutes, even with nothing pending. These implicit rate-flush permutations are not additional squeezes. The capacity is lanes 16–24. Merkle hints, reconstructed coefficients, query indices, and derived claims are not separately absorbed.

The seed is `Keccak-f(iv_words[0..4] ++ public_input_words[0..4] ++ zeros[0..17])`, from a zero state, with no scalar domain tags. The IV is `Keccak-256(b"leanvm-v1" ++ concat(LE64(word) for word in bytecode_table))`. The input is four little-endian 64-bit words. A digest sent later is two tagged scalars `(w0,w1,0)`, `(w2,w3,0)` in that order. A proof stream scalar is 24 little-endian bytes; its three limbs are unrestricted except where a particular read checks them.

Let `h_t = max(floor_t, ceil(log₂(max(1,rows_t))))`, with `floor = [0,0,0,0,0,9]`; `H = max_t h_t`; `p = h_5 − 4`; `D` is the push-bus stacked leaf depth; `n` is the committed stack log-size; and `r` is the announced inverse-rate exponent. The production table widths are `W = [15,15,8,15,14,90]`, in XOR, MUL_NATIVE, SET_CONSTANT, DEREF, JUMP, KECCAK order. The bytecode table has `16 * 2^k_bc` words, including its zero coordinates.

The WHIR schedule has `f_0 = 6`, then `f_l = 4`, until the remaining dimension is at most five. Write `m_l = n − Σ_{j≤l} f_j`, `r_l = r + 3l`, `d_l = m_l + r_l`, and `q_l = WHIR_QUERIES[r−1][n−15][l]`. Its query block consumes `u_l = ceil(q_l / floor(192/d_l))` squeezes. Each squeeze supplies consecutive disjoint `d_l`-bit windows of the little-endian 192-bit scalar, including windows crossing limb boundaries; unused windows are discarded. Production checks `15 ≤ n ≤ 28`, `1 ≤ r ≤ 4`, and that the tabulated query ladder has the derived length. `Instance.productionSchedule` checks these rate and dimension ranges and uses the exact production query table; Johnson choices supply only the analysis slack.

Read the main table top to bottom. A block's loop repeats all its rows before continuing: bus layers descend from `remaining = D` with `used = 0`; each layer chooses `s = 1` if `remaining` is odd and `s = 2` otherwise, runs its rounds `i = 0..used−1` and its remaining rows, then sets `remaining -= s`, `used += s`. The first bus layer therefore has no sumcheck rounds. Keccak layers run `a = 0..11`, each executing its complete pack loop and position loop. WHIR levels run `l = 0..L−1`, each executing its fold loop, its branch, and its boundary before the next level. Closing runs only at the last level. Counts are per occurrence, not totals over their enclosing loops.

Production source references: [seed, scalar reads, compression, nonce, and finish](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/verifier/src/transcript.rs); [execution order and setup](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/verifier/src/lib.rs); [bus and tables](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/verifier/src/bus.rs); [Keccak](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/verifier/src/keccak.rs); [WHIR](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/verifier/src/whir.rs); [ring switching](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/verifier/src/ring_switch.rs).

Independent prover-side cross-checks: [FiatShamirState](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/fiat_shamir/src/lib.rs), [proof transport and add_round_poly](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/fiat_shamir/src/transcript.rs), [WHIR send_msg/open and introduce/glue](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/pcs/src/whir.rs), [WHIR configuration](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/pcs/src/whir_config.rs), [Merkle transport](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/pcs/src/merkle.rs), and [setup announcement](https://github.com/leanEthereum/leanMultisig/blob/9d8bce818aa7c7e18e67026e522a9b1539d0a57d/crates/leanvm_core/src/cpu/mod.rs). The comment in `pcs/whir.rs` describing an initial zero-bit grind is inconsistent with the active configuration: `QUERY_GRINDING_BITS` and every production level's configured value are 17; the checked verifier and honest trace use 17.

## Exact ordered absorb/squeeze table

“Same” in the typed column identifies the corresponding operation and payload encoding. The honest-fixture replay checks the corresponding challenge values. The typed implementation is [Presentation.lean](../Compiled/Presentation.lean), with [Transcript.lean](../Compiled/Transcript.lean) supplying the observer; Keccak's authored wire is [Gkr/Protocol.lean](../Keccak/Gkr/Protocol.lean), and its initial instance point is reused from the table phase by [Compose/Protocol.lean](../Compose/Protocol.lean).

| Order / loop | Production item, type, and coordinate order | Operation | Count | Tag | Typed corresponding item |
| --- | --- | --- | --- | --- | --- |
| Seed | IV words, then public-input words, then 17 zero lanes | Seed permutation | 1 | None | Same layout in `initialState` / `Transcript.seed`; `Commit.decodeProgram_eq_some_iff` and `Compiled.accept_program` bind the canonical sixteen-column bytes to `Program`. |
| Setup | Memory log-size as `(log_memory,0,0) : E` | A | 1 | 1 | Same checked `announce` before the initial root. |
| Setup | Six executed-row counts as `(rows_t,0,0) : E`, `t = 0..5` | A | 6 | 1 | Same checked setup announcement. |
| Setup | Inverse-rate exponent `(r,0,0) : E` | A | 1 | 1 | Same checked setup announcement, including the indexed exponent in 1–4. |
| Commitment | Initial base-field word's root, low digest half then high | A | 2 | 1 | Same `merkle` / `digestEvents`. |
| Bus | Fingerprint coordinates `alpha_0..alpha_3 : E` | S | 4 | None | Same; first four outputs of the grouped five-squeeze bus draw. |
| Bus | Fingerprint shift `beta : E` | S | 1 | None | Same; fifth output of that draw. |
| Bus | Shared push/pull root, then count root, each `E` | A | 2 | 1 | Same two-scalar sender. |
| Each bus layer | Tree combiner `lambda : E` | S | 1 | None | Same `grandProduct` combiner. |
| Each bus-layer round `i` | Cofactor coefficients `c1..c_(2^s) : E`; `c0` is reconstructed from current claim and old equality coordinate | A | `2^s` | 1 | Same cofactor tail; `GrandProduct.cofactorOps` reconstructs its constant from the running claim and equality coordinate. |
| Each bus-layer round `i` | New coordinate `x_i : E` | S | 1 | None | Same live scalar branch of the rejection-valued round. |
| Each bus layer | Child values: push's `2^s` children, pull's, then count's | A | `3 * 2^s` | 1 | Same tree-major, then child-major order. |
| Each bus layer | Child interpolation coordinates `y_0..y_(s−1) : E` | S | `s` | None | Same; the next point is `y ++ x`. |
| Bus boundary | Three memory-limb evaluations | A | 3 | 1 | Same first three entries of the five boundary values. |
| Bus boundary | Memory-finalize count evaluation | A | 1 | 1 | Same fourth boundary value. |
| Bus boundary | Bytecode-finalize count evaluation | A | 1 | 1 | Same fifth boundary value; bytecode evaluation itself is computed publicly and is not absorbed. |
| Table entry | AIR/bus batching challenge `xi : E` | S | 1 | None | Same `tablePresentation` draw. |
| Each table round `j = 0..H−1` | Cubic coefficients `(c0,c2,c3) : E³` | A | 3 | 1 | **Same compressed message already:** `TableSumcheck.Message = Sumcheck.CompressedMessage E 2`, `compressedOps 2`. |
| Each table round `j` | Descending-coordinate challenge `z_(H−1−j) : E` | S | 1 | None | Same; both reverse the challenges into physical-coordinate order. |
| Each table `t = 0..5` | Values of its logical columns in production local-column order | A | `W_t` | 1 | Same `tableValueWidth` / `tableValueColumn` encoding: metadata13, input25, output25, counts27 for Keccak; middle lanes belong to GKR’s committed-state opening. |
| Public input | Public-memory boundary challenge `eta : E` | S | 1 | None | Same; no public-input re-absorption here. |
| Keccak entry | Segment coordinate `sigma : E` | S | 1 | None | Same two-segment specialization. The `h_5` instance coordinates come from the table point and cause no extra squeezes. |
| Keccak entry | Lane coordinates `v_0..v_4 : E` | S | 5 | None | Same five scalar draws. |
| Keccak entry | Committed-middle weighted claim `middle : E` | A | 1 | 1 | Same scalar message. |
| Each Keccak layer `a` | Product polynomial `U_a`, coefficients 0..46 | A | 47 | 1 | Same full product vector; it is not a compressed sumcheck message. |
| Each Keccak layer `a` | Product-evaluation point `s_a : E` | S | 1 | None | Same product-point challenge. |
| Each layer pack/segment round `i = 0..p` | Quadratic cofactor coefficients `(c1,c2) : E²`; equality coordinate is the incoming claim's coordinate `r_i` | A | 2 | 1 | Same two-scalar cofactor tail; `cofactorOps r_i` reconstructs the quadratic from the current claim and evaluates its equality-factored cubic. |
| Each layer pack/segment round `i` | New pack/segment coordinate `r'_i : E` | S | 1 | None | Same scalar draw. Production updates the value by `(1+r_i+r'_i) * q(r'_i)` and accumulates that equality scale. |
| Each layer position round `j = 0..10` | Cubic coefficients `(c0,c2,c3) : E³` | A | 3 | 1 | Same `CompressedMessage E 2` carrier and `compressedOps 2` decoding. |
| Each layer position round `j` | Position coordinate, low bit-coordinate first | S | 1 | None | Same scalar draw. |
| Each Keccak layer `a` | Three shifted evaluations `(t0,t1,t2) : E³` | A | 3 | 1 | Same sender. |
| Each Keccak layer `a` | Shifted-claim combiner `beta_a : E` | S | 1 | None | Same scalar draw. |
| Each committed-output slot round `j = 0..5` | Quadratic coefficients `(c0,c2) : E²` | A | 2 | 1 | Same `CompressedMessage E 1` carrier and `compressedOps 1` decoding. |
| Each committed-output slot round `j` | Output slot coordinate `u_j : E` | S | 1 | None | Same scalar draw. |
| Keccak output opening | Claimed middle-state word at the output slot point | A | 1 | 1 | Same `outputValue` sender. |
| Each input-low round `j = 0..3` | Quadratic coefficients `(c0,c2) : E²` | A | 2 | 1 | Same compressed quadratic pair in the first four input rounds. |
| Each input-low round `j` | Low instance coordinate `b_j : E` | S | 1 | None | Same scalar draw. |
| Each input-slot round `j = 0..5` | Quadratic coefficients `(c0,c2) : E²` | A | 2 | 1 | Same compressed quadratic pair in the last six input rounds. |
| Each input-slot round `j` | Input slot coordinate `w_j : E` | S | 1 | None | Same scalar draw. |
| Keccak exit | Slice claims `slice_0..slice_63 : E` | A | 64 | 1 | Same slice vector. |
| Ring switch | Six stage challenges, for Frobenius shifts 32,16,8,4,2,1 | S | 6 | None | Same six scalar draws; no prover messages. |
| Stacked opening | Claim-batching challenge `rho : E` | S | 1 | None | Same initial `whirPresentation` batching draw. |
| WHIR entry | Initial running quadratic's `(c0,c2) : E²` | A | 2 | 1 | Same compressed quadratic pair. |
| Each level fold `i = 0..f_l−1` | Fold coordinate `s_(l,i) : E` | S | 1 | None | Same scalar draw. |
| Each level fold `i` | Next running quadratic's `(c0,c2) : E²`, immediately after that fold | A | 2 | 1 | Same compressed pair; the last iteration supplies the retained residual lookahead before the boundary. |
| Nonlast-level branch | Root of the next extension-field word, low half then high | A | 2 | 1 | Same commitment position. |
| Nonlast-level branch | Next word's OOD coordinates, low-coordinate first | S | `m_l` | None | Same `vectorDraw m_l`. |
| Nonlast-level branch | OOD value `a_l : E` | A | 1 | 1 | Same scalar sender. |
| Nonlast-level branch | OOD intro quadratic's `(c0,c2) : E²` | A | 2 | 1 | Same separate OOD intro before grinding, retained by the causal projection. |
| Last-level branch instead | Plain residual table, numeric Boolean index 0..`2^m_l−1` | A | `2^m_l` | 1 | Same table sender; replaces the preceding four nonlast-branch rows. |
| Each level boundary | Grinding nonce `nonce_l : E` | A | 1 | 4 | Same tagged nonce. The verifier accepts any three-limb nonce clearing its check; the honest prover emits `(smallest_u64_nonce,0,0)`. |
| Each level boundary | Discarded grinding challenge, low 17 bits of `c0` checked zero | S | 1 | None | Same `grind 17`; no authored challenge rank. |
| Each level boundary | Squeezes providing `q_l` column queries | S | `u_l` | None | Same packed-window `queryDraw` shape for the same schedule/query counts; one grouped challenge rank. |
| Each level boundary | Level-batching challenge `lambda_l : E` | S | 1 | None | Same next-level entry challenge, or last-level final batching challenge. |
| Each level boundary | Authenticate queried rows and sibling hints | No absorb/squeeze | 0 | None | Same Merkle role and initial live width `ceil(placed / 2^m_0)`, restored with a zero prefix to the full leaf width. Later leaves have `3 * 2^f_l` words. |
| Each level boundary | Query intro quadratic's `(c0,c2) : E²`, after `lambda_l` | A | 2 | 1 | Same separate query intro; the projection forms the combined pair without absorbing it. At a nonlast level continue with the next level's first fold without a second batching challenge. |
| Each final closing round `j = 0..m_last−1` | Remaining coordinate `z_j : E` | S | 1 | None | Same scalar draw, after the combined intro polynomial has been formed. |
| Final closing round, only if `j+1 < m_last` | Next quadratic's `(c0,c2) : E²` | A | 2 | 1 | Same compressed quadratic pair. No polynomial follows the last squeeze. |
| Finish | Terminal equation and exhaustion of both scalar and Merkle streams | No absorb/squeeze | 0 | None | Typed acceptance checks algebra/authentication; exact byte-stream exhaustion belongs to the parser. |

For a plain degree-`d` sumcheck message, production transmits `(c0,c2,...,cd)` and reconstructs `c1 = claim + Σ_{j≥2} cj`. For an equality-factored cofactor, it transmits `(c1,...,cd)` and reconstructs `c0 = claim + r * Σ_{j≥1} cj`. All additions are in characteristic two. The latter is not the ordinary Boolean compressed encoding: its check is `(1+r)q(0) + r q(1) = claim`. Keccak pack rounds additionally multiply the decoded quadratic by `1+r+X` to obtain the typed full cubic. Merely inserting one omitted coefficient does not recover that cubic.

The physical Keccak layout stores the 25 input lanes and 25 middle lanes in slots 0..49 of `q_keccak`, then aliases semantic columns 0..13 into slots 50..63. Only semantic count columns 14..39 receive independent physical pieces. [Instance.Physical](../Instance/Physical.lean) enumerates the production global-column order and sorts it stably by descending size, fixing the stack offsets and live-word count. [claimDestination](../Protocol/Model.lean) distinguishes the metadata aliases, input/middle slots and virtual outputs while retaining the 115-coordinate semantic row. `TableSumcheck.Values` has the 90-coordinate production carrier, whose injective coordinate map excludes middle lanes.

## Honest-proof trace and row-by-row check

Run `python3 tests/rust/generate-transcript.py /path/to/pinned/leanMultisig` from the repository. The harness follows [generate-vectors.py](../../tests/rust/generate-vectors.py)'s temporary-wrapper pattern. [transcript-fixture.rs](../../tests/rust/transcript-fixture.rs) calls the unmodified pinned prover on two assembled SET instructions: store 7 at offset exponent 2, then a final unexecuted SET at offset 3. Public input is zero, memory log-size is 16, the rate exponent is 1, and the execution has one instruction. Keccak's padded 512-row table still exercises the complete two-segment, twelve-layer GKR path.

The unmodified prover and `cpu::verify` accept the pruned proof. The fixture expands its authenticated paths to raw openings, then a std-only wrapper containing unmodified verifier modules accepts that same proof. A temporary copy adds logging only to `Sponge::new`, `Sponge::absorb`, `Sponge::sample`, polynomial reconstruction, and the Merkle/configuration read sites; it runs all verifier checks, including grinding, terminal equations, roots, and stream exhaustion. Its setup and final acceptance summaries must equal the uninstrumented run. The source checkout is never patched.

[TRANSCRIPT.json](TRANSCRIPT.json) contains the complete scalar values and squeeze outputs in execution order, including tags and row identifiers, all 317 reconstructed polynomial vectors as explicitly nonabsorbed records, all sampled query indices, and hashes of the exact input files. Its `rows` array expands the general schedule into 1,069 concrete row occurrences, including the nonabsorbed reconstruction and Merkle records. [transcript-schedule.py](../../tests/rust/transcript-schedule.py) consumes every record once, asserts each operation/count/tag, checks every transmitted coefficient against its reconstructed vector, checks all three opening shapes, and annotates the typed counterpart or mismatch. No suffix is ignored.

An independent replay uses the unmodified prover-side `fiat_shamir::FiatShamirState`, rather than the verifier sponge: all 431 nondiscarded squeeze values agree exactly, all 1,886 absorbed scalars are replayed in order, and all three nonces equal the prover's independently recomputed smallest valid 17-bit nonce. The verifier's three recorded discarded challenges independently satisfy the low-bit check; their exact outputs are logged, while the prover's public grinding API exposes the nonce and resulting state rather than the discarded value. The aligned typed replay includes the eight checked setup scalars and consumes every absorb and squeeze through the final closing challenge. `tests/LeanVmSecurityTests/WhirAlignment.lean` independently checks the canonical program IV and all five first fingerprint outputs in Lean. The harness also checks each production boundary combination coefficientwise with independent prover-side field arithmetic, including reconstruction of its compressed linear coefficient.

The complete proof comparison checks operation order and encoding widths with no mismatching row. `tests/LeanVmSecurityTests/GkrAlignment.lean` replays all 1,886 absorbed scalars and all 434 exact squeeze values, including the three discarded grinding outputs, through the Lean duplex. It round-trips the complete GKR wire through `Compose.decodeTranscript` and checks all 72 cofactor, 132 compressed cubic and 16 compressed quadratic reconstructions against their recorded full polynomials. All five initial fingerprint outputs agree; the first is `[227899457718910270,4154147069909557396,13046701115235394523]`. Every “same” row identifies corresponding operations and encodings throughout the full accepting trace. The replay and boundary-combination checks are numerical regressions.

| Honest proof phase | Absorbed scalars | Squeezes, including discarded | Checked correspondence |
| --- | --- | --- | --- |
| Setup and initial root | 10 | 0 | Eight checked setup values and the root encoding agree. |
| Bus | 365 | 95 | All 64 cofactor tails agree. |
| Table phase | 184 | 10 | Nine matching compressed cubic rounds; all six table-value widths and coordinate orders agree. |
| Public-input boundary | 0 | 1 | Matching draw shape. |
| Keccak | 1,238 | 250 | Twelve layers, 72 pack-cofactor rounds, 132 position rounds, 16 quadratic opening rounds. |
| Ring switch | 0 | 6 | Matching draw shape. |
| Initial stacked batching | 0 | 1 | Matching draw shape. |
| WHIR | 89 | 71 | Compressed pairs, residual lookaheads, five separate intros, three tagged grinding squeezes and all boundary combinations agree. |
| Total after seed | 1,886 | 434 | All production events consumed and independently replayed as described above. |

The proof's setup is `rows = [0,0,1,0,0,0]`, table heights `[0,0,0,0,0,9]`, bus depth 17, stack log-size 19, and `placed = 308293`. WHIR folds are `[6,4,4]`, rate exponents `[1,4,7]`, queries `[223,56,32]`, and query-squeeze counts `[18,4,2]`. The 311 authenticated query paths have initial/later shapes `(height,row_words,leaf_words) = (14,38,64), (13,48,48), (12,48,48)`. The initial leaf's omitted zero prefix is 26 words. The typed physical layout also places 308293 words for this setup, including all fourteen metadata aliases in the packed Keccak region.

| Fixture file | SHA-256 |
| --- | --- |
| `bytecode.bin` | `1a07fff1ea644776045601ccb1d8c5ff52d25385170166e8b8ec6327ec2bf190` |
| `public_input.bin` | `66687aadf862bd776c8fc18b8e9f8e20089714856ee233b3902a591d0d5f2925` |
| `stream.bin` | `9a38621d9f22b017986f0f0011fee3a61151905d1c6fae5e313e7e0b120658ae` |
| `merkle_openings.bin` | `1cbb4bf2b4217280b3d975feb194cc322fa83228af5fd79a0b50e90895ca0014` |

## Model refinements and certificate interfaces

The setup, bus, table carrier, GKR, schedule, WHIR and program-byte rows have named implementations and kernel-checked interface laws. All local error terms and Annex C’s total are unchanged by their transmitted carriers.

| Area | Implementation or required refinement | Proof boundary |
| --- | --- | --- |
| Eight setup scalars | `Presentation.announce`, `setupScalars`, `setupValid` and `accept_setup` absorb and check the indexed announcement before the root. | Projected away with identity backward maps and no added challenge rank. |
| Bus cofactor vectors | `GrandProduct.Message`, `cofactorOps` and the bus certificate use the transmitted positive-degree tail. | Existing weighted local bound retained. |
| Table cubic coefficients | `TableSumcheck.Message`, `messageOps` and `messageModel` use the compressed Boolean cubic. | Three transmitted scalars. |
| Keccak position and opening vectors | `positionPolys` uses `CompressedMessage E 2`; both opening blocks use `CompressedMessage E 1`, with `compressedOps` and `compressedModel`. Prefix encodings and composition decoders retain the transmitted scalars. | Cubic position and quadratic opening losses are unchanged. |
| Keccak pack/segment vectors | `CofactorMessage` transmits two scalars. `cofactorOps` reconstructs the quadratic from `(r,claim)` and `cofactorModel` interprets `(1+r+X)q(X)` at degree three; `packOps` supplies each round’s incoming equality coordinate. | The retained-summand certificate is instantiated per round and keeps the cubic loss. |
| WHIR quadratic messages | `Whir.Quadratic` is `(c0,c2)`, decoded against the running claim throughout the pinned ArkLib certificate. | The six WHIR error terms are unchanged. |
| WHIR lookahead and intros | `Compiled.whirProjection` retains extra prover data and maps the query intro after batching. `whir_projection_acceptance` proves the flattened terminal-weight equation. | Ideal claim lists and challenge counts are preserved; compiled keys observe every actual message. |
| Initial rate and queries | `Instance.parameters` takes checked `1 ≤ rate ≤ 4`; the production query table fixes every level. | The indexed rate and query ladder agree with production. |
| Keccak table and metadata | The 90-coordinate table carrier excludes middle lanes; the packed region supplies all fourteen metadata aliases. | The physical claim pool and stack placement agree. |
| Omitted initial prefix | `Parameters.initialRowWords` computes the live width; `baseLayout_decode_restored` proves full reversed-image decoding. | Initial rows restore the implicit zero prefix before hashing and decoding. |
| Program bytes | `Commit.programBytes`, `decodeProgram_eq_some_iff` and `Compiled.verify_program` bind the canonical sixteen-column table to `Program`. | Canonical length, spare coordinates and instruction flags are checked. |

### Certificates: generic engine versus specialized full-vector code

ArkLib's `Sumcheck.Interaction.Knowledge.protocol`, `roundExtractor`, `certificate`, `polynomialCertificate`, `local_badChallenge_le`, and preservation/boundedness laws are already generic in `M`, `MessageOps F M`, and the matching `MessageModel`. The generic engine supports claim-dependent decoding. Its single `ops` argument is fixed for a block; an equality-cofactor family whose known `r` changes each round must be instantiated per round and assembled, rather than passed as one fixed ordinary `compressedOps` instance. No change to the generic engine's ordinary Boolean compressed sumcheck is required.

`Protocol.TableSumcheck.coreCertificate` uses that engine with `compressedOps 2` and a retained, equality-bound stack witness. Its authored rounds and compiled events have the production three-scalar shape. `Protocol.GrandProduct` uses `cofactorOps`, its matching polynomial model and the retained equality coordinate throughout the certificate.

`Keccak.Gkr.KnowledgeSumcheck.sumcheck_boundWitness_prefix_bound` calls the generic engine with an arbitrary carrier, operations and matching polynomial model. Its concrete residual bounds instantiate `cofactorOps`/`cofactorModel` at each pack round’s equality coordinate and `compressedOps`/`compressedModel` for position and opening rounds. `roundsEnd` and `runningValue` decode against the preceding target; authored prefixes fix the round operations as well as the transmitted message. `LayerTranscript`, `OpeningTranscript`, `SumcheckTrace`, `roundSteps`, `roundMessages`, prefix encodings and `Compose.decodeTranscript` all use transmitted widths.

ArkLib's WHIR certificate uses compressed `(c0,c2)` messages with claim-aware `evalQuadratic` and `quadraticPolynomial`. `scalarRounds`, `readRounds`, fold/closing extractors and local bounds share that carrier. The compiled projection changes presentation moves while retaining that ideal tree and its six error terms.

### Why WHIR intros can be a presentation adapter

Let `R(X)` be the already transmitted residual lookahead at a nonlast boundary, `O(X)` the OOD intro transmitted before grinding, and `J(X)` the query intro transmitted after `lambda`. Production forms `Q(X) = R(X) + lambda * O(X) + lambda² * J(X)`. The query intro has Boolean sum `Σ_i lambda^i * folded_word(query_i)`. Consequently `Q(0)+Q(1)` is exactly the current ideal protocol's batch of residual, OOD, and individual query claims, with powers `1,lambda,lambda²,...`. At the last boundary the identity is `Q(X) = R(X) + lambda * J(X)`, matching residual followed by queries. These identities hold coefficientwise, including on the compressed `(c0,c2)` pair.

The adapter sends the first ideal next-level/closing message by a deterministic map from the query intro and retained pairs, before the corresponding fold challenge. Additional lookahead/OOD messages are prover moves with identity backward maps. No verifier draw is inserted or removed; the post-query `lambda` is the next ideal level's batch draw. `Projection.terminalState_eq`, `extractWitness_eq` and `prover_preserving` transport the certificate. `whir_terminal_weight` proves accumulation of all suffix-local glued weights, and `initial_batch_rotation` accounts for the initial high-lane coordinate order.

`Presentation.refine` separates the richer wire protocol from its prefix-causal ideal projection. The wire public-coin shape remains independent of verifier values, while `Projection.challenge` retains each value for later sender maps. The observer sees the wire messages and never absorbs their derived combination.

### Remaining wire integration

The complete honest replay agrees on every absorb and squeeze, and the GKR wire carriers have their compressed/cofactor certificate models. `Wire.parse_serialize` proves the canonical proof-byte round trip; `Wire.verifyBytes_acceptance` and the compiled and recursive byte-adversary theorems expose the aligned presentation at the production transport boundary. CI/node bounds are evaluated on the aligned presentation and its actual transcript keys.

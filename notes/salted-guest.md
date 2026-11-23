# Writing and proving the salted guest

Research note, 2026-11-21. It plans step 6 of [plan.md](plan.md): the salted guest written in leanVM's code base and proved, so that `SaltedGuest.KnowledgeSound` stops being a hypothesis. It reads this repository at `9c16ce8` and the fork of leanVM at `8d96fc4` (branch `zks/split`, the commit `lakefile.toml` pins), both its Rust crates and its formalization `formal/`. No code was changed and nothing was built or run. Paths in leanVM are relative to the fork's root. The last section says what I read, what I infer and what I did not check.

## Answers in short

1. **Today.** The guest is one zkDSL file, `crates/rec_aggregation/guests/lean_ethereum.py` (4,782 lines), compiled by `crates/lean_compiler` to 374,077 instructions in 2^19 slots. A Rust exporter writes the bytecode and the source's syntax tree as Lean data; a Lean tool expands the syntax tree into a core IR of 1,535 functions; a second Lean tool writes certificates and kernel checks that each compiled function implements its core IR (B2, `Checked.all_ok`, `b2SoundL`). Hand-written proofs state, function by function, what each core IR relation means and prove it (B1, `…_sound_Spec` proved as `…_holds`), a caller's proof consuming its callees' statements. `guest_knowledge` joins the two, a compiled decoder with its size and price bounds gives `GuestKnowledgeSoundness`. The soundness theorem imports 1,550 modules of `lean_vm`, 552 of them B1 files with 109,000 lines; the rest of B1 and the large B2C family are completeness. A measured build table records about 9 CPU hours for that import closure and 22.6 CPU hours for the 2,157 modules it records in all.
2. **The diff.** In the guest: `main` reads the seed from memory words 2 and 3 and computes the keyed prefix state; the claim-list functions start from that state; `verify_sub` seeds each child's transcript with six cells and adds the three second-digest claims; the opening's leaf and node hashes and the cap check are keyed; the DA cell and node hashes are keyed and the padding root is computed; `aggregate_claims` seeds its transcript from the seed; `check_opening_terminal` evaluates the claims' new point. `statement_digest`, the signature checks and every transcript step after a seed call are unchanged. Most changes are bodies; the key reaching the Merkle and DA code is an interface change unless it rides a buffer those functions already receive. Outside the guest: main's frame must leave words 2 and 3 to the public input (a compiler change), the executor and prover take four public words, and the Rust verifier, prover, leanDA and the aggregation crate change the same hashes and seeds.
3. **What survives.** All generated data and all kernel checks are regenerated and rebuilt, by tools that exist. Of the 340 named compiled functions that change (with their loops), B1 is rewritten in Main, VerifySub, Opening, Merkle, Digest (claim lists), Da, Whir (where it opens and dispatches) and Terminal, about 47,000 lines in the soundness closure; Tables (16,300) is touched only if `verify_tables` changes. Unchanged functions (Sig, KeccakGkr, Gkr, Bits, Eq, Selectors, Sumcheck, Placement, Ring, Common, Fs, about 45,600 lines) either get the mechanical renumbering upstream applies after a guest change, or are moved over by one transfer lemma on `Program.Rel`. The last upstream guest change, 266 source lines, cost +24,900 and −16,900 lines of B1. The tree can be kept building at every stage if the salted guest is a second proof tree beside the deployed one and its families are proved callee first.
4. **The statement.** `SaltedGuest.KnowledgeSound G` for `G` the compiled salted guest, its decoder, size bound and budget: on every `ValidExecution₂` for two digests, the decoder's output within its budget encodes a decoding whose seed is the second digest, whose statement's salted digest is the first, whose witness satisfies `SaltedNodeRelation` under that seed, with at most 16 children. Against leanVM's `GuestKnowledgeSoundness` it pins the seed to the public input, keys the claim lists and the DA claim, verifies children with the second-digest verifier under the keyed hash, and seeds the batching from the seed. In this repository a compiled instance and its theorem from the fork replace the hypothesis, and the three salted end statements are restated at that instance with the hypothesis removed.
5. **Logistics.** The work is a new branch of the fork from `zks/split`; this repository pins it by commit in `lakefile.toml`. A re-pin to a commit that only adds modules rebuilds the new modules and what imports them; a commit that edits `Statement/LeanIsa.lean` or `Statement/Field.lean` rebuilds almost everything. Heavy builds run on a cloud VM with the 12 GB cap kept per build, so that what passes there passes on the host; the soundness closure peaks at 11.5 GB in one decoder module. The source is fixed before any proof, since every regeneration rebuilds every kernel check (about 3.5 CPU hours) and every B1 module importing changed data. The Rust side has 34 aggregation tests, the verifier's and the prover's tests, and the formalization's differential tests; a salted prover must pass them, adapted.
6. **The plan.** Rust first (guest, compiler, verifier, prover, tests), which finds the compiler's reservation of words 2 and 3, the code size and completeness in practice before any Lean. Then the definitions moved into the fork, the generated data with the B2 assembly, the unchanged families, the changed families leaves first, the decoder and the end theorem, and this repository's instance. My estimate is 15,000 to 30,000 changed or new lines of Lean and 1,000 to 1,500 lines of Rust, with about 8 CPU hours per full build of the salted soundness closure; section 6 has the steps.

## 1. How leanVM's guest is made and proved today

### 1.1 The source and its compilation

**The language.** The guest is written in zkDSL, a Python-shaped language that compiles to leanISA, six instructions over GF(2^192) (`XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`) with write-once memory and indices carried as powers of a generator (`crates/lean_compiler/zkDSL.md`). The guest is one file, `crates/rec_aggregation/guests/lean_ethereum.py`, with 128 top-level functions. Its constants are `*_PLACEHOLDER` names that the host fills at compile time (`rec_aggregation::aggregation::placeholder_map`, `crates/rec_aggregation/src/aggregation/placeholders.rs`): the shapes, the batching's seed capacity `AGG_SEED_*` (`FiatShamirState::from_label(RECURSION_AGG_LABEL)`), the DA padding root `DA_PAD_BLOB_*` (`lean_da::padding_root`), the claim tables of the terminal check.

**The hash in the language.** `keccak(a, b, out)` is one `KECCAK` of 64 bytes from the zero state; `keccak_cells(cells, out, state=, final=)` hashes any compile-time length, and with `state=` continues from a 13-cell state whose message so far is a whole number of block pairs of 272 bytes (`zkDSL.md`, section KECCAK). A later block costs one `XOR` per nonzero message cell. The claim lists already use `state=` (`claim_list_digest`, `claim_list_last`).

**The compiled program.** 374,077 instructions in 2^19 slots (`Statement/Data/Bytecode.lean`: `codeLen`, `logSize`; `formal/lean_vm/LeanVM/Guest/Bytecode.lean`: `codeLen_lt`). 78,844 of them are `KECCAK`: 52,754 in one loop helper (`__loop2`, by its count of the signature chain walk), 17,664 in `walk_path`, 6,062 in `sp_wots`, 501 in `verify_merkle_cap` (my count over the instruction lists in `Statement/Data/Bytecode*.lean`, attributed by their headers).

**The frame layout.** A frame's cells 0 and 1 are the return pc and frame pointer, then the arguments and returns, then the locals (`Abi` in `crates/lean_compiler/src/lower.rs`). `main` runs at `fp = g^0`, so its cells 0 and 1 are memory words 0 and 1, the public input, and its first locals are words 2 and 3 (`Abi::end`, `FnLower` construction in `lower.rs`). The executor seeds words 0 and 1 (`execute_with`, `crates/leanvm_core/src/cpu/execute.rs`).

### 1.2 From bytecode to Lean data

**The exporter.** `formal/lean_vm/scripts/guest-export` is a Rust crate that compiles `rec_aggregation`'s sources as an overlay (its `Cargo.toml` comment) and writes the bytecode (`Statement/Data/Bytecode*.lean`, 11.7 MB, headers naming `formal/leanvm-rev`), the source's syntax tree after placeholder substitution (`formal/lean_vm/LeanVM/Guest/Data/Source.lean`, typed by `Guest/Source.lean`, which says the tree is generated data and not trusted), the node vectors and test programs. `--check` fails when a file is stale.

**The core IR.** `lake exe guest-core` (`formal/lean_vm/cli/GuestCore.lean`) writes `Guest/Data/Core00.lean` to `Core25.lean`, `Expand.expandProgram Data.guest`: one core function per compiled function (an original, a `Const` specialization such as `level_queries__L225_L1_L64_L32_L24_L6`, or a loop helper `__loopN`), 1,535 in all (`coreProgram_length`, `Guest/CoreData.lean`). Its values are renumbered from the function's own text, parameters first (`Fn.renumber`, `Guest/Renumber.lean`). The 26 data modules import each other in a chain (`Core17` imports `Core16`, and so on).

**The certificates and checks.** `lake exe guest-cert` writes the certificates (`Guest/Data/Cert*.lean`, `Pows.lean`) and the kernel checks (`Guest/Checked/`, 352 files; `Guest/B2C/Shared` and `Cplw`), and the decoder's tables are written by `scripts/decoder-tables` and `decoder-table-chunks` (`formal/AGENTS.md`). A certificate module imports only the code, its compiled form and the functions the checks evaluate; `Guest/B2C/CertFirewall.lean` fails the build otherwise.

### 1.3 What the kernel checks establish (B2)

**The checker.** `chkL` (`Guest/Check.lean`) walks a core function's statements against the compiled code, with a book of the atoms passed so far by frame cell: each core atom must be implied by instructions passed (a `SET`, an `XOR` in any order, a `MUL`, a `DEREF`, the instructions of a range check, a `KECCAK` with its thirteen read and written cells), branches must rejoin, a `match` must leave by a bounded table jump, calls must store their arguments into the callee frame. It is structural recursion evaluated by the kernel. `Guest/CheckSound.lean` proves that a passing check makes the core atoms hold under the valuation that reads each value from its certificate cell.

**The checks.** `Checked.all_ok` (`Guest/Checked.lean`) is the conjunction of per-function kernel checks in six ranges up to `nFns`; `Guest/SoundFacts.lean` holds the facts read off the certificates, split into twelve kernel checks so that the build fits 12 GB (the fork's first change).

**The assembly.** `b2_step` and `b2_main` (`Guest/Sound.lean`) give each function's contract for runs of bounded length from the checked windows. Where a function's later window needs a fact its earlier statements establish, B2 takes it as a B1 obligation: `VsKnown` and `VsDimsKnown` (about `verify_sub`, function 19, its first 1,593 and 552 statements, value 139), `ExpTablesSound` (`exponent_tables`), and `WalkKnown` (the windowed Merkle walks and the GKR layer loop, proved in `Guest/Walk*.lean`, 4,576 lines). `b2SoundL` (`Guest/EndSound.lean`) is B2 with those discharged.

**What B2 gives.** That the bytecode implements the core IR, function by function. It says nothing about what a function computes.

### 1.4 What the per-function proofs establish (B1)

**The pattern.** For each function a meaning `Meaning…` on its argument and return words, and two statements on its core relation `coreProgram.Rel rd "name"`: `…_sound_Spec` (the relation gives the meaning) and `…_complete_Spec` (the meaning gives the relation), each proved as a theorem `…_holds` (`Guest/B1/Digest/Interface.lean` states the pattern). `Program.Rel` is the union over depths of `Program.relN`, a function's relation given the relation of its callees at one depth less (`Guest/Core.lean`).

**The style.** A proof matches the function's core IR against a template whose values are numbered cells, by kernel evaluation (`sdCell`, `sdIn`, `sdOut` and `core20_body` in `Guest/B1/Digest/Statement.lean`), and names functions by index (`coreProgram.getD 388 default`, `Data.core262`). Parts of Tables, Whir and Place are generated by scripts with literal cell numbers (`scripts/b1c-vt/`, for instance `GZN, CPROD, PEQ, CLAIM = 2516, 2608, 2629, 2626` in `genair.py`). By text search, B1 has about 48,000 numeric literals of the forms `.n N`, `coreOf N`, `Data.coreN`, 24,000 of them in Tables.

**How callers depend on callees.** Through the callee's `…_sound_Spec` only: `main`'s proof uses `statement_digest_sound` (`Guest/B1/Main/Sound.lean`, `Main/Kids.lean`), `main_sound_V_of_sub` takes `verify_sub`'s statement `SubSoundW` as a hypothesis (`Guest/B1/Main/SoundVX.lean`), and `verify_sub_sound_w` is proved from `verify_tables_holds` (`Guest/B1/VerifySub/Sound.lean`). So a changed callee whose meaning keeps its shape leaves its callers' proofs to be adjusted where they use that meaning.

**The families.** Files and lines in all of B1, and in the import closure of the soundness theorem (section 1.5):

| Family | Files | Lines | In the soundness closure: files | lines |
|---|---|---|---|---|
| Tables | 143 | 38,040 | 69 | 16,342 |
| Whir | 144 | 28,491 | 92 | 16,817 |
| Sig | 146 | 27,989 | 106 | 18,853 |
| KeccakGkr | 117 | 22,163 | 46 | 9,526 |
| Main | 90 | 18,310 | 23 | 5,529 |
| VerifySub | 84 | 13,735 | 29 | 4,468 |
| Opening | 64 | 13,291 | 39 | 8,178 |
| Digest | 67 | 11,093 | 30 | 5,155 |
| Place | 67 | 10,314 | 0 | 0 |
| Da | 76 | 9,734 | 36 | 4,053 |
| Gkr | 36 | 9,390 | 15 | 3,091 |
| Terminal | 29 | 6,957 | 13 | 2,237 |
| Selectors | 22 | 5,791 | 10 | 2,980 |
| Bits | 20 | 4,780 | 13 | 2,811 |
| Eq | 9 | 3,255 | 8 | 2,936 |
| Placement | 7 | 2,599 | 4 | 1,223 |
| Ring | 7 | 2,276 | 3 | 685 |
| Sumcheck | 5 | 2,171 | 5 | 2,171 |
| Fwd | 6 | 1,732 | 0 | 0 |
| Common | 6 | 1,113 | 6 | 1,113 |
| Merkle | 4 | 783 | 4 | 783 |
| Fs | 1 | 245 | 1 | 245 |
| All | 1,150 | 234,252 | 552 | 109,196 |

### 1.5 How they combine

**The chain.** `guest_knowledge : MemoryGuestKnowledge guestProgram decode` (`Guest/EndFinal.lean`) applies `B1.Main.main_sound_V_of_sub` with `subSoundW` to the located relation that `b2SoundL` gives on a valid execution. `decode` reads the seed and statement off `main`'s frame and the witness off the replayed frame map. `guestKnowledge_of_decode` (`Guest/DecoderProgram.lean`) turns a decoder program's specification into `GuestKnowledgeSoundness`; the specification is `decoderProgram_spec` (`Cost/DecoderSpec.lean`) under `decoderPriceWithinBudget` (`Cost/Bounds/Guest/Budget.lean`). This repository's `compiledGuestKnowledgeSoundness` (`Recursion/Tree.lean`) is these three composed.

**Soundness against completeness.** I computed the import closure of `Guest/EndFinal.lean`, `Guest/DecoderProgram.lean`, `Cost/DecoderSpec.lean` and `Cost/Bounds/Guest/Budget.lean` from their import lines: 1,550 modules of `lean_vm`, among them 353 `Checked` modules, 15 of the 805 `B2C` modules, 10 of the 443 `Memory` modules and 552 of the 1,150 B1 files. `B2C/Shared` and `Cplw` are B2's completeness (`B2C/B2Final.lean`), and the Place family is not in the closure. A salted guest proved for soundness alone needs only the counterpart of this closure.

### 1.6 What the build costs

Two tables, both per module: the committed `formal/lean_vm/lake-build.tsv` (167 heavy modules, 13,450 CPU seconds), and the table `lake-build.py` writes into this repository's `.lake/lake-build.tsv` on every build, here from a build of 2026-11-13, which records 2,157 modules (not all of them; its fastest entries take 1.8 s, so I take shorter modules to be missing). CPU seconds by family from the second table:

| Family | Modules recorded | CPU hours | Peak RSS (GB) | In the soundness closure (CPU hours) |
|---|---|---|---|---|
| `Guest/B2C` (completeness) | 461 | 9.3 | 11.5 | 0.04 |
| `Guest/B1` | 426 | 4.2 | 7.7 | 4.0 |
| `Guest/Checked` | 346 | 3.0 | 9.0 | 3.0 |
| `Guest/Memory` (completeness) | 317 | 2.8 | 11.6 | 0 |
| `Cost` | 134 | 0.9 | 5.8 | 0.9 |
| `Guest/JumpTable` | 10 | 0.36 | 2.5 | 0.36 |
| `Guest/Fast` | 19 | 0.18 | 11.5 | 0.18 |
| `Guest/Data` | 2 | 0.12 | 2.2 | 0.12 |
| All recorded | 2,157 | 22.6 | 11.6 | 9.0 |

Within B1 in the closure, Whir takes 2.1 CPU hours, Sig 0.56, Digest 0.36, Opening 0.30, Tables 0.20. The largest module on the soundness path by memory is `Guest/Fast/PreTable` (11.5 GB, 317 s), the decoder's precondition table, then the `Checked/F37_*` checks at 9.0 GB. The README of this repository puts a first build at several hours under the 12 GB cap. `formal/lake-build.py` admits modules by their recorded memory, and `--dev` skips the kernel for about a tenth of the time, never for a gate.

## 2. The salted guest as a diff

The design is that of [seed-channel.md](seed-channel.md), section 4 (channel A′), and [salted-spec.md](salted-spec.md), sections 1.2 to 1.6, as this repository states it: `keyedHash`, `transcriptSeed`, `batchingSeed`, `membershipChallenge`, `saltedStatementDigest`, `saltedDaClaimDigest` and `OpensUnder` (`RecursionStatement/Salted/Hash.lean`); `publicInputPhase₂`, `seedInput₂`, `verifyDeferredWithHash₂` (`RecursionStatement/SecondDigest/Verifier.lean`); `SaltedNodeRelation` (`RecursionStatement/Salted/Node.lean`).

### 2.1 The guest, function by function

"Body" means the function's text changes and its arguments do not; "interface" means its arguments change, which reaches its callers; "constant" means a placeholder or literal changes. `P_s` is the state after the 272-byte prefix of the keyed hash, 13 cells.

| Function (compiled instances) | Change | Kind |
|---|---|---|
| `main` (1) | the seed read from memory words 2 and 3 in place of the hint `fs_seed`; `P_s` computed, `keccak_cells` of the seed's two cells and fifteen zero cells with `final=0` (two `KECCAK`); the own DA digest `keccak([root], [z])` keyed; the key passed to the claim lists, DA and batching | body; its calls change with the callees' interfaces |
| `claim_list_digest` (1), `claim_list_last` (17) | the chain starts at `P_s` in place of `zero_state`; the empty list hashed from `P_s` | body; interface if `P_s` is an argument |
| `child_claim_list_digest`, `_any`, `_mono` (1 each), `child_claim_list_mono_last`, `child_claim_list_last` (17 each) | the same | as above |
| `statement_digest` (1) | none: its first two cells are the seed already; the claim-list digests it receives are keyed | unchanged |
| `verify_sub` (1) | the seed call `keccak_cells([s0, s1, pi0, pi1, s0, s1], sp, final=0)`; the three second-digest claims at `(rm, 1, 0, …)` added to the pool after `verify_tables` returns `rm`; the pool's batching over three more claims; the key passed to the opening | body; constants `N_CLAIMS` and the claim tables |
| `verify_tables` (1) | none, if the second claims are written by `verify_sub`; otherwise it takes the seed's cells and writes them | unchanged, or interface |
| `check_opening_terminal` (1) | a new point kind for `(rm, 1, 0, …)`: the chain `pi_chain` with `point[1]` in place of `point1[1]` at its second factor | body; constants `CLAIM_POINT_BUF` and its companions |
| `open_stacked` (11) | the key handed to `level_queries` and `verify_merkle_cap` | body or interface |
| `level_queries` (189), `opening_queries` (42) | the key handed on; `opening_query`, inline in `opening_queries`, hashes the leaf with `state=P_s` | interface, or body |
| `walk_path` (18) | `walk_window`, inline, hashes each node as `keccak_cells([n0, n1, m0, m1], nxt, state=P_s)`, `m` the sibling | interface, or body |
| `verify_merkle_cap` (7) | each cap node keyed | interface, or body |
| `da_verify` (1), `da_verify_column` (1), `da_verify_cell` (1), `da_levels` (11) | cell and node hashes keyed; the padding blob's root computed under the key (16 `KECCAK` for the cell, one per level for seven levels) in place of `DA_PAD_BLOB_*` | interface or body; constants removed |
| `aggregate_claims` (1) | `seed = [AGG_SEED_*]` replaced by the capacity of `keccak_cells([s0, s1, λ0, λ1], st, final=0)`, `λ` the digest of the batching label, a constant | interface (the seed's cells) or body; constants |
| signature checks, sumcheck, GKR, the Keccak reduction, the WHIR folds, positions and residuals, `exponent_tables`, `list_split` | none | unchanged |

By name, 340 of the 1,535 compiled functions change, with an unknown number of the 551 loop helpers, since helpers are not named after their parent (my count over `name := "…"` in `Guest/Data/Core*.lean`).

### 2.2 How the key reaches the hash sites

**Three ways, which the proof cost separates.** (a) A new argument, a pointer to `P_s`, on every function between `main` and a hash site: an interface change of about 300 compiled instances, and every value number in each of them shifts, since parameters are numbered first (`Fn.renumber`). (b) The seed read where it is needed from memory words 2 and 3 at constant addresses (`pub = GEN ** 0; pub[GEN ** 2]`), with `P_s` recomputed there: no argument, two permutations per computation; affordable once per call of `claim_list_digest`, `da_verify`, `aggregate_claims` and `open_stacked`, too many once per query. (c) `P_s` stored by `open_stacked` beside a buffer that `walk_path` and `verify_merkle_cap` already receive (the cap), read at constant offsets: a body change only. I have not checked that the compiler accepts (c) as written. I would take (b) for the per-node sites and (c) or (a) for the per-query walk, and decide (c) against (a) by compiling both, since (c) keeps the 189 instances of `level_queries` and the 42 of `opening_queries` at their present interfaces.

**The seed as a memory fact.** With (b) and (c) the seed enters each function's meaning as a precondition on the reader ("words 2 and 3 hold `s`"), which `ValidExecution₂` (`RecursionStatement/SecondDigest/Verifier.lean`) gives at the end, in place of an argument.

### 2.3 The compiler and the runtime

**Words 2 and 3 belong to main's frame today.** They are main's first two locals (section 1.1), and memory is write-once, so a seed written there by the executor conflicts with main's first stores. The salted guest needs the compiler to start main's locals at cell 4, or main's first stack buffer to land at cells 2 and 3 and stay unwritten, which the compiler does not promise. The first is a few lines in `lower.rs` with a test in `crates/lean_compiler/tests`, and the formalization's expansion and certificates must agree with it (`Guest/Expand.lean`, `guest-cert`); I did not find where the formalization models main's frame start.

**The runtime.** `execute` and `execute_with` take two public words and `prove` checks two (`crates/leanvm_core/src/cpu/execute.rs`, `cpu/mod.rs`: `prove`, `verify`, `public_input_bytes`, `fs_seed`); they take four, and `fs_seed` and the hint `fs_seed` go (`crates/rec_aggregation/src/aggregation/node.rs`). The prover's transcript is seeded by `ProverState::new(iv, public_input)` (`fiat_shamir::FiatShamirState::new`, `crates/fiat_shamir/src/lib.rs`), which takes a third digest, and its layout and public-input claims take the second digest (`program.layout` takes the public input in `prove`).

### 2.4 The Rust verifier

`crates/verifier` is the transcription the Lean verifier is compared with (`formal/AGENTS.md`). Changes: `Transcript::new` and `Sponge::new` (`transcript.rs`) seed with three digests; `walk` (`lib.rs`) step 5 pushes three more claims at `(r, 1, 0, …)` and requires four memory words; `hash_pair` and `hash_leaf` (`merkle.rs`) and their use in `MerklePath::root`, `Transcript::merkle` and `whir.rs` take the key; `membership_challenge` and `digest` (`da.rs`) use the membership seed call and the keyed DA-claim digest; `verify_execution` takes a public input of two digests and the seed. `verify_keccak_batch` is not on the guest's path and can stay.

### 2.5 The Rust prover and the aggregation crate

- **Merkle trees of the proofs.** `LeafHasher` (`crates/pcs/src/merkle.rs`) already hashes from a prefix state (`zero_prefix_state`, `hash_many_from_state` in `crates/primitives/src/hash.rs`); the keyed leaf starts from `P_s` followed by the zero blocks. `hash_pair` and `hash_leaf` (`crates/fiat_shamir/src/merkle.rs`) and the level hashing of `MerkleBuilder` take the key; the permutation count does not change.
- **leanDA.** `commit`, `blob_trees`, `fill_levels`, `padding_tree`, `padding_root` (`crates/lean_da/src/commit.rs`) keyed; the membership challenge with the seed.
- **The aggregation.** `claim_list_digest` and the DA digest (`statement.rs`) keyed; the child's opening hints rebuilt with keyed hashes (`gen_verify` in `child.rs`); the batching transcript seeded from the seed (`deferred.rs`, `FiatShamirState::from_label`); `AGG_SEED_*` and `DA_PAD_BLOB_*` removed and `N_CLAIMS`, `CLAIM_POINT_BUF` and the claim tables extended (`placeholders.rs`); the outer verifier `verify` (`proof.rs`) derives the seed from the salt and the bytecode's IV input and verifies with it.
- **Sizes.** I estimate 1,000 to 1,500 lines of Rust with tests, from the sizes of the functions above; the guest's own diff 150 to 300 lines, against the 266-line upstream change of section 3.3.

### 2.6 The code size

A keyed 64-byte node costs one `KECCAK` and four `XOR` (the message cells into `P_s`), with the padding cells shared within a function. Over the 17,664 `KECCAK` of `walk_path` and the 501 of `verify_merkle_cap` that is about 73,000 more instructions, so about 447,000 of 524,287 slots. If the padding costs one `XOR` per hash instead, about 110,000 more, 484,000. Past 2^19 the bytecode's size changes `logSize`, `BYTECODE_VARS` and every constant derived from them. This is an estimate from the cost table of `zkDSL.md`; compiling the salted guest settles it.

## 3. What of the guest's proof survives

### 3.1 Generated data and kernel checks

All of it is regenerated: the bytecode changes, code addresses after the first changed function move, and every check imports the bytecode. The tools exist (`guest-export`, `guest-core`, `guest-cert`, `decoder-tables`). In the soundness closure the rebuild is `Checked` (3.0 CPU hours), `JumpTable` (0.36), `Data` (0.12), the decoder's tables and the bytecode's modules, about 3.5 CPU hours, plus the B2 modules that are hand-written for the deployed instance and name its indices (`Sound.lean`, `SoundFacts.lean`, `EndSound.lean`, `CoreData.lean`, `Walk*.lean`), whose obligations name statement counts and cells of `verify_sub` (`VsKnown`: 1,593 statements, value 139).

### 3.2 By family

| Family | Lines in the closure | Changed functions in it | What is redone |
|---|---|---|---|
| Merkle | 783 | `verify_merkle_cap` | the meaning `HashesPair` keyed; the proof |
| Opening | 8,178 | `opening_queries`, `walk_path`, the leaf hash | the walk and leaf proofs; templates |
| Whir | 16,817 | `open_stacked`, `level_queries` | the dispatch and the queries; generated files (42 in all of Whir) regenerated; folds, OOD, positions and residuals as unchanged functions |
| Digest | 5,155 | the claim-list functions | the chains' start; `statement_digest` and `list_split` unchanged |
| Da | 4,053 | the four DA functions | the cell and level proofs, the padding root |
| Terminal | 2,237 | `check_opening_terminal` | the new point kind |
| VerifySub | 4,468 | `verify_sub` | the seed call, the second claims, `verifyDeferredWithHash₂` in place of `verifyDeferred` |
| Main | 5,529 | `main`, `aggregate_claims` | the seed from words 2 and 3, the keyed DA digest, the batching seed, the decoding |
| Tables | 16,342 | `verify_tables` only under option "interface" of 2.1 | nothing, or the end of `verify_tables` and every literal cell after its new parameters |
| Sig, KeccakGkr, Gkr, Bits, Eq, Selectors, Sumcheck, Placement, Ring, Common, Fs | 45,634 | none | renumbering, or a transfer (3.4) |
| B2 top modules (`Guest/*.lean` in the closure) | 17,605 | all, through indices | the obligations and facts for the new indices |
| Decoder and its bounds (`Cost/Decoder`, `DecoderSize`, `Bounds/Guest`, hand-written) | 8,700 | `main`'s decoding | the decoder, its size bound, its price constants |

The changed families' closure lines add up to about 47,000 without Tables. Not all of each family changes; the estimate of section 6 assumes a third to two thirds of them.

### 3.3 Evidence from the last upstream guest change

Commit `524a27ce1` of leanVM changed the guest by +137 and −129 lines, mostly in `open_stacked`, `main` and `verify_sub`, together with a protocol change of WHIR. Its diff of B1 touched 526 files with +24,933 and −16,889 lines: Whir +12,154 −6,998, Place +8,484 −5,129 (completeness), Main +1,213 −1,192, Opening +1,131 −1,669, VerifySub +832 −707, and small symmetric diffs elsewhere (Da +88 −88, KeccakGkr +73 −73, Digest +257 −242), which I read in Da and KeccakGkr to be function indices shifted (`coreProgram.getD 388` to `375`, `Data.core262` to `core264`). So in that change the proofs of untouched functions survived with index edits, and those of touched functions were largely rewritten. In the soundness families, a 266-line source change cost about 15,000 added and 10,500 removed lines.

### 3.4 Unchanged functions: renumber or transfer

**Renumber.** As upstream does: regenerate, then shift the indices in the unchanged families' proofs (a mechanical edit of the literals `coreProgram.getD N`, `Data.coreN`, `coreOf N`, `__loopN`). It is a copy of the family if the deployed guest's proof is kept beside the salted one.

**Transfer.** One lemma: for a set of function names closed under calls, two programs whose `find?` agree on the set (up to a renaming of loop helpers) have the same `Program.Rel` on it, by induction on `Program.relN` (`Guest/Core.lean`). With it each unchanged `…_sound_Spec` moves from `coreProgram` to the salted core program without copying its proof, and the agreement is one kernel check per function on the generated data, as `stmtsEqb_sound (by decide +kernel)` already does for loop bodies. I estimate the lemma at a few hundred lines, from the size of `Renumber.lean` (renaming values preserves the relation, `Program.rel_map_renumber`); I did not try it. It needs the salted functions to keep the deployed functions' names and specializations, which holds when their constants are unchanged.

### 3.5 What cannot be known without trying

- How much of `main`'s and `verify_sub`'s proofs survives a callee whose meaning changes from `keccak256` to `keyedHash s`: the meanings keep their shape, the templates do not if cell numbers move.
- Whether option (c) of section 2.2 compiles, and whether it keeps the 231 instances of `level_queries` and `opening_queries` unchanged in their core IR.
- Whether main's frame can be made to start at cell 4 without changing the core IR of every function (it should not, since only main's frame changes).
- The code size of section 2.6, the decoder's precondition table under 12 GB for a larger guest, and the kernel checks' memory for a larger `main`.
- Whether the transfer lemma's agreement check holds for the unchanged families as generated, or the expansion changes their text through shared constants.

### 3.6 Staging with a building tree

**Not by hash site.** Staging the guest (claim lists first, then DA, then Merkle) regenerates all data and rebuilds every check at each stage, and needs an intermediate node relation per stage that is thrown away.

**By family, beside the deployed proof.** Fix the salted source once, generate its data into new modules (a second guest tree in the fork, beside `LeanVM.Guest`, the deployed one untouched), and prove its families callee first. Each family's theorems are standalone statements about the salted core relation, and B2's assembly takes B1's obligations as hypotheses (`b2SoundL_of`), so every stage builds: data and B2 first, then the unchanged families, then Merkle, Opening, Whir, Terminal, Digest, Da, VerifySub, Main, then the end theorem and the decoder. The deployed guest's theorem keeps building throughout, and so does everything in this repository that uses it. If a proof shows the source wrong, the fix regenerates the data and rebuilds the stages after B2.

## 4. The statement to prove

**What leanVM gives today.** `GuestKnowledgeSoundness D` (`Statement/LeanVmGuest.lean`): for every public input of one digest and every `ValidExecution Guest.guestProgram input execution`, the decoder `D` within `guestWitnessDecoderSizeBound` (463,560) and `guestWitnessDecoderBudget execution` outputs the encoding of a decoding with `ExplainsPublicInput`: `statementDigest seed statement = publicInputDigest input` for the decoded seed, whatever it is, `NodeRelation (bytecodeWords guest) seed statement witness`, at most 16 children. `NodeRelation` hashes the claim lists and the DA claim with `keccak256`, verifies children with `verifyDeferred bytecode seed (statementDigest seed child.statement)`, and batches with `runBatching keccakF1600` from the constant label seed.

**What the salted guest's proof ends in.** For `G : SaltedGuest` with `G.program` the compiled salted guest, `G.decoder` its compiled decoder, `G.decoderSizeBound` and `G.decoderBudget` its bounds (`RecursionStatement/Salted/Node.lean`), the theorem `G.KnowledgeSound`:

```lean
∀ (input : SecondDigest.PublicInput₂) (execution : Execution G.program),
  SecondDigest.ValidExecution₂ G.program input execution →
  ∃ decoding : SeedStatementAndWitness,
    Cost.outputWithin G.decoder G.decoderSizeBound (G.decoderBudget execution)
        (Cost.encodeGuestWitnessDecoderInput G.program execution) = some (Cost.encodeValue decoding) ∧
      decoding.seed = publicInputDigest input.second ∧
      saltedStatementDigest decoding.seed decoding.statement = publicInputDigest input.first ∧
      SaltedNodeRelation G.bytecode decoding.seed decoding.statement decoding.witness ∧
      decoding.witness.children.length ≤ 16
```

**The salted node relation.** `SaltedNodeRelation bytecode seed` is `SignatureClaimsHeld` (unsalted), `SaltedDaDigestHeld` (the keyed DA-claim digest and `OpensUnder seed`, or zero, or a child's), `SaltedChildrenProven` (each child of the bytecode's shape and accepted by `verifyDeferredWithHash₂ keccakF1600 (keyedHash seed) bytecode seed (saltedStatementDigest seed child.statement) seed`), and `SaltedDeferredClaimBatched` (`runProof keccakF1600` of leanVM's batching program from `batchingSeed seed`).

**The differences from leanVM's statement.** The public input is two digests and the execution holds the second in words 2 and 3; the decoded seed is pinned to the second digest; the claim lists and the DA claim are keyed inside the digest; children are verified by the second-digest verifier under the keyed hash; the batching starts at the seed. The size bound and the budget are fields of `SaltedGuest`, so the salted decoder states its own, of the same form as leanVM's.

**What replaces the hypothesis here.** The fork provides `compiledSaltedGuest : SaltedGuest` and `compiledSaltedGuest_knowledgeSound : compiledSaltedGuest.KnowledgeSound`, the counterpart of `compiledGuestKnowledgeSoundness` (`Recursion/Tree.lean`): `guestKnowledge_of_decode`, the decoder's specification and its price bound for the salted guest. For that the definitions it names move from this repository into the fork as new modules: `RecursionStatement/SecondDigest/Verifier.lean`, the hash and digest definitions of `RecursionStatement/Salted/Hash.lean` and `Salted/Node.lean`, about 500 lines, which this repository then imports from the fork; the certificate `LeanVmSecondDigest/` can stay here. The three statements `SaltedTreeRecordsWin`, `SaltedReduction` and `SaltedAggregationSoundness` (`RecursionStatement/Salted/Statement.lean`) quantify over `G` with `G.KnowledgeSound →`; their versions at `compiledSaltedGuest` without that premise follow by applying the proved theorems, and are pinned in `Recursion/Theorems.lean` with their axioms. The premise `T.Extracts G` stays until the tree extractor of plan step 3 exists.

## 5. Logistics

**Where.** A new branch of the fork `mitschabaude-bot/leanVM`, from `zks/split`. The guest source, the compiler change, the Rust verifier and prover and their tests are in `crates/`; the salted data and proofs in `formal/lean_vm` as new modules beside `LeanVM.Guest`; `Statement/` unedited, since an edit of `Statement/LeanIsa.lean` or `Statement/Field.lean` rebuilds 3,717 or 3,749 of the 3,915 modules ([seed-channel.md](seed-channel.md), section 3.2). The salted bytecode is data in `lean_vm`, not a statement file, because this repository's statement takes the guest as a parameter.

**How this repository pins it.** `lakefile.toml` requires `lean-vm` at a commit of the fork with `subDir = "formal/lean_vm"`, and the manifest records it; the path requirements (`Statement`, `common`, the scheme projects) come from the same checkout. I infer from Lake's traces that a re-pin to a commit that only adds modules rebuilds those modules and this repository's modules that import them, and nothing else; I did not check it against a re-pin.

**Heavy builds.** On a cloud VM of 16 cores and 32 GB, through `formal/lake-build.py` with a cap of 12 GB per build, as this repository's README runs it, so that a build that passes there passes on the host. Guest data generation (`guest-export` is a release Rust build), `guest-cert`, the `Checked` family and every full build go there; the host builds this repository's own modules. Development of B1 proofs uses `lake-build.py --dev` (kernel skipped) on the VM and is never a gate.

**How long.** The deployed guest's soundness closure is about 9 CPU hours in the measured table; the salted one should be of the same order, about 8 CPU hours of new modules (it shares `Protocol`, `Cost` and the infrastructure). With the memory admission on 16 cores I estimate one to two hours of wall time per full build; this is an estimate from CPU totals and not measured. To avoid repeating it: fix the guest source by the Rust tests before generating data; generate once; keep the VM's build directories between runs; build only the targets needed (`LeanVM.SaltedGuest` and its end file, not the completeness families); keep certificate modules importing only their bases, as `CertFirewall.lean` enforces.

**Tests the salted Rust side must pass.** In `crates/rec_aggregation/src/aggregation/tests.rs`, 34 tests, among them `aggregate_one_signer`, `aggregate_two_to_one`, `aggregate_mixed_two_to_one`, `aggregate_with_a_da_payload`, `a_node_passes_on_one_childs_da_root`, the forged-hint rejections (`forged_lean_xmss_hints_are_rejected`, `forged_lean_sphincs_hints_are_rejected`, `forged_da_hints_are_rejected`), `guest_compiles_reproducibly`, `guest_addresses_are_the_native_ones`, `the_wire_layout_is_pinned`, `leaf_claim_matches_the_general_path`, `scalar_deferred_claim_matches_the_prover`. New ones: a proof under one seed rejected under another, a child proved under another seed rejected by its parent, a node whose words 2 and 3 differ from its seed rejected. The crates' unit tests (`fiat_shamir` `fs_binds_*`, `pcs` Merkle and WHIR, `primitives::hash`, the compiler suite in `crates/lean_compiler/tests`). On the formalization's side the differential tests against the Rust (`formal/AGENTS.md`, Commands): `fuzz-verifier.py` and `wire-diff.py` on the verifier fixtures, `prover-diff.py`, `lake exe node-vectors`, and `guest-diff`, the Lean mirror of the guest and its honest hint generator against real aggregations. These run for the present verifier; with the Rust salted verifier, fixtures for the second-digest verifier give this repository's `verifyDeferredWithHash₂` its first comparison with code.

## 6. A plan

Each step ends in trees that build: the fork's, with the deployed guest's theorem intact, and this repository's. Sizes are estimates from the counts above; CPU hours are for a full build of what the step adds.

1. **The salted guest in Rust.** The compiler change for main's frame, with a compiler test; the guest source of section 2.1, with the key passed by the options of 2.2 decided by compiling both; the runtime, verifier, prover, leanDA and aggregation changes of 2.3 to 2.5; the tests of section 5 adapted and the new ones. It finds first the risks that cost least to find: main's words 2 and 3, the code size against 2^19, whether a salted tree proves and verifies. About 1,000 to 1,500 lines of Rust; cargo builds and tests on the VM, under an hour.
2. **The definitions in the fork.** The second-digest verifier, the keyed hash and digests, the salted node relation and `SaltedGuest` with `KnowledgeSound` moved from this repository into new fork modules; this repository re-pinned and importing them, its copies deleted. About 500 lines moved, and the five modules of this repository that import them directly change their imports; under an hour of builds.
3. **The salted data and B2.** `guest-export`, `guest-core`, `guest-cert` and the decoder tables for the salted source, into new modules; the B2 assembly copied from `Sound.lean`, `SoundFacts.lean`, `EndSound.lean`, `CoreData.lean` and `CoreNames.lean` with the salted indices, B1's obligations as hypotheses. Generated data of the deployed guest's size (about a million lines, `Statement/Data` and `Guest/Data` together), about 5,700 hand-written lines copied (the B2 assembly and `Walk*.lean`) with a fifth edited; about 4 CPU hours. It finds whether the checks fit 12 GB.
4. **The unchanged functions.** The transfer lemma and its agreement checks, then each unchanged family's statements at the salted program; if the lemma fails, the families copied and renumbered. A few hundred lines, or about 45,600 copied lines with index edits; under 1 CPU hour, or about 1.5.
5. **The changed families, callee first.** Merkle and the walk, Opening, Whir's dispatch and queries, Terminal, Digest, Da, VerifySub, then Main with the walk obligations `WalkKnown`. Start with Merkle and the walk, the smallest family whose meaning changes from `keccak256` to `keyedHash`, as the measure of how much of a proof survives, and revise the estimate after it. 15,000 to 30,000 changed or new lines, by the analogy of section 3.3 and a third to two thirds of the 47,000 closure lines; about 3 CPU hours per rebuild of these families, a tenth of it with `--dev`. This is the largest step and the one least certain.
6. **The end theorem and the decoder.** `guest_knowledge` for the salted guest, its decoder (the seed off words 2 and 3), the decoder's size bound and price bound with the salted tables' constants, `guestKnowledge_of_decode` at it, and `compiledSaltedGuest_knowledgeSound`. 1,000 to 3,000 lines, of the 8,700 hand-written decoder lines and `EndFinal.lean`; about 1 CPU hour, the precondition table near 12 GB.
7. **This repository.** The instance `compiledSaltedGuest`, the three end statements at it without the guest premise, pinned with their axioms in `Recursion/Theorems.lean`; the README's statement of what is assumed updated. 100 to 300 lines; the re-pin's new modules, about 8 CPU hours if built from scratch, nothing new if the fork's build directories are reused.

**Order.** Steps 1 and 2 are independent of each other. Step 3 needs step 1's source fixed. Step 4 can run beside step 5. Step 6 needs 3 to 5, and step 7 needs 6.

## 7. The cap on a node's claims

`main` reads its counts in the exponent and asserts each a power of the generator. It allows at most `MAX_RECURSIONS = 16` children and at most one direct DA check. It requires the two regions' total `n_total_g` (declared claims and duplicate slots of both schemes) to be a memory address, so below `2^30`, and at most `MAX_CLAIMS = 2^20 - 1`. For the cap the prover hints the total's two digits in base `CLAIMS_RADIX = 2^10` in the exponent, `claims_hi_g = g^a` and `claims_lo_g = g^b`, and `main` checks `assert log(claims_hi_g) < CLAIMS_RADIX`, `assert log(claims_lo_g) < CLAIMS_RADIX` and `assert claims_hi_g ** CLAIMS_RADIX * claims_lo_g == n_total_g`, the power by ten squarings, so `n_total = 2^10·a + b ≤ 2^20 - 1`. The radix is a compile-time placeholder, and the Rust prover refuses a node of more claims.

The cap bounds every count the decoder reads but the children: the declared claims and each child's claims are slots, and the raw signatures of both schemes together are at most `2^20 - 1` without a check of their own, since each writes its own mark into a slot of its scheme's region and memory is write-once.

A range check `log x < k` proves `x = g^e` and its complement `g^(k-1-e)` both memory addresses, so an honest prover's memory holds the complement's address. Each digit's complement is below `2^10`, within every memory the verifier admits, so the cap does not force the memory size: a leaf of one signature has `2^15` words of memory. One range check of the total against `2^20` would need `2^20` words at every node. The two digits cost a node 15 steps more than that check.

With the cap, on valid executions of at most `2^30` steps the decoder runs within `2053965827132468` steps (about `2^50.87`), and a decoded statement has at most `2^20` signature claims (`End.saltedGuest_correct`, `LeanVM/SaltedGuest/EndCorrect.lean` in the fork).

## What I read, what I infer, what I did not check

**Read.** In this repository: [plan.md](plan.md), [seed-channel.md](seed-channel.md) (sections 1, 2.2, 3 and 4), [salted-spec.md](salted-spec.md) (section 1), [salted-formal.md](salted-formal.md), `RecursionStatement/Salted/Node.lean` and `Hash.lean` in full, `Salted/Statement.lean` from its end statements on, `RecursionStatement/SecondDigest/Verifier.lean` and `Seeded.lean`, `Recursion/Tree.lean` around `compiledGuestKnowledgeSoundness`, the README's build and trust sections. In the fork's Rust: the guest's `main`, `aggregate_claims`, `verify_sub`, `verify_merkle_cap`, `walk_window`, `walk_path`, `opening_query`, `opening_queries`, the DA functions, the claim-list functions, the end of `verify_tables` and the start of `check_opening_terminal`; the KECCAK and public-input sections of `zkDSL.md`; the frame ABI and main's lowering in `lower.rs`; `execute_with`, `prove`, `verify`; the Rust verifier's `walk`, `merkle.rs`, `da.rs`; `fiat_shamir/src/merkle.rs`; `LeafHasher` and the prefix-state hashing; `statement.rs`, `proof.rs::verify`, the placeholders for the batching seed and the padding root; the test names. In the formalization: `formal/AGENTS.md`, the docstrings of `Guest/Core.lean`, `Check.lean`, `CheckSound.lean`, `Sound.lean`, `SoundFacts.lean`, `EndSound.lean`, `EndFinal.lean` (in full), `Renumber.lean`, `CoreNames.lean`, `B2C/CertFirewall.lean`, `B2C/B2Final.lean`, `WalkKnownAll.lean`, `WalkLq.lean`, `Bounds/Guest/Budget.lean`, `B1/Digest/Interface.lean`, `B1/Digest/Statement.lean` (its template), `B1/Merkle/Meaning.lean`, `B1/VerifySub/Sound.lean`, `SubSoundW`; `GuestKnowledgeSoundness`, `NodeRelation` and its parts, `ExplainsPublicInput`, the decoder bounds in `Statement/LeanVmGuest.lean`; `guestKnowledge_of_decode`, `decoderProgram_spec`; `Program.relN`, `Program.Rel`; `lake-build.py`'s docstring; the guest-export crate's manifest and main; the diff of upstream commit `524a27ce1` by file and in Da and KeccakGkr.

**Counted.** Lines, files and literals by `wc` and text search; compiled functions by their names in the core data; instructions by kind in the bytecode data; the import closure from import lines; CPU time and memory from the two build tables, the measured one incomplete.

**Inferred.** That regenerating the data rebuilds every kernel check (from the bytecode being imported by each check and from code addresses moving). That a B1 proof of an unchanged function needs only index edits (from one upstream diff). That the transfer lemma holds and costs a few hundred lines. That a re-pin which adds modules rebuilds only them. The code size of section 2.6. That B2C and `Memory` are completeness only (from `B2Final.lean` and the import closure). All line and hour estimates.

**Not checked.** Whether option (c) of 2.2 compiles; how the formalization models main's frame start; the compiler's handling of words 2 and 3 beyond the ABI; whether `verify_sub` writing the second claims keeps their order equal to `publicInputPhase₂`'s, which it must, since the batching's powers follow the order; how long a full build takes in wall time; the prover's code in `leanvm_core` beyond `prove`; the soundness of the Rust changes, which no Lean statement covers.

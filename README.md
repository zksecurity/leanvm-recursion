# leanerVM recursion

A theory of full recursion for leanVM with concrete Keccak, in Lean 4, on top of leanVM's own Lean formalization (`formal/` in [leanEthereum/leanVM](https://github.com/leanEthereum/leanVM), pinned in `lakefile.toml`). It imports leanVM's `Statement`, `common` and `lean_vm` projects at the pinned commit and their dependency revisions. leanVM's formalization proves single-proof knowledge soundness in the random-permutation model; this project adds soundness across recursion levels at the deployed Keccak: what acceptance without extraction means when the extractor reads a list of hash inputs that the adversary outputs, instead of a random oracle's query log, at one proof and then at every node of the recursion tree.

## Layout

`RecursionStatement/` holds definitions and end statements only, as leanVM's `Statement/` does; `Recursion/` holds the proofs, and `Recursion/Theorems.lean` checks the end theorems against their statements and pins their axioms to Lean's three.

- `RecursionStatement/Events.lean`: the events, each one definition generic in the hash's and the permutation's answers.
- `RecursionStatement/Core.lean`: `SingleProofCore`, the core at the deployed Keccak.
- `RecursionStatement/Check.lean`: the escape checker `escapeCheck` and `EscapeCheckDecides`.
- `Recursion/Escape.lean`: escape from doom.
- `Recursion/ListExtraction.lean`: extraction from a fixed list.
- `Recursion/Total.lean`: the random-oracle reading of the verifier with total answers is the deployed verifier.
- `RecursionStatement/Tree.lean`: the tree extractor `extractTree`, `TreeSoundness`, `ApplicationSoundness` and `TreeBound`.
- `Recursion/Core.lean`, `Recursion/Check.lean`, `Recursion/Tree.lean`: the proofs of the end statements.
- `RecursionStatement/Game.lean`: the executable doom `leanVmDoom`, the escape game `escapeGame`, `LeanVmDoomDecides` and `EscapeGameDecides`; `RecursionStatement/Doom/`: the executable doom, rule by rule and phase by phase; `Recursion/Doom/`, `Recursion/Game.lean`: its agreement with leanVM's.

## The model

The adversary outputs a program, a public input, a proof and the list `L` of the Keccak-256 inputs it computed. The verifier is leanVM's `leanVmVerifier` with Keccak-f[1600]; the extractor is leanVM's `Extraction.extract`, reading Keccak-256's answers at the listed inputs and the list.

The events read the verifier's run with the hash answering only what the list explains (`listedTable`): the listed inputs and the verifier's IV input, which the verifier hashes before it reads the proof. Its extracted history (`listedHistory`, leanVM's `extractedHistory`) holds the words the listed inputs commit to and the challenges the permutation produced, and leanVM's doom certificate `leanVmCert` reads it.

- `Unlisted`: the run accepts under the hash's answers and not under the listed ones, so an accepted opening climbs through an unlisted input.
- `Collision`: two distinct listed inputs, the IV input among them, have one digest.
- `IncompleteEscape`: a group of challenges leaves doom at a boundary one of whose committed words the list leaves incomplete.
- `CompleteEscape`: a group of challenges leaves doom at a boundary whose committed words are complete.

A committed word is complete when every position is read by an opening that climbs through listed inputs. Without a collision a complete word is the word its root commits to, whatever else the list holds; a word with an unlisted column is not fixed by its root, since the list can be chosen after the challenges, and so can every doom predicate that reads the word. So only complete words enter `CompleteEscape`, the event a correlation-intractability assumption can bound.

## The theorems

- **Escape from doom** (`escape_of_doomedRun`): with injective hash answers, a doomed boundary on the extracted history of an accepted run is followed by a group of challenges that starts at a doomed boundary and ends outside doom (`GroupEnd`: at the next prover move or the verdict). It follows from the certificate's fields along the history (`escape_of_reachable`).
- **Extraction from a list** (`extract_of_extracted_listed`): leanVM's `Sound.extractor_of_extracted` with a fixed answer table and a list of inputs in place of a prefix of the ordered log: if the answers at the listed inputs are injective and the announced root's accepted openings climb through listed inputs only, a good candidate makes the extractor return a valid execution.
- **The single-proof core** (`singleProofCore_holds : SingleProofCore`): acceptance by leanVM's verifier at the deployed Keccak, with the extractor on the list returning no valid execution, implies `Unlisted`, `Collision`, `IncompleteEscape` or `CompleteEscape` at the deployed Keccak.
- **The escape checker** (`escapeCheckDecides_holds : EscapeCheckDecides`): `escapeCheck d` decides "no collision and `CompleteEscape`" from the adversary's output, for any executable doom predicate `d` that agrees with `leanVmCert`'s on the listed history. Everything but the doom predicate is computed: the collision test, the listed history with leanVM's computed committed words, boundaries and groups, and completeness by leanVM's top-down descent.

- **Soundness across recursion levels** (`treeSoundness_holds : TreeSoundness`): for a guest witness decoder program `D` with leanVM's `GuestKnowledgeSoundness D`, if the outer verifier accepts the root (leanVM's verifier accepts the root proof of the guest program on the root statement's digest under the deployed seed, and the root's deferred claim holds), then every node of `extractTree D L d s π` is explained (`NodeRelation` under the deployed seed, of the statement its parent gives it), or a named event holds at a node: awareness (`Unlisted` or `IncompleteEscape`), a collision among the listed inputs, an escape over complete words, a bad batching challenge (leanVM's `BatchBad`), or a Keccak-256 collision among leanVM's `collisionCandidates`.
- **The application** (`applicationSoundness_holds : ApplicationSoundness`): on the same terms, every signature claim of the root has a verifying raw signature in the tree or sits in a frontier node's list, and every claim has one where the frontier is closed (`FrontierClosed`); a root DA digest that is the digest of a DA claim `c` is opened by some node's matrix at `c`'s root and challenge, or passed to the frontier, or shared by another DA claim, or the zero digest. That the rows are then codewords needs the outer verifier's derivation of the membership challenge, which is not modelled.
- **The bound** (`treeBound_holds : TreeBound`): for an adversary given as a function of coins under any distribution, the probability that the root is accepted and the tree is not good is at most the sum of five advantages, each the probability that one event holds at some node of the same extracted tree.

The tree extractor runs, at each node, leanVM's extractor on the list and the decoder program within its size bound and budget, and reads its output with leanVM's parse (`Cost.decodeDecoded`); the decoded witness's children are the next nodes. It is computable and makes no choice.

## Against an ideal hash

The tree theorem's advantages are assumptions about Keccak. Their ideal-model counterparts are end statements in leanVM's random-permutation model (`RecursionStatement/Ideal.lean`, proved by `idealTheorems` in `Recursion/IdealTheorems.lean`), for an adversary with coins of `Q` queries to `π` and `π⁻¹` that outputs a list of records of the event's kind, with one budget over its queries and the experiment's and no factor in the number of records. Each event is the tree's definition at the answers the experiment saw, the list of hash inputs the inputs of the Keccak-256 evaluations of the adversary's own transcript (`transcriptInputs`), as leanVM's extractor reads it. The tree's batching and digest events are the Keccak instances of `BatchBadWith` and `HasCollisionWith` (`batchBadAt_eq`, `digestCollisionAt_eq`); the escape events require the run to accept, which the tree theorem charges them only on.

- `CoreEventsRpm` (awareness and escape, `N` records): `Q · 2^-128 + 9 Q² · 2^-256 + Q'² · 2^-508`, `Q = QA + 12674 N`, `Q' = QA + 12674 · 2^30 · N` (`coreEvents_rpm_closed`).
- `ListCollisionRpm`: `5 (QA + N)² · 2^-256 + (QA + N (b/136 + 1))² · 2^-508`, for IV inputs of at most `b` bytes.
- `DigestCollisionRpm`: `5 (QA + 6N)² · 2^-256 + (QA + 6N (b/136 + 1))² · 2^-508`, for candidate inputs of at most `b` bytes.
- `BatchingRpm` (bounded batching, fewer than `M` children): `Q · max(M, 1) · 2^-191 + 5 Q² · 2^-256 + (QA + N · QB · 2^32)² · 2^-508`, `Q = QA + N · QB`, `QB = batchingQueryBound bytecode M`.

The proofs go through leanVM's two-oracle random-oracle model: `romSound_list`, `romSound_any` (leanVM's potential, which already reads every statement, for a list), `listed_eq` (word stability for every root a run reads), `prEvent_logged2_hits_le` (a fresh verifier answer equal to a root some proof carries), the failure event for collisions, and leanVM's transfer, here kept generic in the adversary's output with its transcript (`rpmT_le_rom`, `transcriptHashes_eq_generic`).

The tree charges `BatchBadAt` at a node whose batching accepts, whose claim holds and with a false child claim; with fewer than `M` children that node is the bounded batching's event at Keccak (`boundedBatchFalse_of_node`). Nothing in leanVM's end statements bounds a decoded witness's children: `GuestKnowledgeSoundness` leaves the decoder a parameter and `NodeRelation` admits any number. leanVM's guest proof has the bound (`B1.Main.MainFacts.kids`: `lg σ 6 ≤ 16`); adding `witness.children.length ≤ 16` to `NodeRelation` would make the batching bound unconditional at `M = 17`.

No tree-level statement exists in an ideal model: a node's statement is about a guest that computes the deployed Keccak.

## The executable escape game

`leanVmDoom prog input` (`RecursionStatement/Game.lean`) computes the predicate of leanVM's doom certificate, `(leanVmCert prog input).D`, and `escapeGame` is the escape checker at it: a closed program from the adversary's output, with the answers as parameters, to the verdict "no collision among the listed inputs, and `CompleteEscape`" (`escapeGameDecides_holds : EscapeGameDecides`). At Keccak its event is the tree theorem's `CompleteEscape`, so a claimed break of the correlation-intractability assumption can be checked by running it.

The doom is computed rule by rule (`RecursionStatement/Doom/`): each of leanVM's specification rules and leaves has a Bool counterpart, each phase's specification a Bool definition of the same structure, and `Recursion/Doom/` proves that each decides leanVM's doom on the runs of its program (`Decides`), so `leanVmDoom` is leanVM's doom on every reachable history (`leanVmDoomDecides_holds : LeanVmDoomDecides`). The escape checker reads the doom only on prefixes of the listed history; with no collision among the listed inputs that history is a run of the verifier (`reachable_extractedHistory_any`), and with a collision the game answers `false`. This is the domain of agreement.

At a return of `p` in `p.bind f` the start doom of `f` is implied by `p`'s doom, so a specification's doom is read on its non-empty runs only, and the postconditions read only at returns, the existential ones among them, drop out. The sets the dooms range over are finite and listed: the candidates of the stack's word are the list decoder's (`candList`, through leanVM's `candidates_subset_decodeStacks`), a WHIR level's list of close interleaved codewords is the encodings of the close messages among all of them (`allMsgs`, `violB`), and multiaffinity of a running weight is checked at every point. Where the specifications choose, the choice is computed: the sizes are read back from the announced layout (`sizesOf`, through `verifierLayout_injective`); the table point is the point of the claim on column `113`, which the bus phase and the table sumcheck return once (`retOK_busTable_point`), and every point the specification may choose agrees with it where the doom reads it (`auxAt_take`); the WHIR ladder is the one the shape computes. leanVM's noncomputable families of the Keccak reduction are copied computably and proved equal (`Recursion/Doom/KeccakFam.lean`), and a WHIR level's code is read off its checked certificate (`deployed_certs`).

The predicate enumerates field elements and messages: it is executable and not fast.

## Building

Every command below runs under a memory cap. After `lake exe cache get`, build with leanVM's admission script from the dependency checkout:

```sh
systemd-run --user --scope -p MemoryMax=12G -- python3 -I .lake/packages/lean-vm/formal/lake-build.py . --no-scope --mem 10
```

The build needs leanVM's protocol proofs and its light guest modules (batching, statement binding, the decoding's parse), not its guest certificates.

## The earlier model

Tag `compstark-leanvm-protocol` holds a self-contained Lean model of leanVM's proof system with a prover, a verifier and a soundness analysis. Its table-independent components are part of [CompStark](https://github.com/zksecurity/CompStark).

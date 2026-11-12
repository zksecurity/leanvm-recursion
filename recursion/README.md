# Recursion on leanVM's formalization

A Lake project on top of leanVM's own Lean formalization (`leanEthereum/leanMultisig`, directory `formal/`, pinned in `lakefile.toml`). It imports leanVM's `Statement`, `common` and `lean_vm` projects at the pinned commit and their dependency revisions, and never edits them. This first step is the single-proof core at the deployed Keccak: what acceptance without extraction means when the extractor reads a list of hash inputs that the adversary outputs, instead of a random oracle's query log.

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

The tree theorem's advantages are assumptions about Keccak. Their ideal-model counterparts are proved in leanVM's two-oracle random-oracle model (Keccak-256 and Keccak-f[1600] independent random oracles), the step of leanVM's own proofs before the random-permutation model, for an adversary that outputs a list of records, with one budget over its queries and every query the experiment makes, and no factor in the number of records. Each event is the tree's definition with the hash's and the permutation's answers swapped: the core's events take the answers as parameters, and `BatchBadWith`, `HasCollisionWith` (`RecursionStatement/Generic.lean`) are the batching's and the digest's, the tree's events their Keccak instances by `batchBadAt_eq` and `digestCollisionAt_eq`. The escape events require the run to accept; the tree theorem charges them only on accepted runs.

- `romSound_list`: leanVM's `romSound_log` for a list of records. Its potential already reads every statement; only the experiment was of one record.
- `coreEvents_rom`: with the list of hash inputs the adversary's own log, `Unlisted`, `IncompleteEscape` or `CompleteEscape` at some record has probability at most `Q · 2^-128 + 9 Q² · 2^-256` (`coreBound_le`), `Q` the adversary's queries plus `12674` per record. Without a failure of the log and without a fresh answer of the verifier equal to a root some proof carries, the listed run is the run of the log (`listed_eq`, from leanVM's word stability for every root), so `Unlisted` never holds and an escape is doom on an accepted run.
- `listCollision_rom`, `digestCollision_rom`: a collision among the listed inputs, or among a pair of seeded statements' candidates, at the log's answers, is a failure of the log: `5 Q² · 2^-256`.
- `batching_rom`: leanVM's `batch_rom` for a list of batching proofs of fewer than `M` children: `Q · max(M, 1) · 2^-191 + 5 Q² · 2^-256`.

No tree-level statement exists in an ideal model: a node's statement is about a guest that computes the deployed Keccak.

leanVM's doom predicate is not executable: `leanVmCert` is a classical specification, so an executable `d` for it is not part of this project.

## Building

Every command below runs under a memory cap. After `lake exe cache get`, build with leanVM's admission script from the dependency checkout:

```sh
systemd-run --user --scope -p MemoryMax=12G -- python3 -I .lake/packages/lean-vm/formal/lake-build.py . --no-scope --mem 10
```

The build needs leanVM's protocol proofs and its light guest modules (batching, statement binding, the decoding's parse), not its guest certificates.

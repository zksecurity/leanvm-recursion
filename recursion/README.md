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
- `Recursion/Core.lean`, `Recursion/Check.lean`: the proofs of the end statements.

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

leanVM's doom predicate is not executable: `leanVmCert` is a classical specification, so an executable `d` for it is not part of this project.

## Building

Every command below runs under a memory cap. After `lake exe cache get`, build with leanVM's admission script from the dependency checkout:

```sh
systemd-run --user --scope -p MemoryMax=12G -- python3 -I .lake/packages/lean-vm/formal/lake-build.py . --no-scope --mem 10
```

The build needs leanVM's protocol proofs, not its guest proofs.

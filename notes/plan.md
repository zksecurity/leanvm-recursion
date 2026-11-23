# Plan and state of the salted result

Working note for whoever continues the work. It records what was agreed with the project's owner and where the work stands. The specifications are [salted-spec.md](salted-spec.md) and [extractor-spec.md](extractor-spec.md).

## The target

A soundness theorem with a number for leanVM's recursive aggregation with a published salt. Its text and the conventions behind it are in [statement-conventions.md](statement-conventions.md); it is `aggregationSoundness` in `Recursion/AggregationSoundness.lean`. The hypothesis on Keccak compares Keccak-f with the average permutation in four local games, for programs that may ask for the permutation; the reduction runs the tree extractor itself; the bound is the total work, the adversary's and the extractor's, times a power of two.

Decisions taken:

- The salt is one uniform string published at deployment; the seed derived from it keys the hashing. It is not the signed message.
- The model of computation is chosen for the statement: programs of leanVM's cost machine that may ask for the permutation at one step or more a call, so that one definition of the advantage serves Keccak-f and a random permutation. No cost of computing Keccak is a parameter.
- What can be proved is proved inside the theorem: the bounds against a random permutation with stored data, and the rarity of bad challenges. The hypothesis has no numbers.
- The extractor follows the proof's later rounds and decodes from erasures; list decoding is not used. The index of the list is built once for a tree.
- The cost is counted in distinct nodes (level, statement, proof). Real aggregation trees are narrow and deep: about 40 nodes for 30,000 signatures, about 1,300 for 900,000.
- Awareness in the form the extractor needs (enough of each level's word is listed on every accepted proof) is accepted as a condition of the event.
- The salted guest caps a node's signature claims at `2^20`, so that the bound on a statement's claims is a property of the guest.
- The sum-of-advantages form of the result, and a hypothesis stated on the extracted tree or with a reported tree, are not wanted.

## State

- The end theorem is proved for the salted guest, without a hypothesis about it, with its exact form (`aggregationSoundnessExact`) and figures (`aggregationFigures`). They are the theorems for a general correct guest (`Recursion/Bounded/Soundness.lean`) at the salted guest.
- The salted guest is written and proved correct in the fork (`mitschabaude-bot/leanVM`, branch `zks/salted`, pinned here): `End.saltedGuest_correct` states the clauses of `SaltedGuest.Correct`, and `saltedGuest_correct` (`Recursion/GuestCorrect.lean`) is `SaltedGuest.Correct` for it. The salted hashing, the node relation, the verifier with a second public digest and the bit length of a program are the fork's definitions.
- leanDA's `Statement/LeanDa.lean` declares a second `Fintype K` (`LeanDa.instFintypeK`), in scope wherever the salted hashing is. `RecursionStatement/Events.lean` gives leanVM's `instFintypeK` priority, so that the files that import it stay on leanVM's instance; a lemma of leanDA's stated with its own instance is used through `Nat.card` (`Recursion/Aggregation.lean`).
- Awareness against a random permutation is proved for the list of the messages whose keyed chains the adversary asked for after the salt (`chainAwarenessTheorems`), without stored data, from preset edges and with stored bits.

## Slack that could be recovered

- The reduction forwards each of the adversary's calls at 17 steps, so the adversary's time counts `19/2` in the reduction's. A machine with the permutation as an instruction would not pay this.
- A run's time is split into a bound on its calls and a bound on the checking (`3/2`). Taking the two together needs leanVM's transfer from a random permutation to a random oracle with one bound on the adversary's queries and the check's (`LeanVM.Rpm.detRun_le_rom` and `rpmRun_le_det` take them separately), and with it the statements of the games against a random permutation, which take `Q` and `w` separately.
- The transfer from preset edges to stored bits is used with the published constants; its proof gives sharper ones (`prEvent_adviceRun_le`).

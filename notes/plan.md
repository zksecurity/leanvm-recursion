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

- The end theorem is proved for a salted guest `G` with `G.Correct` as a hypothesis, with its exact form (`aggregationSoundnessExact`) and figures (`aggregationFigures`).
- The salted guest is written and proved correct in the fork (`mitschabaude-bot/leanVM`, branch `zks/salted`): `End.saltedGuest_correct` states the clauses of `SaltedGuest.Correct`. This repository does not import it yet. Importing it means pinning that branch, taking `MachineProgram.bits` from the fork's `LeanVM/Salted/ProgramCode.lean` in place of the copy here, and instantiating the theorem, after which `G` and its hypothesis leave the statement.
- Awareness against a random permutation is proved for the list of the messages whose keyed chains the adversary asked for after the salt (`chainAwarenessTheorems`), without stored data, from preset edges and with stored bits.

## Slack that could be recovered

- The reduction forwards each of the adversary's calls at 17 steps, so the adversary's time counts `19/2` in the reduction's. A machine with the permutation as an instruction would not pay this.
- A run's time is split into a bound on its calls and a bound on the checking (`3/2`); the ideal-model chain could take the two together.
- The transfer from preset edges to stored bits is used with the published constants; its proof gives sharper ones (`prEvent_adviceRun_le`).
- `Recursion/Seg/Reads.lean` has one `set_option maxRecDepth`, which the project's rules do not allow; removing it needs a restated lemma.

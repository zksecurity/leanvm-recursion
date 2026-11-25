# Plan and state of the salted result

Working note for whoever continues the work. It records what was agreed with the project's owner and where the work stands. The specifications are [salted-spec.md](salted-spec.md) and [extractor-spec.md](extractor-spec.md).

## The target

A soundness theorem with a number for leanVM's recursive aggregation with a published salt. Its text and the conventions behind it are in [statement-conventions.md](statement-conventions.md); it is `aggregationSoundness` in `Recursion/AggregationSoundness.lean`. The theorem holds at every price of a call `c ≥ 32` and takes four hypotheses on Keccak, `KeccakAsHardAsRandom c` of each of four games, which compare Keccak-f with the average permutation, up to `2^-200`, for programs of at most `2^64` bits that may ask for the permutation at `c` steps a call; each game has its own output and its own count of evaluations. The reduction runs a preparation, which asks for the permutation, and the tree extractor itself; the bound is the work, the adversary's time and the extractor's steps divided by `c` and the evaluations of checking counted in full, times a power of two.

Decisions taken:

- The salt is one uniform string published at deployment; the seed derived from it keys the hashing. It is not the signed message.
- The model of computation is chosen for the statement: programs of leanVM's cost machine that may ask for the permutation at `c` steps a call, so that one definition of the advantage serves Keccak-f and a random permutation. The price of a call `c` is a parameter of the theorem; what computing Keccak-f costs on the machine is neither assumed nor proved, and a choice of `c` read as a statement about all computations assumes that no program of at most `2^64` bits computes Keccak-f in fewer than `c` steps. A program with tables can compute it in fewer steps than `keccakFProgram`'s `13196`.
- What can be proved is proved inside the theorem: the bounds against a random permutation with stored data, and the rarity of bad challenges. The hypotheses have no numbers besides their range: programs of at most `2^64` bits, so that tables for computing Keccak-f stay below that size, and a slack of `2^-200` for times at which a game is won only by luck of the permutation. The adversary has at most `2^63` bits, so that the reduction stays within `2^64`.
- The extractor follows the proof's later rounds and decodes from erasures; list decoding is not used. The hashing of the adversary's list and of the root statement is done by a preparation that asks for the permutation, one call a block; the index of the listed pairs is built once for a tree, by one merge sort, and a lookup is one binary search.
- The cost is counted in the nodes of the tree, at most the root's node count. Real aggregation trees are narrow and deep: about 40 nodes for 30,000 signatures, about 1,300 for 900,000.
- Awareness in the form the extractor needs (enough of each level's word is listed on every accepted proof) is accepted as a condition of the event.
- The salted guest caps a node's signature claims at `2^20`, so that the bound on a statement's claims is a property of the guest.
- The sum-of-advantages form of the result, and a hypothesis stated on the extracted tree or with a reported tree, are not wanted.

## State

- The end theorem is proved for the salted guest, without a hypothesis about it, at every `c ≥ 32`, with its exact form at every `c ≥ 1` (`aggregationSoundnessExact`) and figures at `c = 2^12` (`aggregationFigures`). They are the theorems for a general correct guest (`Recursion/Bounded/Soundness.lean`) at the salted guest.
- The salted guest is written and proved correct in the fork (`mitschabaude-bot/leanVM`, branch `zks/salted`, pinned here): `End.saltedGuest_correct` states the clauses of `SaltedGuest.Correct`, and `saltedGuest_correct` (`Recursion/GuestCorrect.lean`) is `SaltedGuest.Correct` for it. The salted hashing, the node relation, the verifier with a second public digest and the bit length of a program are the fork's definitions.
- leanDA's `Statement/LeanDa.lean` declares a second `Fintype K` (`LeanDa.instFintypeK`), in scope wherever the salted hashing is. `RecursionStatement/Events.lean` gives leanVM's `instFintypeK` priority, so that the files that import it stay on leanVM's instance; a lemma of leanDA's stated with its own instance is used through `Nat.card` (`Recursion/Aggregation.lean`).
- Awareness against a random permutation is proved for the list of the messages whose keyed chains the adversary asked for after the salt (`chainAwarenessTheorems`), without stored data, from preset edges and with stored bits.

## Slack that could be recovered

- The reduction forwards each of the adversary's calls at 17 steps, so the adversary's time counts `(c + 18) / (c + 1)` in the reduction's, 2 at `c = 16` and about 1.5 at `c = 32`. A machine with the permutation as an instruction would not pay this.
- The transfer from preset edges to stored bits is used with the published constants; its proof gives sharper ones (`prEvent_adviceRun_le`).
- The node extractor's price is rounded to one constant a proof, `2^51 - 2^49` and `1589` a unit of the proof's size (`nodeBudget_le_deep`).
- leanVM's runner prices every step of a run at its most expensive instruction, a call of Keccak-f at leanVM's compiled permutation of 335,259 steps (`keccakF_cost`, `executeWith_cost`, the fork's `LeanVM/Cost/Bounds/Step.lean`), about 366,000 steps a step in all (`runnerStepPrice`). The node extractor's run of the extracted execution, `2^30` steps, is about `2^48.6` at that price. `Recursion/KeccakPrice/` has a permutation program within 13,196 steps; pricing the run with it needs a runner of its own here, whose step function calls that program, with a proof that it computes leanVM's runner and a price of its step. The guest decoder's bound, the fork's, prices its replay of the execution in the same way.

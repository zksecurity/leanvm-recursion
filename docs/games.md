# The games

The four games of the hypotheses on Keccak, and the hypotheses themselves. The [README](../README.md) gives the summary; [the salted leanVM](protocol.md) defines the salt, the seed $\sigma$ and the keyed hash $H_\sigma$.

## Games and their check

A *game* (`Game`, `RecursionStatement/Salted/Comparison.lean`) has four parts: what a player outputs, how that output is read off the result of the player's run, when an output wins against a permutation `f` for a salt (`Wins`), and how many evaluations of `f` checking an output takes (`evaluations`). A *player* is an oracle program ([the model](theorem.md#the-model-of-computation)). It receives the salt and its seed and outputs *records* of the game's kind (`RecursionStatement/Salted/Games.lean`): collision records, a list of hash inputs with statements and proofs, batching records, or matrix records. A record names the strings to be hashed; the check computes the hashes itself. A game has no tree, no extractor and no recursion in it.

Checking an output evaluates the permutation a known number of times. Every game counts the seed's evaluations (`seedEvaluations`: the seed's hash twice and the keyed hash of the input of leanVM's initial value) and then its own records': a Keccak-256 call counts its blocks of 136 bytes, a sponge call counts one, and a verifier run counts leanVM's bound of 12,674 calls and the hashes of the proof's openings. That the check of a player's records makes at most `Records.evaluations` evaluations, the seed's and those of each kind of record, is proved (`RecordsCheckWithinEvaluations`, `RecursionStatement/Salted/Checks.lean`).

`game.Wins f salt output` is the game's check with Keccak-f replaced by `f`: Keccak-256 is the sponge over `f`, and Keccak-f is `f`. At `f = keccakF` these are the games below (`won_keccak`, `Recursion/Bounded/Event.lean`). The four games are `collisionGame`, `proofChallengeGame`, `batchingGame` and `membershipGame`, the definitions `collisionGameFor` and so on at the salted guest.

## The four games

A challenge is *bad* when it lets a false claim pass a check. The *share* of bad challenges is the probability that a uniformly random challenge is bad.

| Game | The player outputs | It wins when | Share of bad challenges |
|---|---|---|---|
| Collision (`WinsCollision`) | strings: listed inputs, statements, DA claims, DA roots | two different strings among them and the salt's own string have the same Keccak-256 digest, or one has the zero digest | none |
| Proof challenges (`WinsProof`) | a list of hash inputs, and statements with proofs | the list has no collision under $H_\sigma$, the verifier accepts a proof with the hash answering only listed inputs, and a group of its challenges is bad or an unsupported codeword passes the queries of a completely listed level ([below](#proof-challenges)) | $2^{-128}$ (`proofError`) |
| Batching (`WinsBatching`) | at most 16 children of the bytecode's shape and batching hints of $\log_2 \lvert\text{bytecode}\rvert$ rounds | the challenge that combines the children's claims, or a round of the sumcheck after it, is bad | $17 \cdot 2^{-191}$ (`batchingError`) |
| Membership (`WinsMembership`) | a DA root and a matrix | the matrix opens the claim derived from the root, and a row is not a codeword | at most $(2^{14} - 1) \cdot 2^{-192}$ (`membershipError`) |

### Collision

The strings are keyed under the seed: a listed input $x$ as $\sigma \,\|\, 0^{240} \,\|\, x$, a statement as its digest's preimage and its two keyed claim lists, a DA claim keyed, and a DA root as the keyed claim the outer verifier derives from it. Every string but the salt's own starts with the seed. A collision breaks the binding of a Merkle root, a statement digest or a DA digest. The zero digest means "no DA claim" to the guest.

### Proof challenges

leanVM's verifier draws its challenges from the Keccak-f sponge over the transcript: for the sumchecks, for folding the committed data, for checking it outside the evaluation domain, and for choosing which columns to open. The definitions:

- A *group* is the run of challenges between two prover moves; its *boundary* is the history before it.
- A history is *doomed* when no candidate for the committed data satisfies the claims made so far. This is the state function of leanVM's round-by-round soundness proof.
- A history is read through the list: a committed word is known on its *listed* columns, those whose openings the list explains.
- A group's challenges are *bad* on its boundary when some reachable reading of the boundary with fewer listed columns is doomed before them and not after them (`BadChallenges`, `RecursionStatement/BadChallenges.lean`). In words: the challenges rescue a claim that could no longer be satisfied.
- A codeword the later rounds determine is *unsupported* when its encoding agrees with the folded word on fewer listed columns than the level's threshold, or fails the running claim. In words: what the list shows of the commitment does not back it.

The player wins when, on an accepted proof, a group without an opening has bad challenges (`BadGroup`), or an unsupported codeword passes the queries of a level whose committed word the list holds completely (`QueryPassComplete`). The same event at an incompletely listed word is a failure of awareness, not a win.

The share is proved for the verifier with a second public input. At every reachable boundary, after the discount of the proof of work before the group, at most $2^{-128}$ of the challenges are bad (`secondDigestBadChallengesDensity`), and at most $2^{-128}$ of the queries let an unsupported codeword pass (`queryPassDensityAtLevel`, `queryPassDensityAtLast`). These rest on leanVM's round-by-round soundness analysis, which contains its analysis of WHIR, of the sumchecks and of proof of work.

The set of bad challenges is fixed before the challenges are drawn. On any larger list without a collision, a bad group stays a bad group, and a passing query over a complete word stays one or becomes a bad group (`secondDigestBadGroupOnLargerList`, `secondDigestQueryPassOnLargerList`).

### Batching

A node verifies up to 16 child proofs. Each child leaves claims about the bytecode, read as a polynomial. The node folds them with a random linear combination, then a sumcheck reduces the combination to one evaluation. The batching transcript starts at the batching's seed call under $\sigma$ and absorbs the children's statement digests and claims before the first challenge. A challenge is bad when a false child claim survives the combination, or when a wrong round polynomial agrees with the true one at the challenge (`BatchBadFrom`, leanVM's `BatchBad`). The share is leanVM's theorem on its batching.

### Membership

The outer verifier accepts a DA root $R$ by squeezing a challenge $z$ from the seed and $R$. A matrix of 1 to 1024 rows of $2^{15}$ symbols *opens* the claim $(R, z)$ when its Merkle root under $H_\sigma$ is $R$ and each row has inner product zero with the dual codeword at $z$ (`OpensUnder`). For a row that is not a codeword of leanDA's Reed–Solomon code, this inner product is a nonzero polynomial in $z$ of degree below $2^{14}$, which gives leanDA's count of bad challenges.

## The bound against a random permutation

The proof bounds each game against a uniformly random permutation, for an adversary with stored data. These bounds are stated for the *local games* (`LocalGame`, `RecursionStatement/Salted/Comparison.lean`): the four games on a player's whole records (`Records`), which have one part for each game. The output of a game is mapped to records with the other parts empty (`GameOnRecords`, `Recursion/Bounded/Average.lean`).

An adversary against a random permutation (`IdealAdversary G queries storedBits`) stores bits computed from the whole permutation before the salt is drawn. After the salt, on those bits, the salt and its seed, it asks at most `calls` queries forwards and backwards and outputs records, which count only if checking them takes at most `checking` evaluations, with `calls + checking ≤ queries`. `localGame.idealAdvantage G queries storedBits` is the best probability over the permutation and the salt that it wins.

For $e = $ `queries` $\ge 1$ and $(S + 512)\, e \le 2^{250}$ (`Recursion/Bounded/IdealBounds.lean`):

| Game | Bound on `idealAdvantage` | Theorem |
|---|---|---|
| Collision | `2 * birthday e + storedData S e` | `idealAdvantage_collision_le` |
| Each challenge game, at its share $\delta$ | `2 * (e * δ + 7 * birthday e) + storedData S e` | `idealAdvantage_challenge_le` |

`birthday` and `storedData` are defined in [the theorem](theorem.md#the-exact-theorem). The factors 2 and the `storedData` term are the price of the stored bits. [Evidence](evidence.md) has the results these rest on.

## The hypotheses

```lean
def KeccakAsHardAsRandom (c : ℕ) (game : Game) : Prop :=
  ∀ time bits : ℕ,
    game.advantage c keccakF time bits ≤ 2 * 𝔼[f | game.advantage c f time bits]
```

The end theorem takes this property for each of the four games, at the same price of a call `c` (`hCollision`, `hProof`, `hBatching`, `hMembership`).

- `game.advantage c f time bits` is the largest probability, over the salt, with which an oracle program of at most `bits` bits wins `game` against `f`, a call at `c` steps (`Game.advantageFor`). The program's output counts only if its run and `c` steps for each evaluation of checking the output together take at most `time` steps (`OracleProgram.checkedOutputFor`).
- `𝔼[f | …]` is the average over all permutations of the 1600-bit state (`permutationAverage`).
- The two sides use the same definition, the same programs, the same time, the same length and the same `c`. The supremum is taken for each permutation separately, so on each side a program may carry data computed from that permutation.
- The factor 2 is there because a fixed permutation can be above the average by chance.
- The proof bounds the average by the ideal advantage of the game's local game at `time / (c + 1) + time / c` queries and `bits + 1` stored bits: the stored bits are the best program for the permutation, which makes at most `time / (c + 1)` calls and whose output is checked within `time / c` evaluations (`average_le_idealAdvantage`).

What they assume: Keccak-f is not much easier than an average permutation for these four games. Read as a statement about all computations, a choice of `c` also assumes that Keccak-f is not computed on the machine in fewer than `c` steps ([README](../README.md#the-assumptions-about-keccak)). The shares of bad challenges, the bounds against a random permutation and the counts of evaluations are proved, not assumed.

A point of care: leanVM proves Keccak evaluations inside its proofs, so whether a history is doomed depends on Keccak-f evaluated on committed rows. In `game.Wins f` the permutation `f` replaces Keccak-f in the hashing and in the challenges, while doom stays the fixed predicate of the verifier's certificate, which reads the fixed Keccak-f (`seededSecondDigest`, `RecursionStatement/SecondDigest/Seeded.lean`). Both sides of each hypothesis use this same fixed doom. The hypothesis on the proof-challenge game therefore also asserts that the Keccak-f inside doom gives a program no help against the Keccak-f that computes the challenges; [evidence](evidence.md#the-keccak-f-inside-doom) has what is proved about it.

## Awareness

Awareness is not a game. It is a condition in the theorem's event (`Aware`, `RecursionStatement/Salted/Event.lean`), at the list read off the record of the adversary's calls (`recordList`, `RecursionStatement/Salted/Record.lean`): at every node of the extracted tree,

- the verifier accepts the node's proof also when the hash answers only listed inputs; and
- at every level at which an unsupported codeword passes the queries, the list holds the level's committed word completely.

The second clause asks more than that the opened paths are listed. With an honest prover that hashes only what it opens, the later rounds' codeword has too few listed columns that agree with it, so it is unsupported, and it passes. A prover that asks for the permutation on every input it hashes is aware, since every committed word is then complete in the list.

The list is a fixed function of the record. Of the record's forward calls it keeps one for each capacity of an answer, the first, and from each it follows the chain of at most four forward calls back to the state after the seed's key, each call's input the state before it with a block absorbed; the bytes the chain absorbs, read as an input of 64, 384 or 512 bytes, the lengths the Merkle inversions read, are the listed input. Order of the calls does not matter.

Awareness is an assumption about provers, not about Keccak: an adversary breaks it by computing Keccak-f on the machine instead of asking, which leaves no chain in the record. Against a random permutation, a prover whose list is read off the chains of its queries after the salt is aware except with small probability ([evidence](evidence.md#awareness-against-a-random-permutation)).

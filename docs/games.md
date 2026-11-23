# The games

The four games of the hypothesis on Keccak, and the hypothesis itself. The [README](../README.md) gives the summary; [the salted leanVM](protocol.md) defines the salt, the seed $\sigma$ and the keyed hash $H_\sigma$.

## Records and their check

A *player* is an oracle program ([the model](theorem.md#the-model-of-computation)). It receives the salt and its seed and outputs *records*, one part for each game (`Records`, `RecursionStatement/Salted/Games.lean`). A record names the strings to be hashed; the check computes the hashes itself. A game has no tree, no extractor and no recursion in it.

Checking the records evaluates the permutation a known number of times (`Records.evaluations`): a Keccak-256 call counts its blocks of 136 bytes, a sponge call counts one, a verifier run counts leanVM's bound of 12,674 calls and the hashes of the proof's openings, and the seed's hash counts twice. That the check makes at most this many evaluations is proved (`RecordsCheckWithinEvaluations`, `RecursionStatement/Salted/Checks.lean`).

`game.Won f salt records` is the game's check with Keccak-f replaced by `f`: Keccak-256 is the sponge over `f` (`Game.WonFor`, `RecursionStatement/Salted/Comparison.lean`). At `f = keccakF` these are the games below (`won_keccak`, `Recursion/Bounded/Event.lean`).

## The four games

A challenge is *bad* when it lets a false claim pass a check. The *share* of bad challenges is the probability that a uniformly random challenge is bad.

| Game | The player outputs | It wins when | Share of bad challenges |
|---|---|---|---|
| Collision (`WinsCollision`) | strings: listed inputs, statements, DA claims, DA roots | two different strings among them and the salt's own string have the same Keccak-256 digest, or one has the zero digest | none |
| Proof challenges (`WinsProof`) | a list of hash inputs, and statements with proofs | the list has no collision under $H_\sigma$, the verifier accepts a proof with the hash answering only listed inputs, and a group of its challenges is bad ([below](#proof-challenges)) | $2^{-128}$ (`proofError`) |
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

The proof bounds each game against a uniformly random permutation, for an adversary with stored data. Such an adversary (`IdealAdversary`, `RecursionStatement/Salted/Comparison.lean`) stores bits computed from the whole permutation before the salt is drawn, then asks queries forwards and backwards; its queries and the check's evaluations together count toward `queries`. `game.idealAdvantage queries storedBits` is the best probability over the permutation and the salt that it wins.

For $e = $ `queries` $\ge 1$ and $(S + 512)\, e \le 2^{250}$ (`Recursion/Bounded/IdealBounds.lean`):

| Game | Bound on `idealAdvantage` | Theorem |
|---|---|---|
| Collision | `2 * birthday e + storedData S e` | `idealAdvantage_collision_le` |
| Each challenge game, at its share $\delta$ | `2 * (e * δ + 7 * birthday e) + storedData S e` | `idealAdvantage_challenge_le` |

`birthday` and `storedData` are defined in [the theorem](theorem.md#the-exact-theorem). The factors 2 and the `storedData` term are the price of the stored bits. [Evidence](evidence.md) has the results these rest on.

## The hypothesis

```lean
hKeccak : ∀ (game : Game) (time bits : ℕ),
  game.advantage keccakF time bits ≤ 2 * 𝔼[f | game.advantage f time bits]
```

- `game.advantage f time bits` is the largest probability, over the salt, with which an oracle program of at most `bits` bits wins `game` against `f` (`Game.advantageFor`). The program's records count only if its run and the check's evaluations together take at most `time` steps (`OracleProgram.checkedOutputFor`).
- `𝔼[f | …]` is the average over all permutations of the 1600-bit state (`permutationAverage`).
- The two sides use the same definition, the same programs, the same time and the same length. The supremum is taken for each permutation separately, so on each side a program may carry data computed from that permutation.
- The factor 2 is there because a fixed permutation can be above the average by chance.
- The proof bounds the average by the ideal advantage at `time / 2 + time` queries and `bits + 1` stored bits: the stored bits are the best program for the permutation (`average_le_idealAdvantage`).

What it assumes: Keccak-f is not much easier than an average permutation for these four games. The shares of bad challenges, the bounds against a random permutation and the cost of evaluations are proved, not assumed.

A point of care: leanVM proves Keccak evaluations inside its proofs, so whether a history is doomed depends on Keccak-f evaluated on committed rows. In `game.Won f` the permutation `f` replaces Keccak-f in the hashing and in the challenges, while doom stays the fixed predicate of the verifier's certificate, which reads the fixed Keccak-f (`seededSecondDigest`, `RecursionStatement/SecondDigest/Seeded.lean`). Both sides of the hypothesis use this same fixed doom. The hypothesis therefore also asserts that the Keccak-f inside doom gives a program no help against the Keccak-f that computes the challenges; [evidence](evidence.md#the-keccak-f-inside-doom) has what is proved about it.

## Awareness

Awareness is not a game. It is a condition in the theorem's event (`Aware`, `RecursionStatement/Salted/Event.lean`): at every node of the extracted tree,

- the verifier accepts the node's proof also when the hash answers only listed inputs; and
- at every level at which an unsupported codeword passes the queries, the list holds the level's committed word completely.

The second clause asks more than that the opened paths are listed. With an honest prover that lists only what it opens, the later rounds' codeword has too few listed columns that agree with it, so it is unsupported, and it passes. A prover that lists every input it hashes is aware, since every committed word is then complete.

Awareness is an assumption about provers, not about Keccak: any adversary can break it by listing nothing. Against a random permutation, a prover that lists the keyed inputs it hashed after the salt is aware except with small probability ([evidence](evidence.md#awareness-against-a-random-permutation)).

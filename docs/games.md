# The games

The four games of the hypotheses on Keccak, and the hypotheses themselves. The [README](../README.md) gives the summary; [the salted leanVM](protocol.md) defines the salt, the seed $\sigma$ and the keyed hash $H_\sigma$.

## Games and their check

A *game* (`Game`, `RecursionStatement/Salted/Comparison.lean`) has four parts: what a player outputs, how that output is read off the result of the player's run, when an output wins against a permutation `f` for a salt (`Wins`), and how many evaluations of `f` checking an output takes (`evaluations`). A *player* is an oracle program ([the model](theorem.md#the-model-of-computation)). It receives the salt and its seed and outputs *records* of the game's kind (`RecursionStatement/Salted/Games.lean`): collision records, a list of hash inputs with statements and proofs, batching records, or matrix records. A record names the strings to be hashed; the check computes the hashes itself. A game has no tree, no extractor and no recursion in it.

Checking an output evaluates the permutation a known number of times. Every game counts the seed's evaluations (`seedEvaluations`: the seed's hash twice and the keyed hash of the input of leanVM's initial value) and then its own records': a Keccak-256 call counts its blocks of 136 bytes, a sponge call counts one, and a verifier run counts leanVM's bound of 12,674 calls and the hashes of the proof's openings. That the check of a player's records makes at most `Records.evaluations` evaluations, the seed's and those of each kind of record, is proved (`RecordsCheckWithinEvaluations`, `RecursionStatement/Salted/Checks.lean`).

`game.Wins f salt output` is the game's check with Keccak-f replaced by `f`: Keccak-256 is the sponge over `f`, and Keccak-f is `f`. At `f = keccakF` these are the games below (`won_keccak`, `Recursion/Bounded/Event.lean`). Three games have this form: `collisionGame`, `batchingGame` and `membershipGame`, the definitions `collisionGameFor` and so on at the salted guest. The proof-challenge game, `proofGame`, is a game over a pair of permutations in the place of Keccak-f's two halves (`PairGame`, [below](#over-a-pair-of-permutations)).

## The four games

A challenge is *bad* when it lets a false claim pass a check. The *share* of bad challenges is the probability that a uniformly random challenge is bad.

| Game | The player outputs | It wins when | Share of bad challenges |
|---|---|---|---|
| Collision (`WinsCollision`) | strings: listed inputs, statements, DA claims, DA roots | two different strings among them and the salt's own string have the same Keccak-256 digest, or one has the zero digest | none |
| Proof challenges (`WinsProof`; over a pair, `WinsProofAt`) | a list of hash inputs, and statements with proofs | the list has no collision under $H_\sigma$, the verifier accepts a proof with the hash answering only listed inputs, and a group of its challenges is bad or an unsupported codeword passes the queries of a completely listed level ([below](#proof-challenges)) | $2^{-128}$ (`proofError`) |
| Batching (`WinsBatching`) | at most 16 children of the bytecode's shape and batching hints of $\log_2 \lvert\text{bytecode}\rvert$ rounds | the challenge that combines the children's claims, or a round of the sumcheck after it, is bad | $17 \cdot 2^{-191}$ (`batchingError`) |
| Membership (`WinsMembership`) | a DA root and a matrix | the matrix opens the claim derived from the root, and a row is not a codeword | at most $(2^{14} - 1) \cdot 2^{-192}$ (`membershipError`) |

### Collision

The strings are keyed under the seed: a listed input $x$ as $\sigma \mathbin{\Vert} 0^{240} \mathbin{\Vert} x$, a statement as its digest's preimage and its two keyed claim lists, a DA claim keyed, and a DA root as the keyed claim the outer verifier derives from it. Every string but the salt's own starts with the seed. A collision breaks the binding of a Merkle root, a statement digest or a DA digest. The zero digest means "no DA claim" to the guest.

### Proof challenges

leanVM's verifier draws its challenges from the Keccak-f sponge over the transcript: for the sumchecks, for folding the committed data, for checking it outside the evaluation domain, and for choosing which columns to open. The definitions:

- A *group* is the run of challenges between two prover moves; its *boundary* is the history before it.
- A history is *doomed* when no candidate for the committed data satisfies the claims made so far. This is the state function of leanVM's round-by-round soundness proof.
- A history is read through the list: a committed word is known on its *listed* columns, those whose openings the list explains.
- A group's challenges are *bad* on its boundary when some reachable reading of the boundary with fewer listed columns is doomed before them and not after them (`BadChallenges`, `RecursionStatement/BadChallenges.lean`). In words: the challenges rescue a claim that could no longer be satisfied.
- A codeword the later rounds determine is *unsupported* when its encoding agrees with the folded word on fewer listed columns than the level's threshold, or fails the running claim. In words: what the list shows of the commitment does not back it.

The player wins when, on an accepted proof, a group without an opening has bad challenges (`BadGroup`), or an unsupported codeword passes the queries of a level whose committed word the list holds completely (`QueryPassComplete`). The same event at an incompletely listed word is a failure of awareness, not a win.

The share is proved for the verifier with a second public input. At every reachable boundary, after the discount of the proof of work before the group, at most $2^{-128}$ of the challenges are bad (`secondDigestBadChallengesDensity`), and at most $2^{-128}$ of the queries let an unsupported codeword pass (`queryPassDensityAtLevel`, `queryPassDensityAtLast`). These rest on leanVM's round-by-round soundness analysis, which contains its analysis of WHIR, of the sumchecks and of proof of work.

#### Over a pair of permutations

leanVM proves Keccak-f inside its proofs, in two segments of twelve rounds, and commits to the state between them. So whether a history is doomed depends on the two segments, evaluated on committed rows. The game is therefore a game over a pair $T = (U, V)$ of permutations of the Keccak state (`PairGame`, `PermutationPair`; `proofGameFor`, `WinsProofAt`, `SaltedProofEscape`, `RecursionStatement/Salted/Halves.lean`, `RecursionStatement/SplitSalted.lean`). A `PairGame` has the parts of a `Game` with a pair in the place of `f`. In the proof-challenge game, Keccak-256 and the challenges run over $V \circ U$, and doom is the verifier's doom with $U$ and $V$ in the place of the segments (`Seg.seededAt₂`). At Keccak-f's halves (`keccakHalves`: $U$ is its first twelve rounds and $V$ its last twelve, each a permutation of the state, and $V \circ U$ is Keccak-f, `keccakHalvesPerm`) this is the game above (`winsProofAt_of_winsProof`, `Recursion/Bounded/HalvesEvent.lean`).

A player of this game may ask for $V \circ U$ forwards or backwards at `c` steps, as in the other games, and for $U$ or $V$ alone, forwards or backwards, at $\lfloor (c + 1)/2 \rfloor$ steps (`PairQuery`, `pairAnswer`, `pairPrice`). The share of bad challenges is $2^{-128}$ at every two functions in the place of the segments (`segmentDoomSparse₂`), and doom reads them at no more than $2^{37}$ states fixed before a group's challenges, also over the readings with fewer listed columns (`segmentDoomReadsKeys₂`, `segmentKeys_mono`).

The set of bad challenges is fixed before the challenges are drawn. On any larger list without a collision, a bad group stays a bad group, and a passing query over a complete word stays one or becomes a bad group (`secondDigestBadGroupOnLargerList`, `secondDigestQueryPassOnLargerList`).

### Batching

A node verifies up to 16 child proofs. Each child leaves claims about the bytecode, read as a polynomial. The node folds them with a random linear combination, then a sumcheck reduces the combination to one evaluation. The batching transcript starts at the batching's seed call under $\sigma$ and absorbs the children's statement digests and claims before the first challenge. A challenge is bad when a false child claim survives the combination, or when a wrong round polynomial agrees with the true one at the challenge (`BatchBadFrom`, leanVM's `BatchBad`). The share is leanVM's theorem on its batching.

### Membership

The outer verifier accepts a DA root $R$ by squeezing a challenge $z$ from the seed and $R$. A matrix of 1 to 1024 rows of $2^{15}$ symbols *opens* the claim $(R, z)$ when its Merkle root under $H_\sigma$ is $R$ and each row has inner product zero with the dual codeword at $z$ (`OpensUnder`). For a row that is not a codeword of leanDA's Reed–Solomon code, this inner product is a nonzero polynomial in $z$ of degree below $2^{14}$, which gives leanDA's count of bad challenges.

## The bound against a random permutation

The proof bounds each game against a uniformly random permutation, or pair of permutations, for an adversary with stored data. For the collision, batching and membership games these bounds are stated for the *local games* (`LocalGame`, `RecursionStatement/Salted/Comparison.lean`): the three games on a player's whole records (`Records`), which have one part for each game. The output of a game is mapped to records with the other parts empty (`GameOnRecords`, `Recursion/Bounded/Average.lean`).

An adversary against a random permutation (`IdealAdversary G queries storedBits`) stores bits computed from the whole permutation before the salt is drawn. After the salt, on those bits, the salt and its seed, it asks queries forwards and backwards and outputs records. On every run, its queries and the evaluations of checking its records are together at most `queries` (`QueryCostThenAtMost`, `RecursionStatement/QueryCost.lean`): a bound on each run's sum, not two bounds over all runs. `localGame.idealAdvantage G queries storedBits` is the best probability over the permutation and the salt that it wins.

Write $e$ for `queries`. For $e \ge 1$ and $(S + 512) \cdot e \le 2^{250}$ (`Recursion/Bounded/IdealBounds.lean`):

| Game | Bound on `idealAdvantage` | Theorem |
|---|---|---|
| Collision | `2 * birthday e + storedData S e` | `idealAdvantage_collision_le` |
| Batching and membership, at their shares $\delta$ | `2 * (e * δ + 7 * birthday e) + storedData S e` | `idealAdvantage_challenge_le` |

For the proof-challenge game the adversary stores $S$ bits computed from the whole pair $(U, V)$ before the salt, and then asks the two halves and their inverses. With its half queries and the cost of checking its output together at most $Q$ on every run, and $k$ the blocks of the salt's string, it wins with probability at most twice the bound from $6 \cdot (S + 512) \cdot (4k + (2^{23} + 2) \cdot Q)$ values of the pair fixed in advance at $Q + 4k$ half queries, and $2 \cdot 2^{-256}$ (`SaltedSplitStoredBound`, `presetProofBound`, `RecursionStatement/SplitSalted.lean`). A challenge is $V(U(x))$, so a trial is counted for each completed forward evaluation, and the main term is $2^{-128}$ for each two half queries. In the work $W$ of the end theorem the game's term is at most $4W \cdot 2^{-128} + 256 \cdot \text{birthday}(W) + 2^{47} \cdot \text{storedData}(S, W) + W \cdot 2^{-190}$ (`halvesTerm_le`, `Recursion/Bounded/HalvesBound.lean`).

`birthday` and `storedData` are defined in [the theorem](theorem.md#the-exact-theorem). The factors 2 and the `storedData` term are the price of the stored bits. [Evidence](evidence.md) has the results these rest on.

## The hypotheses

```lean
def KeccakAsHardAsRandom (c : ℕ) (game : Game) : Prop :=
  ∀ time bits : ℕ, bits ≤ 2 ^ 64 →
    game.advantage c keccakF time bits ≤ 2 * 𝔼[f | game.advantage c f time bits] + 2⁻¹ ^ 200
```

The end theorem takes this property for the collision, batching and membership games (`hCollision`, `hBatching`, `hMembership`), and for the proof-challenge game the same property of a game over a pair, at the same price of a call `c` (`hProof : KeccakHalvesAsHardAsRandom c proofGame`):

```lean
def KeccakHalvesAsHardAsRandom (c : ℕ) (game : PairGame) : Prop :=
  ∀ time bits : ℕ, bits ≤ 2 ^ 64 →
    game.advantage c keccakHalves time bits ≤ 2 * 𝔼[T | game.advantage c T time bits] + 2⁻¹ ^ 200
```

- `game.advantage c f time bits` is the largest probability, over the salt, with which an oracle program of at most `bits` bits wins `game` against `f`, a call at `c` steps (`Game.advantageFor`). The program's output counts only if its run and `c` steps for each evaluation of checking the output together take at most `time` steps (`OracleProgram.checkedOutputFor`).
- `𝔼[f | …]` is the average over all permutations of the 1600-bit state (`permutationAverage`).
- For a game over a pair, `game.advantage c T time bits` is the same against the pair `T`, with half queries (`PairGame.advantageFor`, `OracleProgram.pairOutputFor`), and `𝔼[T | …]` is there the average over all pairs of permutations (`pairAverage`).
- The two sides use the same definition, the same programs, the same time, the same length and the same `c`. The supremum is taken for each permutation separately, so on each side a program may carry data computed from that permutation.
- The factor 2 is there because a fixed permutation can be above the average by chance.
- The cap `bits ≤ 2 ^ 64` is there because of tables. On the machine a literal array costs one step whatever its size, and reading an entry costs one step. So a long program can hold tables, for instance for the 64-bit rotations, that compute Keccak-f in fewer steps than `keccakFProgram`. The cap keeps such tables below $2^{64}$ bits, two exabytes of program.
- The slack $2^{-200}$ is there for times so small that a game is won only by luck of the permutation. At a time at which a program can only output the empty list, the collision game is won exactly when the salt's own string has the zero digest (`WinsCollisionWith`). The advantage is then $X_f \cdot 2^{-256}$, with $X_f$ the number of such salts, and the average is $2^{-256}$. $X_f$ is a small number that varies with $f$: against a random permutation it is three or more with probability about 8%, which the factor 2 does not cover. The slack is far below every term of the bound, and the proof absorbs it ([the exact theorem](theorem.md#the-exact-theorem)).
- The proof applies the hypotheses to the reduction, which has at most `A.bits + extractorBits + 439` bits, below $2^{64}$ for an adversary of at most $2^{63}$ bits ([the theorem](theorem.md#the-range-hypothesis-and-the-length)).
- The proof bounds the average by the ideal advantage of the game's local game at `time / c` queries and `bits + 1` stored bits: the stored bits are the best program for the permutation, whose calls, each at least `c + 1` steps, and the evaluations of checking its output, `c` steps each, are together at most `time / c` on every run (`average_le_idealAdvantage`). For the proof-challenge game the stored bits are the best program for the pair, and its half queries are at most twice that number (`pairAverage_le`, `Recursion/Bounded/Halves.lean`).

What they assume: Keccak-f is not much easier than an average permutation for three games, and its two halves not much easier than an average pair for the proof-challenge game. Read as a statement about all computations, a choice of `c` also assumes that no program of at most $2^{64}$ bits computes Keccak-f on the machine in fewer than `c` steps ([README](../README.md#the-assumptions-about-keccak)). Nothing proves a lower bound on that cost, and `keccakFProgram`'s 13,196 steps are those of one program without tables. The shares of bad challenges, the bounds against a random permutation and the counts of evaluations are proved, not assumed.

The pair is what keeps the hypothesis on the proof-challenge game to this. With one permutation `f` in the hashing and the challenges and the fixed Keccak-f inside doom, the random side would have two unrelated functions where the real side has one, and the hypothesis would also assert that this sharing gives a program no help. Over a pair, both sides have the sharing, and the bound against a random pair is proved with it ([evidence](evidence.md#the-proof-challenge-game-against-a-random-pair)).

## Awareness

Awareness is not a game. It is a condition in the theorem's event (`Aware`, `RecursionStatement/Salted/Event.lean`): at every node of the extracted tree,

- the verifier accepts the node's proof also when the hash answers only listed inputs; and
- at every level at which an unsupported codeword passes the queries, the list holds the level's committed word completely.

The second clause asks more than that the opened paths are listed. With an honest prover that lists only what it opens, the later rounds' codeword has too few listed columns that agree with it, so it is unsupported, and it passes. An honest prover that lists every input it hashes is aware, since every committed word is then complete. A cheating prover need not be: it can hash only part of a Merkle tree, use arbitrary strings for the roots of the parts it did not hash, and list every input it hashed; its committed word is then not complete in the list.

Awareness factors out the non-black-box knowledge assumption (preimage awareness / extractable hashes): any real malicious prover outputs no list, so one assumes an extractor with access to the prover produces an `Aware` list alongside its proof, and the theorem applies to that augmented prover. Against a random permutation, even a malicious prover that lists the keyed inputs it hashed after the salt is aware except with small probability ([evidence](evidence.md#awareness-against-a-random-permutation)).

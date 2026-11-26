# leanVM recursion

[leanVM](https://github.com/leanEthereum/leanVM) is a minimal hash-based zkVM for post-quantum Ethereum. Its main job is aggregation: one proof attests to a batch of signatures, and proofs are verified inside further proofs, so that a single root proof stands for a whole tree. leanVM comes with its own [Lean formalization](https://github.com/leanEthereum/leanVM/tree/main/formal), which proves that one proof is knowledge sound when Keccak is modelled as a random permutation.

This project is a Lean 4 proof of the step from one proof to the tree: soundness of recursive aggregation, with Keccak as the actual function and not a random oracle. It builds on leanVM's formalization and is about leanVM with two changes. One is a published *salt*: a random value that is drawn after the adversary's program is fixed and that enters all hashing. The other is a *node count* in every statement: the number of proofs in the tree below it. A [short report](docs/report.pdf) summarizes the work in the style of a paper.

## The theorem

```lean
/-- Keccak-f is at most twice as easy as the average permutation in `game`, up to `2^-200`,
for programs of the same running time and length of at most `2^64` bits, at `c` steps a call. -/
def KeccakAsHardAsRandom (c : ℕ) (game : Game) : Prop :=
  ∀ time bits : ℕ, bits ≤ 2 ^ 64 →
    game.advantage c keccakF time bits ≤ 2 * 𝔼[f | game.advantage c f time bits] + 2⁻¹ ^ 200

/-- The same for a game over a pair of permutations, in which Keccak-f's two halves are compared
with the average pair. -/
def KeccakHalvesAsHardAsRandom (c : ℕ) (game : PairGame) : Prop :=
  ∀ time bits : ℕ, bits ≤ 2 ^ 64 →
    game.advantage c keccakHalves time bits ≤ 2 * 𝔼[T | game.advantage c T time bits] + 2⁻¹ ^ 200

theorem aggregationSoundness (c : ℕ) (hc : 32 ≤ c)
    (hCollision : KeccakAsHardAsRandom c collisionGame)
    (hProof : KeccakHalvesAsHardAsRandom c proofGame)
    (hBatching : KeccakAsHardAsRandom c batchingGame)
    (hMembership : KeccakAsHardAsRandom c membershipGame)
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : (time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size ≤ 2 ^ 88)
    (hBits : A.bits ≤ 2 ^ 63) :
    Pr[salt | ∃ output ∈ A.output c keccakF salt time,
        RootAccepted salt output ∧ Aware salt output ∧
        output.nodeCount ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted salt output] ≤
      ((time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size) * 2⁻¹ ^ 125
```

In words: a program that is fixed before the salt is drawn cannot, except with small probability, output a root proof that verifies, together with the list of hash inputs its proofs rely on, such that the extractor fails to find a valid signature for every claim of the root.

- **The adversary** `A` is any deterministic program of at most $2^{63}$ bits (covering randomized adversaries up to the bit bound by averaging, and PRG-seeded randomness unconditionally). It receives the salt and runs for at most `time` steps. It may ask for Keccak-f at any state, forwards or backwards. The proof runs it inside a larger program, which has to stay within the $2^{64}$ bits of the hypotheses about Keccak.
- **`c` is the cost of one Keccak-f permutation**, in steps. The adversary is charged `c` steps for each permutation it asks for, so it can afford `time / c` of them. The theorem holds for every `c` from 32 on. Read as a statement about all computations, it assumes that no program of at most $2^{64}$ bits computes Keccak-f on the machine in fewer than `c` steps ([below](#the-property-assumed-of-each-game)). The figures below use `c = 2 ^ 12`.
- **Its output** is a root statement with its node count, a root proof, a list of hash inputs and a data-availability root. The node count is the number of proofs the root declares for its tree, and `proofs` bounds it. `size` bounds the output's size.
- **The extractor** is a fixed program. From the output it computes a tree of proofs with a witness for each.
- **The event** is that the root proof is accepted (`RootAccepted`), the list covers the hash inputs the tree's proofs rely on (`Aware`), and the extracted tree lacks a signature that verifies for some claim of the root, or the data behind its data-availability root (`¬ WitnessesExtracted`).
- **The bound** is a number of Keccak evaluations times $2^{-125}$. The adversary's time counts as `time / c` evaluations. The extractor's steps count the same way: $2^{51}$ for each proof in the tree and $2^{12}$ for each unit of the output's size, divided by `c`. The evaluations of checking a win and the extractor's calls for Keccak-f add $2^{25}$ for each proof and two for each unit of size.
- **The four hypotheses about Keccak** say, one game each, that Keccak-f is no easier to beat than a random permutation. In the proof-challenge game the comparison is between Keccak-f's two halves and two random permutations. They are explained [below](#the-assumptions-about-keccak).
- **The aggregation program** is leanVM's, with the salt. The theorem is about this one program, which is proved correct. It is explained [below](#the-salted-aggregation-program).
- **The range hypothesis** `hWork` keeps the statement to one line. `aggregationSoundnessExact` is the same theorem with every term of the bound written out, for any number of proofs and every `c` from 1 on.

Proved figures at `c = 2 ^ 12`, for an adversary that can afford $2^{60}$ Keccak evaluations (`time = 2 ^ 12 * 2 ^ 60`), from the exact bound:

| Proofs in the tree | About as many signatures | Output size at most | Bound |
|---|---|---|---|
| 40 | 30,000 | $2^{45}$ | $2^{-65}$ |
| 1,300 | 900,000 | $2^{50}$ | $2^{-65}$ |

## Why recursion needs its own theory

Soundness proofs for hash-based proof systems usually model the hash as a random oracle. The extractor, the algorithm that recovers a witness from a convincing prover, reads the log of the prover's oracle queries, because the Merkle trees the prover built are all in that log.

Recursion breaks this. A recursive proof proves the statement "the verifier accepted a child proof", and the verifier inside the proof is a leanVM program that computes Keccak. It has no oracle to call, so the statement is about the actual Keccak function, and there is no query log to read.

So the adversary gives one more output: the list of the hash inputs its proofs rely on. The extractor reads only that list, the proofs and Keccak's values.

A tree of proofs also has to end. In leanVM's statement nothing gets smaller from a proof to the proofs it verifies. A proof that verifies itself would justify a claim without any signature, and only the hash function stands against it, since such a proof would have to contain its own hash. Here every statement carries a node count, and the aggregation program checks that a node's count is one more than the sum of its children's. A count therefore decreases from parent to child, no proof is its own descendant, and a verifier reads the size of the tree off the root.

## Why a salt

For a fixed hash function, no bound of this kind holds for every adversary. A program can have Keccak collisions, or an accepted proof of a false statement, written into it. Such a program exists even if nobody can find it, so a statement about every program is false.

The standard way out is a random value that is drawn after the adversary's program is fixed and that enters the hashing. Stored collisions and stored proofs were computed for other inputs and are then of no use. This project makes that change to leanVM:

- A uniformly random 256-bit *salt* is published once.
- A *seed* is derived from it: the Keccak-256 digest of the salt, leanVM's version tag and the aggregation program's bytecode.
- The seed is put in front of every hash input that the adversary can choose (Merkle leaves and nodes, data-availability cells, statement digests) and starts every Fiat–Shamir transcript.
- The seed is also a second public input of every proof, so that every proof in a tree is checked under the published seed.

What this model means:

- The running time in the bound counts all work done by anyone after the salt was published.
- Work done before the salt is not counted as time. Its results can only help through what the adversary's program carries with it, so they are counted by the program's length: the exact bound has a term proportional to that length, which is negligible for any program that could be stored.
- A program built for the published salt is not ruled out. Building it is work after the salt, and it counts as running time.
- The guarantee is over the draw of the salt. It cannot be checked for one particular salt.
- The salt has to be generated so that nobody can know or influence it beforehand.

[The salted leanVM](docs/protocol.md) has the exact definitions.

## The assumptions about Keccak

The theorem is about the actual Keccak function, so it has to assume something about Keccak. It assumes one property four times: in each of four *games*, Keccak-f is about as hard to beat as a random permutation. In one of the four, Keccak-f is also evaluated inside the proofs, and there the comparison is between its two halves and two random permutations. This section says what a game is, what the four games are, what the property says, and what is proved and not assumed.

### What a game is

A game is a task about hashing. A program receives the salt, runs for some time and outputs data, and a fixed check decides whether the output wins. The check hashes parts of the output with the salted hash, so it evaluates Keccak-f. To compare Keccak-f with other permutations, a game states its check for any permutation `f` of Keccak's 1600-bit state in the place of Keccak-f:

```lean
structure Game where
  /-- What a player outputs. -/
  Output : Type
  /-- How an output is read off the result of the player's run on the machine. -/
  [decoding : MachineDecoding Output]
  /-- The output wins against the function `f` of the Keccak state for the salt. -/
  Wins : Permutation → Salt → Output → Prop
  /-- The evaluations of the permutation that checking the output takes. -/
  evaluations : Output → ℕ
```

`Wins f salt output` is the check with `f` in the place of Keccak-f, and `evaluations output` is the number of times the check evaluates `f`. Three of the four games have this form. The proof-challenge game is a game over a pair (`PairGame`), which has the same parts with a pair of permutations (`PermutationPair`) in the place of `f`.

### The four games

The first game is about collisions. The other three are about Fiat–Shamir challenges. leanVM's verifier does not draw its challenges at random: it computes each one by hashing the transcript up to that point. Call a challenge *bad* when it lets a false claim pass a check. The soundness analysis of the protocol shows that bad challenges are a small share of all challenges, so a prover whose challenges are random meets one with small probability. A prover whose challenges are hashed can try many transcripts, and the question is whether it finds one with a bad challenge faster than by trying. Each of the three games asks a program to output such a "bad" transcript.

**The collision game** (`collisionGame`). The program outputs salted hash inputs of the kinds that occur in a tree: the inputs of Merkle leaves and nodes, statements, and data-availability claims and roots. It wins when two different inputs have the same Keccak-256 digest, or when one has the all-zero digest, which the aggregation program reads as "no data-availability claim". Every Merkle root and every statement digest in a tree binds its data only as long as no such pair is found.

**The proof-challenge game** (`proofGame`). The program outputs statements with proofs. It also outputs a list of hash inputs: the Merkle leaves and nodes behind the roots in its proofs. It wins when the verifier accepts one of the proofs and a group of that proof's challenges is bad. Whether a challenge is bad depends on the data the prover committed to before it, and a Merkle root alone does not show that data. So the check reads the committed data off this list of hash inputs, and it counts a win only when the list has no collision and contains every hash input the verifier relied on. The positions at which the verifier opens a commitment are challenges too, and they are bad when a codeword that the listed data does not support passes the checks at them. At most a $2^{-128}$ share of a group's challenges are bad.

This game differs from the other three in one respect. leanVM proves Keccak evaluations inside its proofs: an execution that hashes contains, for each evaluation of Keccak-f, the input, the output and the state after the first 12 of the 24 rounds, and the proof shows that each half was computed correctly. Whether a challenge is bad therefore depends on the two halves of Keccak-f. So this game is stated for a pair of permutations `(U, V)` in the place of the two halves: the hashing and the challenges use `V ∘ U`, and the definition of a bad challenge uses `U` and `V`.

**The batching game** (`batchingGame`). A node of the tree verifies up to 16 child proofs. Each child leaves a claim about the aggregation program's bytecode. The node combines these claims into one with a hashed challenge and then runs a sumcheck with further hashed challenges. The program outputs the children and the sumcheck's messages. It wins when one of these challenges is bad: a false child claim survives the combination, or a wrong sumcheck message passes its round. At most a $17 \cdot 2^{-191}$ share of the challenges are bad.

**The membership game** (`membershipGame`). The root proof carries a data-availability root, the Merkle root of a matrix whose rows are meant to be Reed–Solomon codewords. The verifier tests the rows at a challenge that is hashed from the root. The program outputs a root and a matrix. It wins when the matrix has that root and passes the test at the challenge although one of its rows is not a codeword. At most a $(2^{14}-1) \cdot 2^{-192}$ share of the challenges are bad.

[The games](docs/games.md) has the exact definitions.

### The property assumed of each game

```lean
def KeccakAsHardAsRandom (c : ℕ) (game : Game) : Prop :=
  ∀ time bits : ℕ, bits ≤ 2 ^ 64 →
    game.advantage c keccakF time bits ≤ 2 * 𝔼[f | game.advantage c f time bits] + 2⁻¹ ^ 200
```

The theorem assumes `KeccakAsHardAsRandom c game` for the collision, batching and membership games. Its parts are:

- **The programs** (`OracleProgram`) are programs of leanVM's cost machine, the machine on which leanVM measures the running time of its own extractor, with one more operation: a program may ask for a permutation `f` at any state, forwards or backwards, and is charged `c` steps for the answer.
- **The advantage** `game.advantage c f time bits` is the largest probability, over the salt, with which a program of at most `bits` bits wins `game` within `time` steps. Here `f` answers the program's calls and `f` is the permutation in the game's check. The evaluations of the check are charged to the program at `c` steps each, so an output that is expensive to check uses up the program's time.
- **The average** `𝔼[f | …]` is over all permutations of the 1600-bit state.
- **The cap** `bits ≤ 2 ^ 64`. On the machine, a table written into a program costs one step to look up, whatever its size, so a very long program can hold tables that make Keccak-f cheaper to compute. The property is therefore stated only for programs of at most $2^{64}$ bits, which is two exabytes.
- **The slack** `2⁻¹ ^ 200` covers running times so small that a game is won only by luck of the permutation, where a factor 2 is not enough ([the games](docs/games.md#the-hypotheses)). It is far below every term of the bound.

For a game over a pair the same property is stated with pairs in the place of permutations, and the theorem assumes it for the proof-challenge game, `KeccakHalvesAsHardAsRandom c proofGame`:

```lean
def KeccakHalvesAsHardAsRandom (c : ℕ) (game : PairGame) : Prop :=
  ∀ time bits : ℕ, bits ≤ 2 ^ 64 →
    game.advantage c keccakHalves time bits ≤ 2 * 𝔼[T | game.advantage c T time bits] + 2⁻¹ ^ 200
```

`keccakHalves` is the pair of Keccak-f's two halves, `game.advantage c T` is the advantage in the game against a pair `T`, and `𝔼[T | …]` is here the average over all pairs of permutations. A program in a game over a pair may ask for `V ∘ U` at `c` steps, as in the other games, and also for `U` or `V` alone at half that price. An honest prover needs the halves, because it has to write the state between them into its execution.

The left side is the advantage against Keccak-f, and the right side is twice the average advantage against a random permutation plus the slack. So the property says: with the same running time and the same program length, the best program against Keccak-f wins the game at most twice as often as the best program against a random permutation does on average, up to the slack. On the right side the best program is chosen for each permutation separately, so it may be written with full knowledge of that permutation. This makes the right side larger and the assumption weaker. The factor 2 leaves room for a fixed permutation being slightly easier than the average by chance.

This is the belief behind every use of Fiat–Shamir with a concrete hash function, that the function has no structure a prover can use, written out as four statements about four fixed tasks. The collision, batching and membership games have efficiently checkable winning conditions, so each is falsifiable: any program (within the $2^{64}$-bit cap) that wins more often than twice the proved bound for random permutations plus the slack refutes it. The proof-challenge game is correlation intractability for leanVM's round-by-round bad-challenge relation. As stated, its winning condition existentially quantifies over sub-readings of the committed words to keep the statement independent of the extractor. The proof only needs a small explicit family of readings determined by the extractor's backward pass, and doom is decidable by Reed–Solomon list decoding; restricting the game to those explicit readings would make it polynomial-time checkable (falsifiable in principle), though not concretely cheap to run, since leanVM's list decoder is proved at up to about $2^{82}$ steps.

Both sides charge `c` steps for a permutation. A program against Keccak-f can also compute the permutation itself and not ask for it. If that took fewer than `c` steps, such a program would get more evaluations out of its time than any program against a random permutation, and the property would fail for this reason alone. Read as a statement about all computations, the theorem at a price `c` therefore assumes that no program of at most $2^{64}$ bits computes Keccak-f on the machine in fewer than `c` steps. Nothing proves a lower bound on that cost. One program without tables, `keccakFProgram`, is proved to compute Keccak-f within 13,196 steps. A program with tables can take fewer. So a price `c` below 13,196 does not make the assumption hold by itself.

### What is proved and not assumed

- **Bad challenges are rare.** The shares of bad challenges given with the games are theorems. The share in the proof-challenge game is leanVM's round-by-round soundness analysis, which contains its analysis of WHIR, of the sumchecks and of proof of work. The shares in the batching and membership games are leanVM's theorem on its batching and leanDA's count of bad challenges.
- **The games are hard against a random permutation.** How often a program can win each game against a random permutation, or against a random pair in the proof-challenge game, is proved, also for programs that carry data computed from the whole permutation in advance. These proofs are part of the proof of the theorem, and they turn the right side of the property into a number.

What remains assumed is the comparison alone: that Keccak-f is not much easier than an average permutation in three games, and its two halves not much easier than an average pair in the fourth.

### Diagonalization attacks

The pair in the proof-challenge game is there for one reason. The definition of a bad challenge evaluates Keccak-f, and the challenges are computed with Keccak-f. If the comparison replaced Keccak-f by a random permutation in the hashing only, the random side would have two unrelated functions in these two places, and the hypothesis would also assume, without saying so, that it gives a program no help that they are one function. With a pair, the random side has the same sharing as the real one: the permutations inside the definition of a bad challenge are the ones that compute the challenges. The bound against a random pair is proved with this sharing in place.

This is where the known attacks on Fiat–Shamir with a concrete hash function would show. In a *diagonalization* attack the statement that is proved computes its own challenge, so the prover can prepare a false claim that passes at exactly this challenge ([KRS25](https://eprint.iacr.org/2025/118), [Fen26](https://eprint.iacr.org/2026/1838)). Such an attack on leanVM would be a program that wins the proof-challenge game against Keccak-f's halves much more often than any program wins it against a random pair. The hypothesis about this game says that there is none. The two published attacks do not carry over as they are, for reasons that the proof against a random pair uses:

- **[KRS25] needs computation that is not committed.** Its circuit takes the committed data and computes the commitment and from it the challenge, and this computation is not itself committed. leanVM commits to the whole execution before the challenges that check it. Every challenge is hashed from the roots of all earlier commitments, and the definition of a bad challenge reads Keccak-f only at states computed from the data committed before the challenge. An execution that computes its own challenge would therefore have to contain the hash of its own Merkle root, a cycle in the hash. Both are proved, for leanVM's verifier and for the salted verifier with a second public input ([evidence](docs/evidence.md#the-proof-challenge-game-against-a-random-pair)).
- **[Fen26] needs a statement that the adversary generates with a program**, with the transcript prepared before the statement is bound. Here the program is fixed: it is the aggregation program, and its bytecode enters the seed that starts every transcript.

So the sharing of one function between the challenges and the definition of a bad challenge is not what is assumed harmless: against a random pair it is proved harmless. What the hypothesis assumes is that Keccak-f's two halves have no structure that a prover can use and that two random permutations lack.

## Awareness

The extractor learns what a Merkle root commits to only from the adversary's list. `Aware` is the condition that the list is sufficient: at every proof of the tree, every hash input the verifier relies on when it accepts is in the list, and at every level where an unsupported codeword passes the queries, the list holds the committed word completely.

A real malicious prover outputs only a root statement and proof and has no reason to hand over this list. Putting `Aware` on the left-hand side of the theorem factors out the unavoidable non-black-box knowledge assumption for succinct arguments (preimage awareness / extractable hashes): assume that for any prover producing an accepting root proof, an efficient extractor with access to the prover produces the same proof together with an `Aware` list of the hash inputs its tree relies on. The theorem applies directly to that augmented prover and proves the rest of recursive extraction and soundness with no further knowledge assumptions.

For a random permutation, a prover that lists the hash inputs it asked for after the salt was drawn is aware, except with small probability. That is proved in Lean, also for provers with stored data ([evidence](docs/evidence.md)).

## Reading the bound

The bound counts Keccak evaluations. The line to compare with is `(time / c) * 2⁻¹ ^ 128`: what `time / c` attempts with random challenges achieve against a single proof. The theorem's bound differs from it in three ways.

- **Three bits on the adversary's evaluations.** One bit is the factor 2 of the hypotheses. One bit is the price of allowing data computed in advance. Up to one bit comes from how the proof runs the adversary inside a larger program that passes on each of its calls at 17 steps; this last part shrinks as `c` grows and is slack of the proof, not of the protocol. The one-line theorem therefore states $2^{-125}$, for every `c` from 32 on. The exact bound gives about $2^{-126}$ for each evaluation at `c = 2 ^ 12`, which the figures use.
- **The extractor's steps, divided by `c`.** The extractor's work is part of the program that plays the games, so it counts like the adversary's. Extracting one proof costs at most $2^{51}$ steps, and reading the witness out of the extracted execution at most $2^{51}$. At `c = 2 ^ 12` that is the weight of about $2^{40}$ evaluations a proof.
- **The reduction's own evaluations, in full.** Checking that the extracted data wins a game hashes it, and the extractor asks for Keccak-f where it hashes the adversary's list and the root statement. Each such evaluation counts in full: about $2^{25}$ for each proof and three for each unit of size.

[A toy version of the proof](docs/toy.md) shows on one Merkle tree how an adversary's success becomes a game's advantage, and why the extractor's steps count.

## The extractor

leanVM's own extractor finds the committed data by list decoding, which is proved to cost up to about $2^{82}$ steps for one proof. Since the extractor's running time is in the bound, this project uses a different one. The later rounds of a proof determine which codeword the prover means, so the extractor walks the rounds backwards, keeps the positions where the committed word agrees, and recovers the data by erasure decoding.

- It is proved correct for one proof: if the verifier accepts and the extractor finds no valid execution, then a hash input is missing from the list, two listed inputs collide, or a group of challenges is bad.
- It is a program of leanVM's cost machine with a proved running time: at most $2^{51}$ steps for one proof, most of it in the verifier's phases before the opening, the backward pass and the run of the extracted execution.
- It asks for Keccak-f where it hashes the adversary's list and the root statement, as the adversary does, and finds a listed input by its digest in an index that it builds with one sort.
- Every execution it returns has at most $2^{30}$ steps.
- Over a tree it walks at most `proofs` nodes and then stops, so it costs at most `proofs` times one node. If every node it meets is as its parent declared, the tree has no more nodes than the root's count.

[The extractor](docs/extractor.md) has the algorithm, the statement and the prices of its parts.

## The salted aggregation program

The *guest* is leanVM's aggregation program with the salted hashing, the second public input, the node count and a cap below $2^{20}$ on a node's signature claims. It is proved correct:

- **It is knowledge sound**: from every valid execution, its decoder reads a witness that explains the public input.
- **Its decoder is fast**: on a valid execution of at most $2^{30}$ steps, which is the most an extracted execution has, it runs within $2^{51}$ steps.
- **Its statements are bounded**: a decoded statement has at most $2^{20}$ signature claims.
- **Its batching hints are bounded**: at most $\log_2$ of the bytecode's length in rounds.
- **Its decoder program is bounded**: at most $2^{26}$ bits.

The guest lives on the branch [`zks/salted`](https://github.com/mitschabaude-bot/leanVM/tree/zks/salted) of a fork of leanVM, in Rust and in Lean:

- It runs: a salted tree of proofs proves and verifies.
- The Lean definitions agree with the Rust code on differential tests of the verifier, the encodings, the hashes and real aggregations.
- It costs about 11% more proving steps in recursion than the deployed guest.
- Its correctness, the five points above, is proved on that branch, in the style of leanVM's proof for the deployed guest. This repository imports that proof, so the theorem has no hypothesis about the guest.

## What is not claimed

- A bound for an adversary that knows or influences the salt before it is published.
- A proof that the Lean model agrees with leanVM's Rust code. For the salted guest the agreement is tested.
- Completeness, that honest proofs are accepted.
- Adversaries that are not aware, and adversaries of more than $2^{63}$ bits.
- A lower bound on what Keccak-f costs to compute on the machine, with or without tables.
- Anything about the signature schemes themselves: the conclusion is that a signature verifies.
- That a data-availability root has only one matrix. The theorem gives a matrix of codewords under the root.

## What is trusted

- **Lean's kernel and its three standard axioms.** There is no `sorry` and no `native_decide`, and the end files check the axioms of every end theorem.
- **leanVM's formalization as the model** of the verifier, the aggregation program's relation and data availability. This repository builds leanVM's proofs from a pinned [fork branch](https://github.com/mitschabaude-bot/leanVM/tree/zks/salted), which adds the salted guest and its proofs to leanVM's formalization and otherwise differs from it in [six small ways](https://github.com/mitschabaude-bot/leanVM/compare/e4dcb8d54...zks/salted).
- **The definitions the theorem is about**: the salted hashing, the verifier with a second public input and the salted guest, on the fork branch; programs that may ask for the permutation, the four games, the properties `KeccakAsHardAsRandom` and `KeccakHalvesAsHardAsRandom` and the event, in this repository.

## Reading the code

Statements and proofs are kept apart, as in leanVM's formalization. `RecursionStatement/` contains definitions and statements and reads top-down. `Recursion/` contains the proofs. `Recursion/Theorems.lean` and `Recursion/IdealTheorems.lean` list the end theorems and check their axioms.

| Where | What |
|---|---|
| `Recursion/AggregationSoundness.lean` | The theorem shown above, its exact form and the figures. |
| `RecursionStatement/AggregationSoundness.lean` | The names the theorem shows, at the salted guest, `KeccakAsHardAsRandom` and `KeccakHalvesAsHardAsRandom`. |
| `RecursionStatement/Salted/OracleProgram.lean`, `Comparison.lean`, `Halves.lean`, `RecursionStatement/Seg/Test.lean` | Programs that may ask for the permutation, what a game is, the collision, batching and membership games and the advantage; the proof-challenge game over a pair of permutations, and Keccak-f's two halves as a pair (`keccakHalves`). |
| `RecursionStatement/Salted/Games.lean` | The games' checks. |
| `RecursionStatement/Salted/Event.lean` | The adversary's output, the extracted tree and the event. |
| `RecursionStatement/Salted/TreeProgram.lean`, `Recursion/GuestCorrect.lean` | What a correct guest is, the salted guest's correctness and the tree extractor's running time. |
| `RecursionStatement/Salted/Tree.lean` | The tree. |
| `RecursionStatement/SecondDigest/` | The verifier with a second public input as the extractor sees it. |
| The fork's `LeanVM/Salted/`, `LeanVM/SecondDigest/`, `LeanVM/SaltedGuest/` | The salted hashing, the node relation, the verifier with a second public input, the salted guest and its proofs. |
| `RecursionStatement/Extractor.lean`, `Erasure.lean`, `ErasureDecoder.lean`, `ErasureCost.lean` | The extractor, its statement about one proof, its decoder and its prices. |
| `RecursionStatement/Salted/Ideal.lean`, `Preset.lean`, `Advice.lean`, `Awareness.lean`, `RecursionStatement/SplitSalted.lean` | The games and awareness against a random permutation, and the proof-challenge game against a random pair. |
| `docs/` | The pages linked above, and the report. |
| `notes/` | Research and design notes written by LLM agents during the work. They are not maintained with the code. |

[Reading the code](docs/code.md) has the full tables.

## Building

leanVM's proofs need a lot of memory, so the build goes through leanVM's own build script, which admits modules by the memory they need, here under a 12 GB cap. A first build takes several hours.

```sh
lake exe cache get
systemd-run --user --scope -p MemoryMax=12G -- python3 -I .lake/packages/lean-vm/formal/lake-build.py . --no-scope --mem 10
```

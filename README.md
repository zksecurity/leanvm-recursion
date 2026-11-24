# leanVM recursion

[leanVM](https://github.com/leanEthereum/leanVM) is a minimal hash-based zkVM for post-quantum Ethereum. Its main job is aggregation: one proof attests to a batch of signatures, and proofs are verified inside further proofs, so that a single root proof stands for a whole tree. leanVM comes with its own [Lean formalization](https://github.com/leanEthereum/leanVM/tree/main/formal), which proves that one proof is knowledge sound when Keccak is modelled as a random permutation.

This project is a Lean 4 proof of the step from one proof to the tree: soundness of recursive aggregation, with Keccak as the actual function and not a random oracle. It builds on leanVM's formalization and is about leanVM with one change, a published *salt*: a random value that is drawn after the adversary's program is fixed and that enters all hashing. A [short report](docs/report.pdf) summarizes the work in the style of a paper.

## The theorem

```lean
/-- Keccak-f is at most twice as easy as the average permutation in `game`,
for programs of the same running time and length, at `c` steps a call. -/
def KeccakAsHardAsRandom (c : ℕ) (game : Game) : Prop :=
  ∀ time bits : ℕ,
    game.advantage c keccakF time bits ≤ 2 * 𝔼[f | game.advantage c f time bits]

theorem aggregationSoundness (c : ℕ) (hc : 16 ≤ c)
    (hCollision : KeccakAsHardAsRandom c collisionGame)
    (hProof : KeccakAsHardAsRandom c proofChallengeGame)
    (hBatching : KeccakAsHardAsRandom c batchingGame)
    (hMembership : KeccakAsHardAsRandom c membershipGame)
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : (time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size ≤ 2 ^ 100)
    (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.output c keccakF salt time,
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted salt output] ≤
      ((time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size) * 2⁻¹ ^ 124
```

In words: a program that is fixed before the salt is drawn cannot, except with small probability, output a root proof that verifies, together with the list of hash inputs its proofs rely on, such that the extractor fails to find a valid signature for every claim of the root.

- **The adversary** `A` is any program of at most $2^{100}$ bits. It receives the salt and runs for at most `time` steps. It may ask for Keccak-f at any state, forwards or backwards.
- **`c` is the cost of one Keccak-f permutation**, in steps. The adversary is charged `c` steps for each permutation it asks for, so it can afford `time / c` of them. The theorem holds for every `c` from 16 on; the choice of `c` is discussed [below](#the-price-of-a-call).
- **Its output** is a root statement, a root proof, a list of hash inputs and a data-availability root. `size` bounds the output's size.
- **The extractor** is a fixed program. From the output it computes a tree of proofs with a witness for each. `proofs` bounds the number of proofs in that tree.
- **The event** is that the root proof is accepted (`RootAccepted`), the list covers the hash inputs the tree's proofs rely on (`Aware`), and the extracted tree lacks a signature that verifies for some claim of the root, or the data behind its data-availability root (`¬ WitnessesExtracted`).
- **The bound** is a number of Keccak evaluations times $2^{-124}$. The adversary's time counts as `time / c` evaluations. The extractor's steps count the same way: about $2^{51}$ steps for each proof in the tree and $2^{12}$ for each unit of the output's size, divided by `c`. The evaluations of checking a win count in full: about $2^{25}$ for each proof and two for each unit of size.
- **The four hypotheses about Keccak** say, one game each, that Keccak-f is no easier to beat than a random permutation. They are explained [below](#the-hypotheses-about-keccak).
- **The aggregation program** is leanVM's, with the salt. The theorem is about this one program, which is proved correct. It is explained [below](#the-salted-aggregation-program).
- **The two range hypotheses** keep the statement to one line. `aggregationSoundnessExact` is the same theorem with every term of the bound written out, for any number of proofs and every `c` from 1 on.

Proved figures at `c = 2 ^ 12`, for an adversary that can afford $2^{60}$ Keccak evaluations (`time = 2 ^ 12 * 2 ^ 60`):

| Proofs in the tree | About as many signatures | Output size at most | Bound |
|---|---|---|---|
| 40 | 30,000 | $2^{45}$ | $2^{-63}$ |
| 273 | | $2^{48}$ | $2^{-63}$ |
| 1,300 | 900,000 | $2^{50}$ | $2^{-63}$ |

## Why recursion needs its own theory

Soundness proofs for hash-based proof systems usually model the hash as a random oracle. The extractor, the algorithm that recovers a witness from a convincing prover, reads the log of the prover's oracle queries, because the Merkle trees the prover built are all in that log.

Recursion breaks this. A recursive proof proves the statement "the verifier accepted a child proof", and the verifier inside the proof is a leanVM program that computes Keccak. It has no oracle to call, so the statement is about the actual Keccak function, and there is no query log to read.

So the adversary gives one more output: the list of the hash inputs its proofs rely on. The extractor reads only that list, the proofs and Keccak's values.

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

## The hypotheses about Keccak

The theorem has four hypotheses about Keccak, one for each of four games. Each is the same property, `KeccakAsHardAsRandom`, of a different game.

### Games

A *game* is a task about the salted hash. A program receives the salt and outputs some data, and a fixed check decides whether it won. No game mentions a tree, an extractor or recursion.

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

The four games are four definitions of this type:

| Game | The program wins when it outputs |
|---|---|
| `collisionGame` | two different salted hash inputs with the same digest |
| `proofChallengeGame` | a proof in which some group of Fiat–Shamir challenges is bad for the data committed before it |
| `batchingGame` | child claims for which the challenge that combines them is bad |
| `membershipGame` | a data matrix that passes the data-availability test at the challenge derived from its root, with a row that is not a codeword |

A challenge is *bad* when it lets a false claim pass a check.

### The property

The property is stated in a model where the permutation is something a program asks for:

- An `OracleProgram` is a program of leanVM's cost machine that may ask for a permutation `f` at any state, forwards or backwards. Each call costs `c` steps.
- `game.advantage c f time bits` is the largest probability, over the salt, with which a program of at most `bits` bits wins `game` within `time` steps when the permutation is `f`. The evaluations needed to check the win count as calls, at `c` steps each.
- `𝔼[f | …]` is the average over all permutations of Keccak's 1600-bit state.

So `KeccakAsHardAsRandom c game` says: the best program against Keccak-f wins `game` at most twice as often as the best program against a random permutation does on average. Both sides use the same definition, the same running time, the same program length and the same price of a call.

### The price of a call

`c` is the cost of one Keccak-f permutation, in steps of the machine. A program that asks for the permutation at a state is charged `c` steps for the answer, so a program of `time` steps gets at most `time / c` permutations.

- Against a random permutation a program can only ask, so `c` is what every evaluation costs it.
- Against Keccak-f a program can also compute the permutation itself, without asking. If that took fewer than `c` steps, such a program would get more evaluations for its time than its counterpart against a random permutation, and the property would fail for that reason alone. So a choice of `c` asserts that Keccak-f is not computed on the machine in fewer than `c` steps.
- The theorem holds for every `c` and assumes nothing about what Keccak-f costs. That is left to the reader's choice of `c`.
- What is proved is a ceiling. A program written for this purpose computes Keccak-f on the machine within 13,196 steps (`keccakFProgram_price`, `Recursion/KeccakPrice/`), so a `c` above that is wrong. The machine charges an operation by the 64-bit words it reads or writes, so packing the state into large numbers does not make the operations cheaper. Keccak-f has 24 rounds of about 200 word operations, and this program spends about 2.75 steps on each.
- The figures use `c = 2 ^ 12`, about a third of that ceiling.

### What is assumed and what is not

- **Not assumed: that bad challenges are rare.** At most a $2^{-128}$ share of the challenges in a proof are bad, and at most $17 \cdot 2^{-191}$ and $(2^{14}-1) \cdot 2^{-192}$ in the other two games. These are theorems. The first is leanVM's round-by-round soundness analysis, which contains its analysis of WHIR, of the sumchecks and of proof of work.
- **Not assumed: any bound against a random permutation.** How well a program can do against a random permutation is proved, also for programs that carry data computed from the whole permutation in advance. These proofs are part of the proof of the theorem.
- **Assumed: Keccak-f is not much easier than an average permutation** for these four games. The factor 2 is there because a fixed permutation can be slightly above the average by chance.
- **Assumed with the choice of `c`: that Keccak-f costs at least `c` steps**, as above.

One point deserves care, and it is visible in the definition of `proofChallengeGame`. leanVM proves Keccak evaluations inside its own proofs, so the definition of a bad challenge itself evaluates Keccak-f. That definition is the same fixed one on both sides of the comparison: the permutation `f` replaces Keccak-f in the hashing and in the challenges, not there. So the hypothesis about this game also asserts that the Keccak-f inside the definition of a bad challenge gives a program no help against the Keccak-f that computes the challenges. A random permutation has no relation to it, which is why the bounds against a random permutation do not see this point.

[The games](docs/games.md) describes each game in detail.

## Awareness

The extractor learns what a Merkle root commits to only from the adversary's list. `Aware` is the condition that the list is sufficient: at every proof of the tree, every hash input the verifier relies on when it accepts is in the list, and the list holds enough of each committed word.

Awareness is an assumption about provers, not about Keccak: a prover knows what it hashed and can write it down. No experiment can refute it, since any adversary can break it on purpose by listing nothing. The theorem therefore bounds the event for adversaries that are aware.

For a random permutation, a prover that lists the hash inputs it asked for after the salt was drawn is aware, except with small probability. That is proved in Lean, also for provers with stored data ([evidence](docs/evidence.md)).

## Reading the bound

The bound counts Keccak evaluations. The line to compare with is `(time / c) * 2⁻¹ ^ 128`: what `time / c` attempts with random challenges achieve against a single proof. The theorem's bound differs from it in three ways.

- **Four bits on the adversary's evaluations.** One bit is the factor 2 of the hypotheses. One bit is the price of allowing data computed in advance. One bit comes from counting a program's calls and the checking of its win separately. Up to one bit comes from how the proof runs the adversary inside a larger program that passes on each of its calls at 17 steps; this last part shrinks as `c` grows. The last two are slack of the proof and not of the protocol.
- **The extractor's steps, divided by `c`.** The extractor's work is part of the program that plays the games, so it counts like the adversary's. Extracting one proof costs at most $2^{51}$ steps, and reading the witness out of the extracted execution at most $2^{51}$. At `c = 2 ^ 12` that is the weight of about $2^{40}$ evaluations a proof.
- **The reduction's own evaluations, in full.** Checking that the extracted data wins a game hashes it, and the extractor asks for Keccak-f where it hashes the adversary's list and the root statement. Each such evaluation counts in full: about $2^{25}$ for each proof and two for each unit of size.

## The extractor

leanVM's own extractor finds the committed data by list decoding, which is proved to cost up to about $2^{82}$ steps for one proof. Since the extractor's running time is in the bound, this project uses a different one. The later rounds of a proof determine which codeword the prover means, so the extractor walks the rounds backwards, keeps the positions where the committed word agrees, and recovers the data by erasure decoding.

- It is proved correct for one proof: if the verifier accepts and the extractor finds no valid execution, then a hash input is missing from the list, two listed inputs collide, or a group of challenges is bad.
- It is a program of leanVM's cost machine with a proved running time: at most $2^{51}$ steps for one proof, most of it in the verifier's phases before the opening, the backward pass and the run of the extracted execution.
- It asks for Keccak-f where it hashes the adversary's list and the root statement, as the adversary does, and finds a listed input by its digest in an index that it builds with one sort.
- Every execution it returns has at most $2^{30}$ steps.
- Over a tree it looks each node up among the nodes met so far in a sorted map, so a tree of `proofs` distinct nodes costs at most `proofs` times one node.

[The extractor](docs/extractor.md) has the algorithm, the statement and the prices of its parts.

## The salted aggregation program

The *guest* is leanVM's aggregation program with the salted hashing, the second public input and a cap below $2^{20}$ on a node's signature claims. It is proved correct:

- **It is knowledge sound**: from every valid execution, its decoder reads a witness that explains the public input.
- **Its decoder is fast**: on a valid execution of at most $2^{30}$ steps, which is the most an extracted execution has, it runs within $2^{51}$ steps.
- **Its statements are bounded**: a decoded statement has at most $2^{20}$ signature claims.
- **Its batching hints are bounded**: at most $\log_2$ of the bytecode's length in rounds.
- **Its decoder program is bounded**: at most $2^{64}$ bits.

The guest lives on the branch [`zks/salted`](https://github.com/mitschabaude-bot/leanVM/tree/zks/salted) of a fork of leanVM, in Rust and in Lean:

- It runs: a salted tree of proofs proves and verifies.
- The Lean definitions agree with the Rust code on differential tests of the verifier, the encodings, the hashes and real aggregations.
- It costs about 11% more proving steps in recursion than the deployed guest.
- Its correctness, the five points above, is proved on that branch, in the style of leanVM's proof for the deployed guest. This repository imports that proof, so the theorem has no hypothesis about the guest.

## What is not claimed

- A bound for an adversary that knows or influences the salt before it is published.
- A proof that the Lean model agrees with leanVM's Rust code. For the salted guest the agreement is tested.
- Completeness, that honest proofs are accepted.
- Trees with more proofs than `proofs`, and adversaries that are not aware.
- Anything about what Keccak-f costs to compute.
- Anything about the signature schemes themselves: the conclusion is that a signature verifies.
- That a data-availability root has only one matrix. The theorem gives a matrix of codewords under the root.

## What is trusted

- **Lean's kernel and its three standard axioms.** There is no `sorry` and no `native_decide`, and the end files check the axioms of every end theorem.
- **leanVM's formalization as the model** of the verifier, the aggregation program's relation and data availability. This repository builds leanVM's proofs from a pinned [fork branch](https://github.com/mitschabaude-bot/leanVM/tree/zks/salted), which adds the salted guest and its proofs to leanVM's formalization and otherwise differs from it in [six small ways](https://github.com/mitschabaude-bot/leanVM/compare/e4dcb8d54...zks/salted).
- **The definitions the theorem is about**: the salted hashing, the verifier with a second public input and the salted guest, on the fork branch; programs that may ask for the permutation, the four games, the property `KeccakAsHardAsRandom` and the event, in this repository.

## Reading the code

Statements and proofs are kept apart, as in leanVM's formalization. `RecursionStatement/` contains definitions and statements and reads top-down. `Recursion/` contains the proofs. `Recursion/Theorems.lean` and `Recursion/IdealTheorems.lean` list the end theorems and check their axioms.

| Where | What |
|---|---|
| `Recursion/AggregationSoundness.lean` | The theorem shown above, its exact form and the figures. |
| `RecursionStatement/AggregationSoundness.lean` | The names the theorem shows, at the salted guest, and `KeccakAsHardAsRandom`. |
| `RecursionStatement/Salted/OracleProgram.lean`, `Comparison.lean` | Programs that may ask for the permutation, what a game is, the four games and the advantage. |
| `RecursionStatement/Salted/Games.lean` | The games' checks. |
| `RecursionStatement/Salted/Event.lean` | The adversary's output, the extracted tree and the event. |
| `RecursionStatement/Salted/TreeProgram.lean`, `Recursion/GuestCorrect.lean` | What a correct guest is, the salted guest's correctness and the tree extractor's running time. |
| `RecursionStatement/Salted/Tree.lean` | The tree. |
| `RecursionStatement/SecondDigest/` | The verifier with a second public input as the extractor sees it. |
| The fork's `LeanVM/Salted/`, `LeanVM/SecondDigest/`, `LeanVM/SaltedGuest/` | The salted hashing, the node relation, the verifier with a second public input, the salted guest and its proofs. |
| `RecursionStatement/Extractor.lean`, `Erasure.lean`, `ErasureDecoder.lean`, `ErasureCost.lean` | The extractor, its statement about one proof, its decoder and its prices. |
| `RecursionStatement/Salted/Ideal.lean`, `Preset.lean`, `Advice.lean`, `Awareness.lean` | The games and awareness against a random permutation. |
| `docs/` | The pages linked above, and the report. |
| `notes/` | Research and design notes written by LLM agents during the work. They are not maintained with the code. |

[Reading the code](docs/code.md) has the full tables.

## Building

leanVM's proofs need a lot of memory, so the build goes through leanVM's own build script, which admits modules by the memory they need, here under a 12 GB cap. A first build takes several hours.

```sh
lake exe cache get
systemd-run --user --scope -p MemoryMax=12G -- python3 -I .lake/packages/lean-vm/formal/lake-build.py . --no-scope --mem 10
```

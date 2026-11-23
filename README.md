# leanVM recursion

[leanVM](https://github.com/leanEthereum/leanVM) is a minimal hash-based zkVM for post-quantum Ethereum. Its main job is aggregation: one proof attests to a batch of signatures, and proofs are verified inside further proofs, so that a single root proof stands for a whole tree. leanVM comes with its own [Lean formalization](https://github.com/leanEthereum/leanVM/tree/main/formal), which proves that one proof is knowledge sound when Keccak is modelled as a random permutation.

This project is a Lean 4 proof of the step from one proof to the tree: soundness of recursive aggregation, with Keccak as the actual function and not a random oracle. It builds on leanVM's formalization and is about leanVM with one change, a published *salt*: a random value that is drawn after the adversary's program is fixed and that enters all hashing. A [short report](docs/report.pdf) summarizes the work in the style of a paper.

## The theorem

```lean
theorem aggregationSoundness
    -- Keccak-f is at most twice as easy as the average permutation, in each of the four games,
    -- for programs of the same running time and length.
    (hKeccak : ∀ (game : Game) (time bits : ℕ),
      game.advantage keccakF time bits ≤ 2 * 𝔼[f | game.advantage f time bits])
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : time + 2 ^ 52 * proofs + 2 ^ 14 * size ≤ 2 ^ 100) (hBits : A.bits ≤ 2 ^ 100)
    (hProofs : proofs ≤ 2 ^ 15) :
    Pr[salt | ∃ output ∈ A.output keccakF salt time,
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted salt output] ≤
      (time + 2 ^ 52 * proofs + 2 ^ 14 * size) * 2⁻¹ ^ 122
```

In words: a program that is fixed before the salt is drawn cannot, except with small probability, output a root proof that verifies, together with the list of hash inputs its proofs rely on, such that the extractor fails to find a valid signature for every claim of the root.

- **The adversary** `A` is any program of at most $2^{100}$ bits. It receives the salt and runs for at most `time` steps. It may ask for Keccak-f at any state, forwards or backwards, at one step or more a call.
- **Its output** is a root statement, a root proof, a list of hash inputs and a data-availability root. `size` bounds the output's size.
- **The extractor** is a fixed program. From the output it computes a tree of proofs with a witness for each. `proofs` bounds the number of proofs in that tree.
- **The event** is that the root proof is accepted (`RootAccepted`), the list covers the hash inputs the tree's proofs rely on (`Aware`), and the extracted tree lacks a signature that verifies for some claim of the root, or the data behind its data-availability root (`¬ WitnessesExtracted`).
- **The bound** is the total work times $2^{-122}$. The total work is the adversary's time plus the extractor's, which is about $2^{52}$ steps for each proof in the tree and $2^{14}$ for each unit of the output's size.
- **The hypothesis about Keccak** `hKeccak` compares Keccak-f with a uniformly random permutation in four small games. It is explained [below](#the-hypothesis-about-keccak).
- **The aggregation program** is leanVM's, with the salt. The theorem is about this one program, which is proved correct. It is explained [below](#the-salted-aggregation-program).
- **The three range hypotheses** keep the statement to one line. `aggregationSoundnessExact` is the same theorem with every term of the bound written out, for any number of proofs.

Proved figures, for an adversary of $2^{60}$ steps:

| Proofs in the tree | About as many signatures | Bound |
|---|---|---|
| 40 | 30,000 | $2^{-61}$ |
| 273 | | $2^{-59}$ |
| 1,300 | 900,000 | $2^{-57}$ |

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

## The hypothesis about Keccak

A *game* is a task about the salted hash. A program receives the salt and outputs some data, and a fixed check decides whether it won. No game mentions a tree, an extractor or recursion.

| Game | The program wins when it outputs |
|---|---|
| Collision | two different salted hash inputs with the same digest |
| Proof challenges | a proof in which some group of Fiat–Shamir challenges is bad for the data committed before it |
| Batching | child claims for which the challenge that combines them is bad |
| Membership | a data matrix that passes the data-availability test at the challenge derived from its root, with a row that is not a codeword |

A challenge is *bad* when it lets a false claim pass a check.

The hypothesis is stated in a model where the permutation is something a program asks for:

- An `OracleProgram` is a program of leanVM's cost machine that may ask for a permutation `f` at any state, forwards or backwards. Each call costs at least one step.
- `game.advantage f time bits` is the largest probability, over the salt, with which a program of at most `bits` bits wins `game` within `time` steps when the permutation is `f`. The Keccak evaluations needed to check the win count as steps.
- `𝔼[f | …]` is the average over all permutations of Keccak's 1600-bit state.

So `hKeccak` says: in each of the four games, the best program against Keccak-f wins at most twice as often as the best program against a random permutation does on average. Both sides use the same definition, the same running time and the same program length.

What this assumes and what it does not:

- **Not assumed: that bad challenges are rare.** At most a $2^{-128}$ share of the challenges in a proof are bad, and at most $17 \cdot 2^{-191}$ and $(2^{14}-1) \cdot 2^{-192}$ in the other two games. These are theorems. The first is leanVM's round-by-round soundness analysis, which contains its analysis of WHIR, of the sumchecks and of proof of work.
- **Not assumed: any bound against a random permutation.** How well a program can do against a random permutation is proved, also for programs that carry data computed from the whole permutation in advance. These proofs are part of the proof of the theorem.
- **Not assumed: a cost of computing Keccak.** A program that computes Keccak-f itself, without asking, pays many steps for each evaluation.
- **Assumed: Keccak-f is not much easier than an average permutation** for these four games. The factor 2 is there because a fixed permutation can be slightly above the average by chance.

One point deserves care. leanVM proves Keccak evaluations inside its own proofs, so the definition of a bad challenge itself evaluates Keccak-f. That definition is the same fixed one on both sides of the comparison: the permutation `f` replaces Keccak-f in the hashing and in the challenges, not there. So the hypothesis also asserts that the Keccak-f inside the definition of a bad challenge gives a program no help against the Keccak-f that computes the challenges. A random permutation has no relation to it, which is why the bounds against a random permutation do not see this point.

[The games](docs/games.md) describes each game in detail.

## Awareness

The extractor learns what a Merkle root commits to only from the adversary's list. `Aware` is the condition that the list is sufficient: at every proof of the tree, every hash input the verifier relies on when it accepts is in the list, and the list holds enough of each committed word.

Awareness is an assumption about provers, not about Keccak: a prover knows what it hashed and can write it down. No experiment can refute it, since any adversary can break it on purpose by listing nothing. The theorem therefore bounds the event for adversaries that are aware.

For a random permutation, a prover that lists the hash inputs it asked for after the salt was drawn is aware, except with small probability. That is proved in Lean, also for provers with stored data ([evidence](docs/evidence.md)).

## Reading the bound

The line to compare with is `time * 2⁻¹ ^ 128`, which is what `time` attempts with random challenges achieve against a single proof. The theorem's bound differs from it in two ways.

- **Six bits on the adversary's time.** One bit is the factor 2 of the hypothesis. One bit is the price of allowing data computed in advance. About three bits come from how the proof runs the adversary inside a larger program that passes on each of its calls. Less than one bit comes from counting the checking of a win separately. The last two are slack of the proof and not of the protocol.
- **A floor from the extractor.** The extractor's work counts like the adversary's own. Extracting one proof costs about $2^{54}$ steps, and reading the witness out of the extracted execution at most $2^{52}$.

## The extractor

leanVM's own extractor finds the committed data by list decoding, which is proved to cost up to about $2^{82}$ steps for one proof. Since the extractor's running time is in the bound, this project uses a different one. The later rounds of a proof determine which codeword the prover means, so the extractor walks the rounds backwards, keeps the positions where the committed word agrees, and recovers the data by erasure decoding.

- It is proved correct for one proof: if the verifier accepts and the extractor finds no valid execution, then a hash input is missing from the list, two listed inputs collide, or a group of challenges is bad.
- It is a program of leanVM's cost machine with a proved running time: at most $2^{54}$ steps for one proof, most of it running the extracted execution.
- Every execution it returns has at most $2^{30}$ steps.

[The extractor](docs/extractor.md) has the algorithm, the statement and the prices of its parts.

## The salted aggregation program

The *guest* is leanVM's aggregation program with the salted hashing, the second public input and a cap below $2^{20}$ on a node's signature claims. It is proved correct:

- **It is knowledge sound**: from every valid execution, its decoder reads a witness that explains the public input.
- **Its decoder is fast**: on a valid execution of at most $2^{30}$ steps, which is the most an extracted execution has, it runs within $2^{52}$ steps.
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
- Anything about the signature schemes themselves: the conclusion is that a signature verifies.
- That a data-availability root has only one matrix. The theorem gives a matrix of codewords under the root.

## What is trusted

- **Lean's kernel and its three standard axioms.** There is no `sorry` and no `native_decide`, and the end files check the axioms of every end theorem.
- **leanVM's formalization as the model** of the verifier, the aggregation program's relation and data availability. This repository builds leanVM's proofs from a pinned [fork branch](https://github.com/mitschabaude-bot/leanVM/tree/zks/salted), which adds the salted guest and its proofs to leanVM's formalization and otherwise differs from it in [six small ways](https://github.com/mitschabaude-bot/leanVM/compare/e4dcb8d54...zks/salted).
- **The definitions the theorem is about**: the salted hashing, the verifier with a second public input and the salted guest, on the fork branch; programs that may ask for the permutation, the games and the event, in this repository.

## Reading the code

Statements and proofs are kept apart, as in leanVM's formalization. `RecursionStatement/` contains definitions and statements and reads top-down. `Recursion/` contains the proofs. `Recursion/Theorems.lean` and `Recursion/IdealTheorems.lean` list the end theorems and check their axioms.

| Where | What |
|---|---|
| `Recursion/AggregationSoundness.lean` | The theorem shown above, its exact form and the figures. |
| `RecursionStatement/AggregationSoundness.lean` | The names the theorem shows, at the salted guest. |
| `RecursionStatement/Salted/OracleProgram.lean`, `Comparison.lean` | Programs that may ask for the permutation, the four games and the advantage. |
| `RecursionStatement/Salted/Event.lean` | The adversary's output, the extracted tree and the event. |
| `RecursionStatement/Salted/TreeProgram.lean`, `Recursion/GuestCorrect.lean` | What a correct guest is, the salted guest's correctness and the tree extractor's running time. |
| `RecursionStatement/Salted/Tree.lean`, `Games.lean` | The tree and the games' checks. |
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

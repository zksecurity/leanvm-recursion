# leanVM recursion

[leanVM](https://github.com/leanEthereum/leanVM) is a minimal hash-based zkVM for post-quantum Ethereum. Its main job is aggregation: one proof attests to a batch of signatures, and proofs are verified inside further proofs, so that a single root proof stands for a whole tree. leanVM comes with its own [Lean formalization](https://github.com/leanEthereum/leanVM/tree/main/formal), which proves that one proof is knowledge sound when Keccak is modelled as a random permutation.

This project is a Lean 4 proof of the step from one proof to the tree: soundness of recursive aggregation, with Keccak as the actual function and not a random oracle. It builds on leanVM's formalization and is about leanVM with one change, a published *salt*. A [short report](docs/report.pdf) summarizes the work in the style of a paper.

## The result in brief

Take any adversary that outputs a root proof together with the list of hash inputs it computed. A fixed, computable *extractor* turns that output into a tree of proofs and witnesses.

- **The event.** The root proof is accepted, but some claim of its statement (a signature or a data-availability claim) is not backed by the extracted tree.
- **The bound.** The probability of that event is at most about $2\,(t + E)/\tau \cdot 2^{-128}$. Here $t$ is the adversary's running time, $E$ is the extractor's running time on the tree, and $\tau$ is the number of steps one evaluation of Keccak-f costs the adversary. For a tree of 1,300 proofs, about what 900,000 signatures need, the proved figure is $2^{-58}$ for adversaries of up to $2^{60}$ steps, with $\tau = 1$.
- **Four hypotheses about Keccak**, one for each of four small games about the salted hash: finding a collision, and hitting a bad Fiat–Shamir challenge in one of three places. Each says that an adversary wins no more often than it would against an ideal permutation. For an ideal permutation all four are proved, also against adversaries that hold data computed in advance.
- **One assumption about the adversary**, *awareness*: the list it outputs covers the hash inputs its proofs rely on. The bound is for adversaries of which this is true.
- **One hypothesis about a program**: the salted aggregation program is correct. That program runs, and its correctness proof is in progress (see [below](#the-salted-aggregation-program)).

Everything else is proved in Lean: the reduction from the event to the four games, the extractor as a program with its running time, and the rarity of bad challenges, which rests on leanVM's own soundness analysis.

## Why recursion needs its own theory

Soundness proofs for hash-based proof systems usually model the hash as a random oracle. The extractor, the algorithm that recovers a witness from a convincing prover, reads the log of the prover's oracle queries, because the Merkle trees the prover built are all in that log.

Recursion breaks this. A recursive proof proves the statement "the verifier accepted a child proof", and the verifier is a program that computes Keccak. A program cannot call an oracle, so the statement is about the actual Keccak function, and there is no query log to read.

So the adversary gives one more output: the list $L$ of the hash inputs it computed. The extractor reads only $L$, the proofs and Keccak's values.

## Why a salt

For a fixed hash function, no bound of this kind holds for every adversary. A program can have Keccak collisions, or an accepted proof of a false statement, written into it. Such a program exists even if nobody can find it, so a statement about every program is false.

The standard way out is a random value that is drawn after the adversary's program is fixed and that enters the hashing. Stored collisions and stored proofs were computed for other inputs and are then of no use. This project makes that change to leanVM:

- A uniformly random 256-bit *salt* is published once.
- A *seed* is derived from it: the Keccak-256 digest of the salt, leanVM's version tag and the aggregation program's bytecode.
- The seed is put in front of every hash input that the adversary can choose (Merkle leaves and nodes, data-availability cells, statement digests) and starts every Fiat–Shamir transcript.
- The seed is also a second public input of every proof, so that every proof in a tree is checked under the published seed.

What this model means:

- The running time $t$ in the bound counts all work done by anyone after the salt was published.
- Work done before the salt is not counted as time. Its results can only help through what the adversary's program carries with it, so they are counted by the program's size $S$: the bound has a term of order $S \cdot e \cdot 2^{-256}$, which is negligible for any program that could be stored.
- A program built for the published salt is not ruled out. Building it is work after the salt, and it counts in $t$.
- The guarantee is over the draw of the salt. It cannot be checked for one particular salt.
- The salt has to be generated so that nobody can know or influence it beforehand.

[The salted leanVM](docs/protocol.md) has the exact definitions.

## The theorem

In symbols, for every adversary program $A$ with running time $t$ and every number $n$ of proofs in the tree:

```math
\Pr_{\text{salt}}\big[\,\text{root accepted} \,\wedge\, \text{a claim not held} \,\wedge\, A \text{ is aware} \,\wedge\, \text{at most } n \text{ proofs}\,\big] \;\le\; 2e\,\big(2^{-128} + 2^{-177}\big) + \text{smaller terms}, \qquad e = \frac{t + E_n}{\tau} + w .
```

$E_n$ is the extractor's running time on a tree of $n$ proofs, and $w$ is the number of Keccak-f evaluations needed to check the adversary's output. The smaller terms are of order $e^2 \cdot 2^{-256}$ and $S \cdot e \cdot 2^{-256}$ for a program of $S$ bits.

In Lean:

```lean
def SaltedAggregationSoundnessOfNodeProgram : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound → ∀ B C : ℕ, G.DecodesWithin B C →
    ∃ extractor : MachineProgram,
    ∀ keccakCost : ℕ,
    (∀ (P : MachineProgram) (budget : ℕ),
      let S := P.bitLength
      let e := (budget : ℝ≥0∞) / keccakCost + checkEvaluations G P budget
      Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsCollision G salt r.collisions] ≤
          collisionBound S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsProof G salt r.proofs] ≤
          zeroTestBound proofError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsBatching G salt r.batchings] ≤
          zeroTestBound batchingError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsMembership G salt r.matrices] ≤
          zeroTestBound membershipError S e) →
    ∀ (A : MachineProgram) (depth nodes budget : ℕ),
      let P := reductionProgram A extractor depth
      let budget' :=
        saltedReductionBudget G (nodeExtractorOf G acceptedProofSize) B C A depth nodes budget
      let S := A.bitLength + reductionBits extractor depth
      let e := (budget' : ℝ≥0∞) / keccakCost + checkEvaluations G P budget'
      Pr[salt | ∃ o ∈ A.treeOutput budget (saltInput G salt), SaltedRootAccepted G salt o ∧
          ¬ ClaimsHeldAt G salt depth o ∧ ¬ BreaksAwarenessAt G salt depth o ∧
          AtMostDistinctNodes nodes (saltedTree G (seedOfSalt G.program salt) depth o)] ≤
        2 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * e ^ 2 * 2⁻¹ ^ 256 + 8 * e ^ 2 * 2⁻¹ ^ 508 +
          4 * adviceBound S e
```

How to read it:

- `G` is the salted aggregation program, the *guest*. `G.KnowledgeSound` and `G.DecodesWithin B C` say that it is correct and that reading a witness out of one of its executions costs at most `B`. These are the hypothesis about a program.
- `extractor` is the tree extractor. It is constructed in the proof, so the theorem assumes nothing about it.
- `keccakCost` is $\tau$.
- The four inequalities in parentheses are the four hypotheses about Keccak. `P` is any program, `S` its size in bits and `e` its effort. `Pr[salt | …]` is a probability over a uniformly random salt.
- `A` is the adversary. `A.treeOutput budget …` is its output when it runs within `budget` steps: a root statement, a root proof, the list $L$ and a data-availability root.
- The last five lines are the conclusion: the four conditions of the event, and the bound.

[The theorem, piece by piece](docs/theorem.md) explains every definition the statement mentions.

## The four hypotheses about Keccak

Each hypothesis is about one game. In a game, a program receives the salt and outputs some data, and a fixed check decides whether it won. No game mentions a tree, an extractor or recursion.

| Game | The program wins when it outputs | Chance per attempt for an ideal hash |
|---|---|---|
| Collision | two different salted hash inputs with the same digest | $2^{-256}$ per pair |
| Proof challenges | a proof in which some group of Fiat–Shamir challenges is bad for the data committed before it | $2^{-128}$ |
| Batching | child claims for which the challenge that combines them is bad | $17 \cdot 2^{-191}$ |
| Membership | a data matrix that passes the data-availability test at the challenge derived from its root, with a row that is not a codeword | $(2^{14}-1) \cdot 2^{-192}$ |

A challenge is *bad* when it lets a false claim pass a check. Each hypothesis says: with effort $e$, a program wins the game with probability at most about $2e$ times the chance per attempt.

- **Proved: bad challenges are rare.** The three numbers in the table are theorems. The first is leanVM's round-by-round soundness analysis, which contains its analysis of WHIR, of the sumchecks and of proof of work.
- **Assumed: Keccak does not find them faster than an ideal permutation would.** With random challenges, $e$ attempts succeed with probability about $e$ times the chance per attempt. The hypotheses say that this stays true, up to a factor of two, when the challenges are computed by Keccak.

[The games](docs/games.md) describes each game in detail, with the argument for each hypothesis.

## Awareness

The extractor learns what a Merkle root commits to only from the adversary's list $L$. *Awareness* is the condition that the list is sufficient: every hash input the verifier relies on when it accepts is in $L$, and $L$ holds enough of each committed word.

Awareness is an assumption about provers, not about Keccak: a prover knows what it hashed and can write it down. No experiment can refute it, since any adversary can break it on purpose by listing nothing. The theorem therefore bounds the event for adversaries that are aware.

## The bound as a curve

The main term is $2\,(t + E)/\tau \cdot 2^{-128}$. The line to compare it with is $t \cdot 2^{-128}$, which is what $t$ attempts with random challenges achieve against a single proof. The bound differs from that line in two ways:

- **A factor of 2**, one bit. It is the price of allowing the adversary data computed in advance.
- **A floor at $E$.** The extractor's work is counted like the adversary's own, so the bound does not fall below $2E/\tau \cdot 2^{-128}$.

$\tau$ is a parameter of the theorem. At $\tau = 1$ nothing is assumed about the cost of computing Keccak. A reader who believes that no program evaluates Keccak-f in fewer than $\tau$ steps gains about $\log_2 \tau$ bits.

Proved figures at $\tau = 1$, for adversaries of up to $2^{60}$ steps and proofs of leanVM's largest size:

| Proofs in the tree | About as many signatures | Extractor's running time $E$ | Bound |
|---|---|---|---|
| 40 | 30,000 | $2^{63.2}$ | $2^{-63}$ |
| 273 | | $2^{66}$ | $2^{-60}$ |
| 1,300 | 900,000 | $2^{68.2}$ | $2^{-58}$ |

The figures assume bounds on the guest's witness decoder, which belongs to the hypothesis about the guest. [The theorem, piece by piece](docs/theorem.md) lists the assumptions.

## Evidence for the hypotheses

When Keccak-f is replaced by a uniformly random permutation, the four hypotheses are theorems, with the bounds the hypotheses state. This holds in three settings, each proved in Lean:

- for an adversary that only queries the permutation;
- for an adversary that also fixed some of the permutation's values in advance;
- for an adversary that holds any $S$ bits of advice computed from the whole permutation before the salt is drawn. This is the setting that models stored collisions and stored proofs.

Awareness is a theorem in the same three settings, when the list is taken to be what the adversary hashed after the salt was published.

Three things separate these theorems from the hypotheses:

- They are about a random permutation, and Keccak is one fixed permutation.
- They count the adversary's queries, and the main theorem counts a program's steps. No theorem connects the two.
- leanVM proves Keccak evaluations inside its own proofs, so the definition of a bad challenge evaluates Keccak. The hypotheses also assert that this has no usable relation to the Keccak that computes the challenges. The ideal-model theorems do not see this.

[Evidence for the hypotheses](docs/evidence.md) has the statements and the bounds.

## The extractor

leanVM's own extractor finds the committed data by list decoding, which is proved to cost up to about $2^{82}$ steps for one proof. Since the extractor's running time is in the bound, this project uses a different one. The later rounds of a proof determine which codeword the prover means, so the extractor walks the rounds backwards, keeps the positions where the committed word agrees, and recovers the data by erasure decoding.

- It is proved correct for one proof: if the verifier accepts and the extractor finds no valid execution, then a hash input is missing from the list, two listed inputs collide, or a group of challenges is bad.
- It is a program of leanVM's cost machine with a proved running time: at most $2^{54}$ steps for one proof, most of it running the extracted execution.

[The extractor](docs/extractor.md) has the algorithm, the statement and the prices of its parts.

## The salted aggregation program

The theorem's one hypothesis about a program is that the salted guest is correct. The guest is leanVM's aggregation program with the salted hashing and the second public input. It lives on the branch [`zks/salted`](https://github.com/mitschabaude-bot/leanVM/tree/zks/salted) of a fork of leanVM:

- It runs in Rust: a salted tree of proofs proves and verifies.
- The Lean definitions this theorem is about agree with the Rust code on differential tests of the verifier, the encodings, the hashes and real aggregations.
- It costs about 11% more proving steps in recursion than the deployed guest.
- Its correctness proof, in the style of leanVM's proof for the deployed guest, is in progress.

## What is not claimed

- A bound for an adversary that knows or influences the salt before it is published.
- A proof that the Lean model agrees with leanVM's Rust code. For the salted guest the agreement is tested.
- Completeness, that honest proofs are accepted.
- Claims that are passed further down than the depth to which the tree is extracted, and trees with more proofs than $n$.
- Anything about the signature schemes themselves: the conclusion is that a signature verifies.
- That a data-availability root has only one matrix. The theorem gives a matrix of codewords under the root.

## What is trusted

- **Lean's kernel and its three standard axioms.** There is no `sorry` and no `native_decide`, and the end files check the axioms of every end theorem.
- **leanVM's formalization as the model** of the verifier, the aggregation program's relation and data availability. This repository builds leanVM's proofs from a pinned [fork branch](https://github.com/mitschabaude-bot/leanVM/tree/zks/split), which differs from leanVM's formalization in [five small ways](https://github.com/mitschabaude-bot/leanVM/compare/e4dcb8d54...zks/split).
- **The definitions of this repository** that the theorem is about: the salted hashing, the verifier with a second public input, the games and the event.

## Reading the code

Statements and proofs are kept apart, as in leanVM's formalization. `RecursionStatement/` contains definitions and statements and reads top-down. `Recursion/` contains the proofs. `Recursion/Theorems.lean` and `Recursion/IdealTheorems.lean` list the end theorems and check their axioms.

| Where | What |
|---|---|
| `RecursionStatement/Salted/` | The salted hashing, the tree, the event, the four games and the theorem. |
| `RecursionStatement/SecondDigest/` | The verifier with a second public input. |
| `RecursionStatement/Extractor.lean`, `Erasure.lean`, `ErasureDecoder.lean`, `ErasureCost.lean` | The extractor, its statement about one proof, its decoder and its prices. |
| `RecursionStatement/Salted/Ideal.lean`, `Preset.lean`, `Advice.lean`, `Awareness.lean` | The games and awareness against an ideal permutation. |
| `Recursion/NodeExtractor/Soundness.lean` | The end statement shown above. |
| `docs/` | The pages linked above, and the report. |
| `notes/` | Research and design notes written by LLM agents during the work. They are not maintained with the code. |

[Reading the code](docs/code.md) has the full tables.

## Building

leanVM's proofs need a lot of memory, so the build goes through leanVM's own build script, which admits modules by the memory they need, here under a 12 GB cap. A first build takes several hours.

```sh
lake exe cache get
systemd-run --user --scope -p MemoryMax=12G -- python3 -I .lake/packages/lean-vm/formal/lake-build.py . --no-scope --mem 10
```

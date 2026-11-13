# leanVM recursion

A Lean 4 proof that recursive proof aggregation in [leanVM](https://github.com/leanEthereum/leanVM) is sound with the real hash function: if the verifier accepts the root of a tree of proofs, a valid witness can be extracted for every proof in the tree, unless one of a short list of named things went wrong with Keccak.

leanVM is a minimal hash-based zkVM for post-quantum Ethereum. Its main job is aggregation: one proof attests to a batch of signatures, and proofs are verified inside further proofs, so that a single root proof stands for a whole tree. leanVM comes with its own [Lean formalization](https://github.com/leanEthereum/leanVM/tree/main/formal), which proves that one proof is knowledge sound when Keccak is modelled as a random permutation. This project imports that formalization as a dependency and adds the step from one proof to the tree. The dependency is pinned at branch `sound-facts-chunks` of the fork [mitschabaude-bot/leanVM](https://github.com/mitschabaude-bot/leanVM/tree/sound-facts-chunks): leanVM's formalization at the commit this project was written against, with one kernel check of the guest proof split into twelve so that it builds in 12 GB of memory. No statement is changed.

## Why recursion needs its own theory

Soundness proofs for hash-based proof systems usually model the hash as a random oracle. The extractor, the algorithm that recovers a witness from a convincing prover, reads the log of the prover's oracle queries, because the Merkle trees the prover built are all in that log.

Recursion breaks this. A recursive proof proves the statement "the verifier accepted a child proof", and the verifier is a program that computes Keccak. A program cannot call an oracle, so the statement is about the actual Keccak function. Extracting the child's witness, and then its children's, needs extraction for proofs checked with the actual Keccak, and there is no query log to read.

## The approach

The adversary gives one more output. Next to its proof $\pi$ it outputs a list $L$ of the Keccak-256 inputs it computed, and the extractor is leanVM's own extractor reading only $L$ and Keccak's values on it.

Keccak is a fixed function here, so the main theorems are not about probabilities. They are implications of the form

```math
\text{verifier accepts} \;\wedge\; \text{extraction from } L \text{ fails} \;\Longrightarrow\; \text{one of the named events happened,}
```

and each event is a concrete statement about Keccak and the adversary's output, of the kind a standard assumption rules out.

## One proof

The first theorem is about a single proof. The adversary outputs a program, a public input, a proof and its list.

```lean
theorem singleProofCore (prog : LeanIsaProgram) (input : PublicInput) (π : Proof) (L : List Bytes)
    (hacc : Id.run (LeanVM.leanVmVerifier keccakF1600 prog input π) = true)
    (hext : ¬ ∃ t, Extraction.extract prog input (bytecodeWords prog)
      (listedAnswers keccakAnswers L) L π = some t ∧ ValidExecution prog input t) :
    Unlisted prog input keccakAnswers keccakPermAnswers L π ∨
      Collision prog keccakAnswers L ∨
      IncompleteEscape prog input keccakAnswers keccakPermAnswers L π ∨
      CompleteEscape prog input keccakAnswers keccakPermAnswers L π
```

The hypothesis `hacc` says that leanVM's verifier, run with Keccak-f[1600], accepts. The hypothesis `hext` says that leanVM's extractor, given only the list, does not return a valid execution of the program. The conclusion is one of four events.

| Event | What happened | What rules it out |
|---|---|---|
| Unlisted input | The verifier accepts, but would not if Keccak answered only on the listed inputs: an accepted Merkle opening passes through a hash input missing from $L$. | Awareness: a prover knows the hash inputs behind its proof. |
| List collision | Two different listed inputs have the same digest. | Collision resistance of Keccak-256. |
| Escape over an incomplete word | A group of challenges takes the transcript out of doom while a committed word is only partly listed. | Awareness. |
| Escape over complete words | The same, with every committed word fully listed. | Correlation intractability of Keccak. |

The last two rows use the notion at the centre of leanVM's soundness proof. A transcript prefix is *doomed* when, roughly, no candidate for the committed data satisfies all the claims made so far. When the extractor finds no valid execution, the transcript is doomed as soon as the prover has committed, and an accepted transcript is not doomed at the end, so somewhere a group of verifier challenges must take the transcript from doomed to not doomed: an *escape*. For random challenges an escape is unlikely. With a real hash the challenges are computed by Keccak from the transcript, and an escape means the adversary found a transcript on which Keccak's output lands in a small bad set.

Whether that is a break of a falsifiable assumption depends on the list. A committed word is *complete* when the list holds its whole Merkle tree. Then, without a collision, the root fixes the word, the bad set of challenges is determined before the challenges are computed, and the escape is a break of correlation intractability. If part of the tree is missing from the list, the word is not fixed by its root, and the adversary may choose what to list after seeing the challenges. An escape of that kind says something about what the adversary knows and not about Keccak alone, so it is counted as an awareness event.

## A tree of proofs

In the recursive setting the program is leanVM's aggregation program, the *guest*. A node of the tree has a statement, a list of signature claims and a data-availability claim, and its witness holds raw signatures, a data matrix and child nodes with their own statements and proofs.

The tree extractor repeats the single-proof extraction level by level. At a node it runs leanVM's extractor on the list to get an execution of the guest, runs a decoder program on that execution to read off the node's witness, and continues with the witness's children.

```lean
def treeNodes (D : Cost.MachineProgram) (L : List Bytes) :
    ℕ → ℕ → NodeStatement → Proof → List TreeNode
  | level, 0, s, π => [⟨level, s, π, nodeDecoding D L s π⟩]
  | level, depth + 1, s, π => ⟨level, s, π, nodeDecoding D L s π⟩ ::
      match nodeDecoding D L s π with
      | some decoding => decoding.witness.children.flatMap fun child ↦
          treeNodes D L (level + 1) depth child.statement child.proof
      | none => []
```

It is an ordinary computable function of the adversary's output: no randomness, no search and no rewinding. The decoder `D` is a program of leanVM's cost machine, and the theorems hold for every decoder for which leanVM's guest soundness statement holds.

```lean
theorem treeSoundness (D : Cost.MachineProgram) (hG : GuestKnowledgeSoundness D) (L : List Bytes)
    (d : ℕ) (s : NodeStatement) (π : Proof) (h : RootAccepted s π) :
    TreeGood (extractTree D L d s π) ∨ ∃ n ∈ extractTree D L d s π, NodeEvent L n
```

If the root is accepted, then to every depth $d$ the extracted tree is *good*, or a named event holds at one of its nodes. Good means that every node's decoded witness satisfies leanVM's relation for the statement its parent gave it: every signature claim is backed by a raw signature that verifies or is passed to a child, the data-availability claim is opened here, empty or passed to a child, every child's proof is accepted, and the children's claims about the program are folded correctly into the node's own.

The events at a node are the four above, at that node's proof, and two that belong to the recursion.

| Event | What happened | What rules it out |
|---|---|---|
| Bad batching challenge | A node folds its children's claims about the program into one, with challenges computed by Keccak, and the folded claim holds although a child's claim is false. | Correlation intractability of Keccak. |
| Statement-digest collision | A node's public input is the digest of its statement, and the decoded statement differs from the one the parent gave while their digests agree. | Collision resistance of Keccak-256. |

A second lemma states what a good tree means for the application. Every signature claim of the root has a raw signature that verifies somewhere in the tree, or was passed down to depth $d$, where extraction stopped. The root's data-availability claim is opened by some node's matrix or was passed down to depth $d$, unless it is empty or two such claims have the same digest.

## Four games

The events sort into four games that a tree adversary plays against Keccak. The adversary draws coins from some distribution and outputs a root statement, a root proof and its list, and each game is broken when its events happen at some node of the tree extracted from that output.

- **Awareness** is broken when an accepted run hashes an unlisted input, or escapes over an incomplete word. It says that the adversary knows the hash inputs behind its proofs.
- **Witness correlation intractability** is broken by an escape over complete words. The doom that the escape leaves is the state function of leanVM's round-by-round soundness proof, so leaving it means that a challenge computed by Keccak fell into the bad set of its round, a set fixed before the challenge was computed.
- **Batching correlation intractability** is broken by a bad batching challenge: the same assumption, for the relation of the batching that folds a node's children's claims.
- **Collision resistance** is broken by a collision among the listed inputs or between two statement digests.

The advantage of a game is the probability, over the adversary's coins, that the adversary breaks it.

## The headline theorem

The headline is what an accepted root means for the application. For any adversary $\mathcal{A}$,

```math
\Pr\big[\,\text{root accepted} \,\wedge\, \text{claims not held by the tree}\,\big] \;\le\; \mathsf{Adv}^{\text{aware}}_{\mathcal{A}} + \mathsf{Adv}^{\text{witness-CI}}_{\mathcal{A}} + \mathsf{Adv}^{\text{batch-CI}}_{\mathcal{A}} + \mathsf{Adv}^{\text{collision}}_{\mathcal{A}},
```

where the claims are the root's signature and data-availability claims, held as described above. In Lean the statement takes the decoder as a parameter:

```lean
def AggregationSoundness (D : Cost.MachineProgram) : Prop :=
  ∀ {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (d : ℕ),
    μ.toOuterMeasure {ω | RootAccepted (A ω).statement (A ω).proof ∧
        ¬ (SignaturesHeld d (A ω).statement (treeOf A D d ω) ∧
          DaHeld d (A ω).statement (treeOf A D d ω))} ≤
      Adv.aware μ A D d + Adv.witnessCI μ A D d + Adv.batchCI μ A D d + Adv.collision μ A D d
```

Here `μ` is the distribution of the coins `ω`, `A ω` is the adversary's output on them and `treeOf A D d ω` is the tree extracted from that output to depth `d` with the decoder `D`. The adversary is an arbitrary function of its coins, so the bound holds for every adversary. The theorem is this statement for the deployed leanVM: at leanVM's compiled decoder program, for which leanVM proves guest soundness, with no hypothesis.

```lean
theorem aggregationSoundness {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (d : ℕ) :
    μ.toOuterMeasure {ω | RootAccepted (A ω).statement (A ω).proof ∧
        ¬ (SignaturesHeld d (A ω).statement
            (treeOf A LeanVM.Cost.compiledGuestWitnessDecoder d ω) ∧
          DaHeld d (A ω).statement (treeOf A LeanVM.Cost.compiledGuestWitnessDecoder d ω))} ≤
      Adv.aware μ A LeanVM.Cost.compiledGuestWitnessDecoder d +
        Adv.witnessCI μ A LeanVM.Cost.compiledGuestWitnessDecoder d +
        Adv.batchCI μ A LeanVM.Cost.compiledGuestWitnessDecoder d +
        Adv.collision μ A LeanVM.Cost.compiledGuestWitnessDecoder d
```

The main lemma behind it is knowledge soundness of the recursion: the same bound on an accepted root whose extracted tree is not good, for every decoder for which leanVM's guest soundness statement holds.

```lean
theorem recursionKnowledgeSoundness (D : Cost.MachineProgram) (hG : GuestKnowledgeSoundness D)
    {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (d : ℕ) :
    μ.toOuterMeasure {ω | RootAccepted (A ω).statement (A ω).proof ∧ ¬ TreeGood (treeOf A D d ω)} ≤
      Adv.aware μ A D d + Adv.witnessCI μ A D d + Adv.batchCI μ A D d + Adv.collision μ A D d
```

## How rare the events are for an ideal hash

The four advantages are assumptions about Keccak. As evidence that they are reasonable, each game is bounded in leanVM's random-permutation model, where Keccak-f[1600] is a uniformly random permutation that the adversary queries in both directions. The adversary makes $Q_A$ permutation queries and outputs $N$ records of the event's kind, for example $N$ proofs, and the bound is on the probability that the event holds at any of them.

Awareness and witness correlation intractability together, with $Q = Q_A + 12674\,N$ and $Q' = Q_A + 12674 \cdot 2^{30} \cdot N$:

```math
Q \cdot 2^{-128} \;+\; 9\,Q^2 \cdot 2^{-256} \;+\; Q'^2 \cdot 2^{-508}
```

Collision resistance, in two parts. A collision among the listed inputs, for programs whose encoding has at most $b$ bytes:

```math
5\,(Q_A + N)^2 \cdot 2^{-256} \;+\; \big(Q_A + N\,(\lfloor b/136 \rfloor + 1)\big)^2 \cdot 2^{-508}
```

A statement-digest collision, for statements whose encodings have at most $b$ bytes:

```math
5\,(Q_A + 6N)^2 \cdot 2^{-256} \;+\; \big(Q_A + 6N\,(\lfloor b/136 \rfloor + 1)\big)^2 \cdot 2^{-508}
```

Batching correlation intractability at nodes with fewer than $M$ children, where $Q_B$ is the number of queries of one batching check and $Q = Q_A + N\,Q_B$:

```math
Q \cdot \max(M, 1) \cdot 2^{-191} \;+\; 5\,Q^2 \cdot 2^{-256} \;+\; \big(Q_A + N\,Q_B \cdot 2^{32}\big)^2 \cdot 2^{-508}
```

In each bound the first terms come from leanVM's analysis against a random oracle, $2^{-128}$ per query being the soundness error of its proof system, and the last term is the price of moving from random oracles to the random permutation underneath Keccak. The number of records enters only through the queries needed to check them, never as a factor in front.

## What the theorems rest on

- **Lean's kernel and its three standard axioms.** There is no `sorry` and no `native_decide`, and the final file checks the axioms of the headline and the lemmas behind it.
- **leanVM's formalization as the model.** The verifier, the extractor, the guest program and the relation a node must satisfy are leanVM's definitions. Whether they match the deployed Rust code is a question for that formalization, which compares itself against the implementation on test vectors.
- **Guest soundness is leanVM's theorem.** The headline is proved for leanVM's compiled decoder program, with leanVM's proof that the guest program, when it runs to the end, has checked what a node must check. That proof is large, and this project's build rebuilds it.
- **The awareness events are broad.** Any escape that involves a partly listed word counts as an awareness failure, and awareness is an assumption about provers that no experiment can refute.
- **The witness-CI game is decidable, but not efficiently.** The repository contains a referee program that decides, from the adversary's output and on a list without a collision, whether the witness-CI game is broken, with a proof that it agrees with leanVM's definition of doom. It works by brute-force enumeration, so it shows that the game has a yes-or-no outcome, and not that a claimed break can be checked in practice.
- **The ideal-model bounds are evidence, not part of the headline.** They bound each game separately. There is no statement about the whole tree against an ideal hash, because the tree's statements are about a guest that computes the real Keccak.
- **The batching bound needs a bound on the children.** It covers nodes with fewer than $M$ children, and a limit on the number of children is not part of the guest soundness statement that the headline uses.
- **The extractor's running time is not bounded.** It is a computable, deterministic function, with no theorem about its cost.
- **One step of data availability is outside the model.** The theorems show that a node's matrix opens the committed root at the claimed challenge. That the rows are then codewords depends on how the outer verifier derives that challenge, which is not modelled.

Completeness, that honest proofs are accepted, is part of leanVM's formalization and is not treated here.

## Reading the code

Statements and proofs are kept apart, as in leanVM's formalization. `RecursionStatement/` contains only definitions and the end statements, and reads top-down: the events of one proof, the tree and its extractor, the four games, the headline, and the ideal-model bounds. `Recursion/` contains the proofs, and its last files check the end theorems against their statements.

| Where | What |
|---|---|
| `RecursionStatement/Events.lean` | The events of one proof. |
| `RecursionStatement/Tree.lean` | The tree adversary, the tree extractor, and what a good tree and an accepted root are. |
| `RecursionStatement/Games.lean` | The four games, their advantages and the witness-CI referee. |
| `RecursionStatement/Aggregation.lean` | The headline statement. |
| `RecursionStatement/Generic.lean`, `Ideal.lean` | The games against an ideal permutation, one bound per game. |
| `RecursionStatement/Check.lean`, `Doom.lean`, `Doom/` | leanVM's doom computed and the escape game, the parts of the referee. |
| `Recursion/Tree.lean`, `Recursion/Aggregation.lean` | The main lemma and the headline, proved. |
| `Recursion/Theorems.lean`, `Recursion/IdealTheorems.lean` | The end theorems checked against their statements, with the axiom checks. |

## Building

leanVM's proofs need a lot of memory, so the build goes through leanVM's own build script, which admits modules by the memory they need, here under a 12 GB cap.

```sh
lake exe cache get
systemd-run --user --scope -p MemoryMax=12G -- python3 -I .lake/packages/lean-vm/formal/lake-build.py . --no-scope --mem 10
```

## The earlier model

Tag `compstark-leanvm-protocol` holds a self-contained Lean model of leanVM's proof system with a prover, a verifier and a soundness analysis. Its components that do not depend on leanVM's tables are part of [CompStark](https://github.com/zksecurity/CompStark).

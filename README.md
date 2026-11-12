# leanVM recursion

A Lean 4 proof that recursive proof aggregation in [leanVM](https://github.com/leanEthereum/leanVM) is sound with the real hash function: if the verifier accepts the root of a tree of proofs, a valid witness can be extracted for every proof in the tree, unless one of a short list of named things went wrong with Keccak.

leanVM is a minimal hash-based zkVM for post-quantum Ethereum. Its main job is aggregation: one proof attests to a batch of signatures, and proofs are verified inside further proofs, so that a single root proof stands for a whole tree. leanVM comes with its own [Lean formalization](https://github.com/leanEthereum/leanVM/tree/main/formal), which proves that one proof is knowledge sound when Keccak is modelled as a random permutation. This project imports that formalization as a dependency and adds the step from one proof to the tree.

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

A second theorem states what a good tree means for the application. Every signature claim of the root has a raw signature that verifies somewhere in the tree, or was passed down to depth $d$, where extraction stopped. The root's data-availability claim is opened by some node's matrix or was passed down to depth $d$, unless it is empty or two such claims have the same digest.

The headline theorem is knowledge soundness of the recursion, which turns the implication into a bound. Take any adversary $\mathcal{A}$ that draws coins from some distribution and outputs a root statement, a root proof and its list. Then

```math
\Pr\big[\,\text{root accepted} \,\wedge\, \text{tree not good}\,\big] \;\le\; \mathsf{Adv}^{\text{aware}}_{\mathcal{A}} + \mathsf{Adv}^{\text{list-coll}}_{\mathcal{A}} + \mathsf{Adv}^{\text{escape}}_{\mathcal{A}} + \mathsf{Adv}^{\text{batch}}_{\mathcal{A}} + \mathsf{Adv}^{\text{digest-coll}}_{\mathcal{A}},
```

where each $\mathsf{Adv}$ is the probability, over the same coins, that the event holds at some node of the extracted tree. In Lean:

```lean
theorem recursionKnowledgeSoundness (D : Cost.MachineProgram) (hG : GuestKnowledgeSoundness D)
    {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (d : ℕ) :
    μ.toOuterMeasure {ω | RootAccepted (A ω).statement (A ω).proof ∧ ¬ TreeGood (treeOf A D d ω)} ≤
      advantage μ A D d Unaware + advantage μ A D d (fun L _ ↦ ListCollision L) +
        advantage μ A D d EscapeAt + advantage μ A D d (fun _ n ↦ BatchBadAt n) +
        advantage μ A D d (fun _ n ↦ DigestCollisionAt n)
```

Here `hG` is the guest soundness hypothesis, `μ` is the distribution of the coins `ω`, `A ω` is the adversary's output on them and `treeOf A D d ω` is the tree extracted from that output to depth `d`. The five terms are the five kinds of event, the two awareness events counted together, and `advantage μ A D d E` is the probability that the event `E` holds at some node of that tree. The adversary is an arbitrary function of its coins, so the bound holds for every adversary, and it says that breaking recursion is no easier than causing one of the five events.

## How rare the events are for an ideal hash

The five advantages are assumptions about Keccak. As evidence that they are reasonable, each is bounded in leanVM's random-permutation model, where Keccak-f[1600] is a uniformly random permutation that the adversary queries in both directions. The adversary makes $Q_A$ permutation queries and outputs $N$ records of the event's kind, for example $N$ proofs, and the bound is on the probability that the event holds at any of them.

Awareness and escape together, with $Q = Q_A + 12674\,N$ and $Q' = Q_A + 12674 \cdot 2^{30} \cdot N$:

```math
Q \cdot 2^{-128} \;+\; 9\,Q^2 \cdot 2^{-256} \;+\; Q'^2 \cdot 2^{-508}
```

A collision among the listed inputs, for programs whose encoding has at most $b$ bytes:

```math
5\,(Q_A + N)^2 \cdot 2^{-256} \;+\; \big(Q_A + N\,(\lfloor b/136 \rfloor + 1)\big)^2 \cdot 2^{-508}
```

A statement-digest collision, for statements whose encodings have at most $b$ bytes:

```math
5\,(Q_A + 6N)^2 \cdot 2^{-256} \;+\; \big(Q_A + 6N\,(\lfloor b/136 \rfloor + 1)\big)^2 \cdot 2^{-508}
```

A bad batching challenge at nodes with fewer than $M$ children, where $Q_B$ is the number of queries of one batching check and $Q = Q_A + N\,Q_B$:

```math
Q \cdot \max(M, 1) \cdot 2^{-191} \;+\; 5\,Q^2 \cdot 2^{-256} \;+\; \big(Q_A + N\,Q_B \cdot 2^{32}\big)^2 \cdot 2^{-508}
```

In each bound the first terms come from leanVM's analysis against a random oracle, $2^{-128}$ per query being the soundness error of its proof system, and the last term is the price of moving from random oracles to the random permutation underneath Keccak. The number of records enters only through the queries needed to check them, never as a factor in front.

## A break can be checked by running a program

An assumption is easier to trust when a claimed break can be checked. For the escape over complete words this project gives the check as a program.

```lean
def escapeGame (prog : LeanIsaProgram) (input : PublicInput) (hash : Bytes → Option Digest)
    (perm : KeccakState → Option KeccakState) (L : List Bytes) (π : Proof) : Bool :=
  escapeCheck prog input (leanVmDoom prog input) hash perm L π

theorem escapeGameDecides (prog : LeanIsaProgram) (input : PublicInput)
    (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof) :
    escapeGame prog input hash perm L π = true ↔
      ¬ Collision prog hash L ∧ CompleteEscape prog input hash perm L π
```

The game takes the adversary's output, with the hash and the permutation as parameters, and answers whether it is an escape over complete words with no collision in the list. leanVM states doom as a mathematical predicate with quantifiers over candidate witnesses and codewords. To run it, every rule of that predicate has a Boolean counterpart here that enumerates the finite set in question, with a proof that the two agree on every transcript the verifier can reach.

The game is executable but far from efficient: it enumerates field elements and, in the WHIR rounds, all messages.

## What the theorems rest on

- **Lean's kernel and its three standard axioms.** There is no `sorry` and no `native_decide`, and the final file checks the axioms of the end theorems.
- **leanVM's formalization as the model.** The verifier, the extractor, the guest program and the relation a node must satisfy are leanVM's definitions. Whether they match the deployed Rust code is a question for that formalization, which compares itself against the implementation on test vectors.
- **Guest soundness as a hypothesis.** The tree theorems assume leanVM's statement that the guest program, when it runs to the end, has checked what a node must check. leanVM's formalization proves that statement for its decoder. That proof is large and is not rebuilt by this project's build.
- **The awareness events are broad.** Any escape that involves a partly listed word counts as an awareness failure, and awareness is an assumption about provers that no experiment can refute.
- **The ideal-model bounds are evidence, not part of the tree theorem.** They bound each event separately. There is no statement about the whole tree against an ideal hash, because the tree's statements are about a guest that computes the real Keccak.
- **The batching bound needs a bound on the children.** It covers nodes with fewer than $M$ children, and a limit on the number of children is not part of the guest soundness statement that the tree theorems use.
- **The extractor's running time is not bounded.** It is a computable, deterministic function, with no theorem about its cost.
- **One step of data availability is outside the model.** The theorems show that a node's matrix opens the committed root at the claimed challenge. That the rows are then codewords depends on how the outer verifier derives that challenge, which is not modelled.

Completeness, that honest proofs are accepted, is part of leanVM's formalization and is not treated here.

## Reading the code

Statements and proofs are kept apart, as in leanVM's formalization. `RecursionStatement/` contains only definitions, with each end statement written out as a definition of its own, and can be read without any proof. `Recursion/` contains the proofs, and its last file checks every end theorem against its statement.

| Where | What |
|---|---|
| `RecursionStatement/Events.lean`, `Core.lean` | The events and the single-proof theorem. |
| `RecursionStatement/Tree.lean` | The tree extractor and the three tree theorems. |
| `RecursionStatement/Ideal.lean` | The bounds against an ideal permutation. |
| `RecursionStatement/Check.lean`, `Game.lean`, `Doom/` | The escape game and the executable doom. |
| `Recursion/Theorems.lean`, `Recursion/IdealTheorems.lean` | The end theorems checked against their statements, with the axiom checks. |

## Building

leanVM's proofs need a lot of memory, so the build goes through leanVM's own build script, which admits modules by the memory they need, here under a 12 GB cap.

```sh
lake exe cache get
systemd-run --user --scope -p MemoryMax=12G -- python3 -I .lake/packages/lean-vm/formal/lake-build.py . --no-scope --mem 10
```

## The earlier model

Tag `compstark-leanvm-protocol` holds a self-contained Lean model of leanVM's proof system with a prover, a verifier and a soundness analysis. Its components that do not depend on leanVM's tables are part of [CompStark](https://github.com/zksecurity/CompStark).

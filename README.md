# leanVM recursion

A Lean 4 proof, for the Lean model of [leanVM](https://github.com/leanEthereum/leanVM)'s verifier and aggregation program, that with Keccak as a fixed function the probability that an accepted root has a signature or data-availability claim that the tree extracted to depth `d` neither holds nor passes below `d` is at most the sum of five advantages: four in games against Keccak and one for a knowledge assumption on the prover.

leanVM is a minimal hash-based zkVM for post-quantum Ethereum. Its main job is aggregation: one proof attests to a batch of signatures, and proofs are verified inside further proofs, so that a single root proof stands for a whole tree. leanVM comes with its own [Lean formalization](https://github.com/leanEthereum/leanVM/tree/main/formal), which proves that one proof is knowledge sound when Keccak is modelled as a random permutation. This project imports that formalization as a dependency and adds the step from one proof to the tree. A [short report](docs/report.pdf) summarizes the work in the style of a paper.

## The theorem

Take any adversary $\mathcal{A}$ that draws coins from some distribution and outputs a root statement, a root proof, the data-availability root it presents with them, and the list of Keccak-256 inputs it computed. Then

```math
\Pr\big[\,\text{root accepted} \,\wedge\, \text{claims not held by the extracted tree}\,\big] \;\le\; \mathsf{Adv}^{\text{aware}}_{\mathcal{A}} + \mathsf{Adv}^{\text{witness-CI}}_{\mathcal{A}} + \mathsf{Adv}^{\text{batch-CI}}_{\mathcal{A}} + \mathsf{Adv}^{\text{membership-CI}}_{\mathcal{A}} + \mathsf{Adv}^{\text{collision}}_{\mathcal{A}}.
```

In Lean:

```lean
theorem aggregationSoundness {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (d : ℕ) :
    μ.toOuterMeasure {ω | RootAccepted (A ω).statement (A ω).proof (A ω).daRoot ∧
        ¬ (SignaturesHeld d (A ω).statement ((A ω).tree compiledGuestWitnessDecoder d) ∧
          DaHeld d (A ω).daRoot (A ω).statement ((A ω).tree compiledGuestWitnessDecoder d))} ≤
      Adv.aware μ A compiledGuestWitnessDecoder d +
        Adv.witnessCI μ A compiledGuestWitnessDecoder d +
        Adv.batchCI μ A compiledGuestWitnessDecoder d +
        Adv.membershipCI μ A compiledGuestWitnessDecoder d +
        Adv.collision μ A compiledGuestWitnessDecoder d
```

Reading it from the left:

- `μ` is the distribution of the coins `ω`, and `A ω` is what the adversary outputs on them. The adversary is an arbitrary function of its coins, so the bound holds for every adversary.
- `RootAccepted` says that leanVM's verifier, run with the real Keccak, accepts the root proof for the root statement, and that the statement's data-availability digest is the one the outer verifier expects for the DA root: the digest of the root with its membership challenge, which the outer verifier computes from the root with a Keccak sponge, as leanDA's `membership_challenge` does. Without a DA root the expected digest is zero. The statement's deferred claim on the guest bytecode holds, a check the outer verifier makes itself.
- `(A ω).tree … d` is the tree of proofs and witnesses that a fixed, computable extractor recovers from the adversary's output, down to depth `d`. The name `compiledGuestWitnessDecoder` is a program from leanVM's formalization that the extractor uses to read a witness out of an execution.
- `SignaturesHeld` says that every signature claim of the root statement has an actual signature in that tree which verifies, or was passed down to depth `d`, where extraction stopped. `DaHeld` says that some node of the tree holds a matrix that commits to the DA root, passes the membership test at the root's challenge, and has rows that are codewords of leanDA's Reed–Solomon code; or that the claim was passed down to depth `d`; or that the derived DA digest is the zero digest, a preimage of zero under Keccak-256 that no game charges (it is in the definition because the guest reads a zero digest as no claim).
- The five terms on the right are the probabilities that the adversary wins one of five games, described below: four against Keccak, and awareness, a knowledge assumption on the prover.

The theorem has no hypothesis. In particular, the fact that leanVM's aggregation program checks what it should is leanVM's own theorem, imported here.

## Why recursion needs its own theory

Soundness proofs for hash-based proof systems usually model the hash as a random oracle. The extractor, the algorithm that recovers a witness from a convincing prover, reads the log of the prover's oracle queries, because the Merkle trees the prover built are all in that log.

Recursion breaks this. A recursive proof proves the statement "the verifier accepted a child proof", and the verifier is a program that computes Keccak. A program cannot call an oracle, so the statement is about the actual Keccak function. Extracting the child's witness, and then its children's, needs extraction for proofs checked with the actual Keccak, and there is no query log to read.

So the adversary gives one more output: the list $L$ of the Keccak-256 inputs it computed. The extractor is leanVM's own extractor, reading only $L$ and Keccak's values on it. Keccak is a fixed function throughout, and if the verifier accepts and extraction from $L$ does not deliver, the theorem names one of five events that happened: four on Keccak's outputs, and one, awareness, on what the prover knows.

## The five games

Each game is a property of the adversary's output, and its advantage is the probability, over the adversary's coins, that the property holds. [The five games](docs/games.md) describes each one in detail: what the adversary has to do to win, why we believe that is hard for a secure hash function, and what is proved and what is argued.

| Game | The adversary wins when, at some proof in the extracted tree, … | The assumption behind it |
|---|---|---|
| Awareness | the verifier relies on a hash input that is missing from $L$, or its column queries come out bad for a word that $L$ holds only in part | A prover knows the hash inputs behind its proofs. |
| Witness correlation intractability | any other Keccak challenge comes out bad for the witness: an algebraic challenge, over any list, or a column query over words that $L$ pins down completely | Keccak's outputs do not land in a small set of bad challenges that was fixed beforehand. |
| Batching correlation intractability | Keccak's challenge for combining the child proofs' claims comes out bad for those claims | The same, for the step that folds child claims into one. |
| Membership correlation intractability | the outer verifier's challenge for the DA root comes out bad for the matrix the root commits to: the matrix passes the membership test, but a row is not a codeword | The same, for the challenge derived from the DA root. |
| Collision | two different inputs have the same Keccak-256 digest | Keccak-256 is collision resistant. |

In Lean the games are five one-line definitions over the extracted tree:

```lean
def BreaksAwareness (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree D d, Unaware o.list n

def BreaksWitnessCI (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree D d, EscapeAt o.list n

def BreaksBatchCI (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree D d, BatchBadAt n

def BreaksMembershipCI (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree D d, MembershipBadAt n

def FindsCollision (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) : Prop :=
  ListCollision o.list ∨ (∃ n ∈ o.tree D d, DigestCollisionAt n) ∨ DaClaimCollision D d o
```

What "bad challenge" means is taken from leanVM's soundness proof. That proof follows a transcript round by round and calls a prefix *doomed* when, roughly, no candidate for the committed data satisfies all the claims made so far. When no valid execution can be extracted, the transcript is doomed as soon as the prover has committed, no later prover message changes that, and an accepted transcript is not doomed at the end. So some group of verifier challenges must take the transcript from doomed to not doomed, and for random challenges that is unlikely. With a real hash the challenges are computed by Keccak from the transcript, and a challenge is *bad* when it takes a doomed transcript out of doom.

The split between the first two games depends on the kind of challenge. leanVM's soundness argument reads each committed word only on its *listed* columns, those with an opening the list $L$ explains, and a candidate witness must agree with the word on enough listed columns. Without a collision, the run read on $L$ is the run read on any collision-free list $L' \supseteq L$ with fewer listed columns. So a bad algebraic challenge on $L$ is, on $L'$, a challenge at which some reading with fewer columns leaves doom, a set that the run read on $L'$ determines before the challenges are computed; this holds for every such $L'$, and for a fixed function there is no canonical largest one (`escapeInBadChallenges`), and that set's share of the challenges, discounted by the proof of work, is at most $2^{-128}$ (`badChallengesDensity`). Column queries are different: a prover that lists only the columns it opens is doomed before its query positions and not after them, with nothing wrong with Keccak. So a bad column query over a word whose whole Merkle tree is not in $L$ counts as an awareness break, together with any accepted Merkle opening that passes through an unlisted input.

## How it is proved

**One proof.** The core is a statement about a single proof with no probabilities in it: if the verifier accepts and leanVM's extractor, given only the list, returns no valid execution, then one of four events happened.

```lean
theorem singleProofCore (prog : LeanIsaProgram) (input : PublicInput) (π : Proof) (L : List Bytes)
    (hacc : Id.run (LeanVM.leanVmVerifier keccakF1600 prog input π) = true)
    (hext : ¬ ∃ t, Extraction.extract prog input (bytecodeWords prog)
      (listedAnswers keccakAnswers L) L π = some t ∧ ValidExecution prog input t) :
    Unlisted prog input keccakAnswers keccakPermAnswers L π ∨
      Collision prog keccakAnswers L ∨
      IncompleteQueryEscape prog input keccakAnswers keccakPermAnswers L π ∨
      WitnessEscape prog input keccakAnswers keccakPermAnswers L π
```

The four events are an unlisted hash input, a collision among the listed inputs, a bad column query over a word the list leaves incomplete, and every other bad challenge. The first and third make up the awareness game, the fourth is the witness game.

**The tree.** In the recursive setting the program is leanVM's aggregation program, the *guest*. A node of the tree has a statement, a list of signature claims and a data-availability claim, and its witness holds raw signatures, a data matrix and child nodes with their own statements and proofs. The tree extractor repeats the single-proof extraction level by level: at a node it runs leanVM's extractor on the list to get an execution of the guest, runs the decoder program on that execution to read off the node's witness, and continues with the witness's children.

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

It is an ordinary computable function of the adversary's output: no randomness, no search and no rewinding.

**The main lemma.** Knowledge soundness of the recursion is the same bound as the theorem's, on a stronger event: the root is accepted and the extracted tree is not *good*. Good means that every node's decoded witness satisfies leanVM's relation for the statement its parent gave it: every signature claim is backed by a raw signature that verifies or is passed to a child, the data-availability claim is opened here, empty or passed to a child, every child's proof is accepted, and the children's claims about the program are folded correctly into the node's own.

```lean
theorem recursionKnowledgeSoundness (D : Cost.MachineProgram) (hG : GuestKnowledgeSoundness D)
    {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (d : ℕ) :
    μ.toOuterMeasure {ω | RootAccepted (A ω).statement (A ω).proof (A ω).daRoot ∧
        ¬ TreeGood ((A ω).tree D d)} ≤
      Adv.aware μ A D d + Adv.witnessCI μ A D d + Adv.batchCI μ A D d + Adv.collision μ A D d
```

It is proved for every decoder program `D` that satisfies leanVM's guest soundness statement, the hypothesis `hG`. The theorem at the top is this lemma at leanVM's own decoder, for which leanVM proves `hG`, followed by the step from a good tree to the root's claims. That step is where the two other events enter: a node's DA claim whose digest equals the expected one without being the claim the outer verifier derives is a collision, and a matrix that opens the derived claim with a row that is not a codeword breaks the membership game.

## The extractor's running time

leanVM's formalization has a cost machine: a small functional language whose steps are priced in 64-bit word operations, with programs of bounded size that run within a budget. leanVM's single-proof extractor and its witness decoder are programs of it, with proved prices. The tree extractor runs both at every node: the extractor on the node's statement digest, its proof and the Keccak-256 evaluations at the listed inputs, and the decoder on the execution the extractor returns. The extractor program is leanVM's own, entered at the point where it has already turned hash queries into hash evaluations.

For an adversary's list $L$ and a tree of depth $d$, the runs of the two programs cost at most

```math
\frac{16^{d+1} - 1}{15} \cdot \Big(\mathsf{ExtractorBudget}\big(2^{30}\text{ rows}, |L|\big) + \mathsf{DecoderBudget}\big(2^{35}\text{ steps}, 2^{30}\text{ words}\big)\Big)
```

word operations. In Lean:

```lean
theorem nodeExtractionComputed (L : List Bytes) (s : NodeStatement) (π : Proof) :
    nodeExtractionRun compiledEvaluationsExtractor L s π = nodeExecution L s π

theorem extractorRunningTime (L : List Bytes) (d : ℕ) (s : NodeStatement) (π : Proof) :
    (extractTree compiledGuestWitnessDecoder L d s π).length ≤ maxTreeNodes d ∧
      treeRunsBudget compiledGuestWitnessDecoder L d s π ≤
        maxTreeNodes d * (nodeExtractorBudget L + nodeDecoderBudget)
```

The first theorem says that the extractor program computes exactly the execution the tree extractor uses at each node, within the budget `nodeExtractorBudget L`, leanVM's extractor budget at the largest stack its verifier admits ($2^{30}$ rows) and at the list's length. The second says that a tree of depth $d$ has at most `maxTreeNodes d` $= (16^{d+1} - 1)/15$ nodes, because leanVM's guest soundness gives every decoded node at most 16 children, and every execution leanVM's extractor returns is one guest soundness speaks about. It also says that the budgets of all runs behind the tree add up to at most that many nodes times `nodeExtractorBudget L + nodeDecoderBudget`, where the decoder's budget is leanVM's at $2^{35}$ steps and $2^{30}$ words of memory, the largest an extracted execution has.

For a list of $2^{20}$ inputs, a node's extractor budget is $2^{82} + 2^{54.1}$ word operations, the first term being leanVM's worst-case price for list decoding at the largest stack, and its decoder budget is about $2^{56.3}$. A tree of depth 2 has at most 273 nodes, about $2^{90.1}$ word operations in all.

These two theorems count the runs and leave out the work between them. A second statement counts it, for the tree extractor written as one program of the cost machine. The program contains leanVM's compiled extractor and decoder and calls them at each node. The rest is compiled with leanVM's compiler: the guest's seed and the Keccak-256 evaluations at the listed inputs, computed once; at each node, the statement's digest, the copy of the execution's memory into the decoder's input, and the node's children. Keccak-256 over bytes is compiled on top of leanVM's compiled Keccak-f[1600]. In Lean:

```lean
theorem treeExtractorRunningTime (L : List Bytes) (d : ℕ) (s : NodeStatement) (π : Proof) :
    (Cost.outputWithin TreeProgram.treeExtractorProgram treeExtractorSizeBound
        (treeExtractorBudget L d s) (encodeTreeExtractorInput L d s π)).bind decodeTree =
      some (extractTree compiledGuestWitnessDecoder L d s π)
```

The program's input is the guest program, the list, the depth, the root statement and its proof. Its size, 473982, is within `treeExtractorSizeBound`, the sum of leanVM's two size bounds. Its output, parsed, is the tree the extractor defines. The budget `treeExtractorBudget L d s` has four parts: the seed; the listed evaluations, at most four blocks of Keccak-256 per input; the root statement's digest at the root statement's size; and `maxTreeNodes d` times a node's budget. A node's budget is the two budgets above, plus the digest of a statement that a decoded witness can hold (at most $2^{30}$ claims and 24 deferred cells), the memory copy, and a constant and a term in the limbs of $d$ for building the tree. Each Keccak-256 call is priced per block of 136 bytes, at most 774000 for a block, of which leanVM's Keccak-f costs 335259. The root statement's size enters because the program hashes the root statement. Every other statement is read off a decoded witness.

For a list of $2^{20}$ inputs, a node's budget is $2^{82} + 2^{56.6}$ word operations. The seed adds $2^{38.5}$ and the listed evaluations $2^{41.6}$. A tree of depth 2 costs about $2^{90.1}$ word operations in all.

## A bound with a number for fresh messages

The theorem bounds the failure probability by five advantages, and that they are small for Keccak is an assumption stated in words. A bound with a number needs a hypothesis on Keccak, and for a fixed hash without a salt no such bound holds for every program: a program can have an accepted proof of a false statement written into it. A statement's digest is the public input of its proof, so a statement that lists a claim on a message chosen at random after the program is fixed has a salted transcript. For such claims there is a bound with a number.

Take a program $\mathcal{A}$ of leanVM's cost machine, of size at most $s$, run within budget $t$ on a uniformly random leanXMSS message $\rho$. A DA root is *fresh* when it reaches $\rho$ through the listed inputs: it is the Keccak-256 digest of a listed input that contains $\rho$'s bytes, or that contains a digest that reaches $\rho$. A matrix with $\rho$ in a cell has such a root when the inputs of the cell's Merkle path are listed. A statement *carries* $\rho$ when it lists a claim on $\rho$, or when its DA digest is the one the outer verifier expects for a fresh DA root. The *attempts* at an output are $t/t_K + 12674\,N$, where $N$ is the number of nodes of its extracted tree (distinct as statement and proof) that carry $\rho$, and $\bar{a}$ is their mean over $\rho$. Under the hypothesis below, the probability that the root is accepted while one of its leanXMSS or leanSPHINCS claims on $\rho$ has no signature in the tree and does not sit at the frontier, or its DA root is fresh and not held by the tree, is at most

```math
\mathsf{Adv}^{\text{aware}}_{\mathcal{A}} + \mathsf{Adv}^{\text{collision}}_{\mathcal{A}} + \kappa \cdot \bar{a} \cdot \big(2^{-128} + 17 \cdot 2^{-191} + (2^{14} - 1) \cdot 2^{-192}\big) + 3\,s\,t \cdot 2^{-256},
```

where $t_K = 335259$ is the cost of leanVM's compiled Keccak-f in the machine's prices. In Lean:

```lean
theorem freshMessageSoundness (d s t : ℕ) (κ : ℝ≥0∞)
    (hZT : FreshZeroTesting compiledGuestWitnessDecoder d κ s t) (A : Cost.MachineProgram) :
    saltProb A s t (FreshClaimBroken compiledGuestWitnessDecoder d) ≤
      Adv.aware uniformMessage (outputOn A s t) compiledGuestWitnessDecoder d +
        Adv.collision uniformMessage (outputOn A s t) compiledGuestWitnessDecoder d +
        κ * expectedAttempts compiledGuestWitnessDecoder d A s t *
          (2⁻¹ ^ 128 + 17 * 2⁻¹ ^ 191 + (2 ^ 14 - 1) * 2⁻¹ ^ 192) +
        3 * (s : ℝ≥0∞) * t * 2⁻¹ ^ 256
```

The hypothesis, `FreshZeroTesting`, says that for every such program three events have small probability over $\rho$, with no collision among the listed inputs: a challenge of a proof whose statement carries $\rho$ leaves doom; a node that carries $\rho$ and has a child that carries $\rho$ has a bad batching challenge; a node's matrix opens the claim the outer verifier derives from a fresh DA root while a row is not a codeword. Each is bounded by $\kappa$ times the mean attempts $\bar{a}$ times the density of bad challenges, plus $s\,t \cdot 2^{-256}$. The attempts count the program's budget in Keccak-f evaluations and the verifier's own permutation calls on the proofs that carry $\rho$. $\kappa$ is the factor by which a program may beat $t/t_K$ evaluations: programs that compute Keccak-f below leanVM's compiled price, or that share work between attempts. The bound is vacuous for $\kappa$ near $2^{128}/\bar{a}$. The verifier's calls are counted on the output because the listed data does not bound the number of such proofs: a node's execution runs the memory image that its own proof's layout places in the decoded stack, so one listed stack holds as many memory windows as there are placements, each with its own child proofs. The number is at most the tree's size, so $\bar{a} \le t/t_K + 12674 \cdot (16^{d+1} - 1)/15$ (`expectedAttemptsDepth`), and $\bar{a} \le t/t_K + 12674\,N$ where no output has more than $N$ such nodes. The densities are leanVM's certificate's escape bound per group of challenges, which leanVM proves to be at most $2^{-128}$, $17 \cdot 2^{-191}$ for the batching, and for the membership test the largest share of challenges at which a row that is not a codeword passes, at most $(2^{14} - 1) \cdot 2^{-192}$ by leanDA's count. These are the witness, batching and membership games restricted to salted transcripts, and the hypothesis is modelled on zero-testing [LS24, FS26] (see `docs/games.md`), and the module docstring of `RecursionStatement/Fresh.lean` describes the scenarios it is shaped against.

What is salted: a statement's digest is its proof's public input, so every challenge of a proof whose statement carries $\rho$ depends on $\rho$; the batching absorbs the children's statement digests; the membership challenge and the expected DA digest are computed from the DA root. The extraction does not read a DA matrix's Merkle tree through the list, since the matrix is part of the decoded witness and the guest program hashes it, so the list enters the DA part only to say which roots are fresh.

Awareness and collisions stay advantages. Awareness is a knowledge assumption on provers, which no experiment can refute. The collisions among Merkle nodes and listed inputs do not absorb the statement, so the salt does not reach them, and a fixed hash admits no bound for every program without one; the collision between a node's DA claim and the derived one is counted with them. The proof follows a broken claim down the tree: at each node that carries it, the node's proof has an event, or the claim is held by a signature or a matrix, or it is passed to a child that carries it and whose proof is accepted unless the node's batching challenge is bad. A matrix that holds the DA claim opens the derived claim, with codeword rows or a bad membership challenge, or opens another claim with the same digest, a collision.

## How rare the events are for an ideal hash

The five advantages are assumptions about Keccak. As evidence that they are reasonable, each game is bounded in leanVM's random-permutation model, where Keccak-f[1600] is a uniformly random permutation that the adversary queries in both directions. The adversary makes $Q_A$ permutation queries and outputs $N$ records of the event's kind, for example $N$ proofs, and the bound is on the probability that the event holds at any of them.

Awareness and witness correlation intractability together, with $Q = Q_A + 12674\,N$ and $Q' = Q_A + 12674 \cdot 2^{30} \cdot N$:

```math
Q \cdot 2^{-128} \;+\; 9\,Q^2 \cdot 2^{-256} \;+\; Q'^2 \cdot 2^{-508}
```

Batching correlation intractability at nodes with fewer than $M$ children, where $Q_B$ is the number of queries of one batching check and $Q = Q_A + N\,Q_B$. leanVM's guest soundness gives every decoded node at most 16 children, so every node of the tree is covered with $M = 17$:

```math
Q \cdot \max(M, 1) \cdot 2^{-191} \;+\; 5\,Q^2 \cdot 2^{-256} \;+\; \big(Q_A + N\,Q_B \cdot 2^{32}\big)^2 \cdot 2^{-508}
```

Collision, in three parts. A collision among the listed inputs, for programs whose encoding has at most $b$ bytes:

```math
5\,(Q_A + N)^2 \cdot 2^{-256} \;+\; \big(Q_A + N\,(\lfloor b/136 \rfloor + 1)\big)^2 \cdot 2^{-508}
```

A collision between statement digests, for statements whose encodings have at most $b$ bytes:

```math
5\,(Q_A + 6N)^2 \cdot 2^{-256} \;+\; \big(Q_A + 6N\,(\lfloor b/136 \rfloor + 1)\big)^2 \cdot 2^{-508}
```

A collision between two different DA claims:

```math
5\,(Q_A + 2N)^2 \cdot 2^{-256} \;+\; (Q_A + 2N)^2 \cdot 2^{-508}
```

Membership correlation intractability, for $N$ matrices of at most 1024 rows, with $Q = Q_A + 263171\,N$ and $Q' = Q_A + 2229251\,N$, the queries and the permutation calls of committing to a matrix and deriving its challenge:

```math
Q \cdot 2^{-178} \;+\; 65\,Q^2 \cdot 2^{-256} \;+\; Q'^2 \cdot 2^{-508}
```

Every node of the tree with a bad membership challenge gives such a record at Keccak.

In each bound the first terms come from leanVM's analysis against a random oracle, $2^{-128}$ per query being the soundness error of its proof system, and the last term is the price of moving from random oracles to the random permutation underneath Keccak. The number of records enters only through the queries needed to check them, never as a factor in front.

leanVM's proof system proves Keccak-f[1600] in two segments of twelve rounds and commits to the input states and to the states between the segments. `SplitGroupEscape` (`RecursionStatement/Split.lean`) is a bound for tests that read the two segments. The permutation is $V \circ U$ for two independent uniform permutations, the adversary makes $Q$ queries to $U$, $V$ and their inverses, the list is the Keccak-256 inputs read off its queries, and the test is a family of doom predicates on histories that may read both halves, at most $w$ of their answers per group, with sparsity $\delta$. The event is a group escape on the accepted listed history: a boundary in doom whose group ends outside it. With $k$ the blocks of the program's IV, $v = 12674$, $n = Q + 2k + 2v$ and $M = n + w + 2(v + 1) + 2$, its probability is at most

```math
\min\Big(1,\; (Q + v)\,\delta \;+\; \epsilon_{\mathrm{ord}}(n) \;+\; (Q + v)\,(v + 1)\Big(\frac{2M}{2^{1600} - M} + \frac{M}{2^{576}}\Big)\Big),
```

where $\epsilon_{\mathrm{ord}}(n) = \frac{2n^2}{2^{1600} - n} + \frac{2^{1600}}{2^{1600} - n}\big(\frac{3n^2 + 2n}{2^{512}} + \frac{8n^2 + n}{2^{256}}\big)$ bounds the half queries meeting in the middle, repeating a capacity or predicting a digest. For leanVM's guest $k = 493448$, and `guestSplitGroupEscape` states the bound for any test family of the guest with $w = 2^{37}$ and $\delta = 2^{-128}$. The theorem bounds group escapes, not acceptance, and it is about ideal halves, not about Keccak. It takes the test as a parameter. leanVM's own doom is such a test, with $w = 0$ and $\delta = 2^{-128}$ (`certTest`), so the bound holds for an accepted proof whose listed history has a group leaving leanVM's doom, and for the witness escape at $V \circ U$ with the list read off the half queries (`certSplitGroupEscape`, `witnessEscape_split`).

`Seg.doomAt` (`RecursionStatement/Seg/`) is this repository's doom at two segment functions: leanVM's executable doom with every read of a segment's output on a candidate's row taken from two functions in place of the segments, equal to leanVM's doom at Keccak's segments. The reads are the derived output lanes, the comparison of the first segment with the committed middle state, and the start of the Keccak reduction. It reads the two functions only at the committed rows of the candidates of the stack's word, the input of each segment at each step of the `KECCAK` table, at most $2^{37}$ states (`segmentKeysBound`). These states are computed from the history at a boundary, before the challenges of its group, and along the group the doom reads the functions nowhere else (`segmentDoomReadsKeys`). At Keccak's segments it is leanVM's doom on reachable histories (`segmentDoomDecides`). After the first product read of the Keccak reduction it is the guard checked at the start of the public input, which reads the two functions, together with leanVM's doom (`segmentDoomAfterProduct`). With the halves $U$ and $V$ as the two functions it is a group test with $w = 2^{37}$ (`Seg.splitTest`, `leanVmSplitTest`). At Keccak's own halves, its two twelve-round segments, which are permutations of the state whose composition is Keccak-f[1600] (`keccakTables`, `keccakTablesHalves`), the test is leanVM's doom on reachable histories (`splitDoomDecides`).

Its groups are sparse at any two functions, bijective or not: from a doomed reachable boundary, the probability over the group's challenges that the group ends outside this doom, discounted by the proof of work before it, is at most $2^{-128}$ (`segmentDoomSparse`). So the doom at two segment functions is sparse over uniform challenges when the two halves of Keccak-f[1600] inside it are replaced by arbitrary functions, and with $U$ and $V$ in their place the bound above holds for the doom at the halves with $w = 2^{37}$ (`splitDoomSparse`, `guestHalvesSplitEscape`). At functions other than Keccak's segments a prover move can leave it, so these bounds are on group escapes and give no bound on acceptance at $V \circ U$. The proof is leanVM's specification of the verifier with the stack's root, the bus, the table sumcheck, the public input and the start of the Keccak reduction restated on the candidates' columns at the two functions, each group charged as leanVM charges it. The proof does not ask prover moves to keep this doom, which after the first product read of the Keccak reduction is leanVM's doom together with the guard checked at the start of the public input: the specification bounds groups and has no rule for prover moves (`GroupSpec`), and after `committed` it continues with leanVM's specification of the reduction, whose bounds on groups hold from any start.

## What the theorem rests on

- **Lean's kernel and its three standard axioms.** There is no `sorry` and no `native_decide`, and the final file checks the axioms of the theorem and of the lemmas behind it.
- **leanVM's formalization as the model.** The verifier, the extractor, the guest program and the relation a node must satisfy are leanVM's definitions. Whether they match the deployed Rust code is a question for that formalization, which compares itself against the implementation on test vectors.
- **leanVM's proofs, rebuilt here.** This project's build checks leanVM's proof of guest soundness along with its own. "leanVM's formalization" in this repository is the pinned [fork branch](https://github.com/mitschabaude-bot/leanVM/tree/zks/split) ([its changes](https://github.com/mitschabaude-bot/leanVM/compare/e4dcb8d54...zks/split)), leanVM's formalization with five changes: one large kernel check split into twelve, so that it builds in 12 GB of memory; the guest program's limit of 16 children added to what its guest soundness statement gives; its soundness argument reading committed words on their listed columns; its compiled extractor entered where the hash evaluations are already computed, with its price; and its last step from an accepted run to an escape stated for any doom predicate, with leanVM's own as an instance. The games use its `leanVmCert`, whose state function reads committed words on their listed columns.
- **Awareness is an assumption about provers.** Its events are an unlisted hash input and a bad column query over a word the list holds only in part, and no experiment can refute it. Every other bad challenge, over any list, is in the witness game.
- **The witness game can be decided by list decoding.** A referee program decides from the adversary's output, on a list without a collision, whether the witness game is won, with a proof that it agrees with leanVM's doom, and `witnessCIRefereeRunningTime` bounds a hand-written counted copy of it, proved to compute the same value, by `refereeBudget`: one step is a tick of that copy, at prices set in this repository for field operations, Keccak rounds and fixed-size helpers, and the parts taken from leanVM's compiled programs (the tree, Keccak-f[1600], the stack's list decoder, the pruning in the WHIR levels' list decoding) are priced at their proved budgets in the cost machine's word operations, so the budget is not the running time of a program of the cost machine. The budget is a sum over the extracted tree whose terms depend on the decoded child proofs' openings and statements, and its dominant term is the WHIR list tests, which compare every pair of the at most $2^{25}$ messages decoded at a level, about $2^{152}$ steps per evaluation of doom and $2^{168.6}$ per node: a worst-case price proved for the counted copy, not an estimate of the time a run takes. The referee decides the witness game, and its proved budget is too large for it to count as an efficient test of the assumption.
- **The ideal-model bounds are evidence, not part of the theorem.** They bound each game separately. There is no statement about the whole tree against an ideal hash, because the tree's statements are about a guest that computes the real Keccak.
- **The child count comes from leanVM's guest soundness.** The batching bound covers every node of the tree because the guest soundness statement gives every decoded witness at most 16 children, the guest program's own range check, a statement of the pinned fork branch.
- **Signatures below the extraction depth are not recovered.** Extraction stops at a chosen depth $d$, and a claim that a node at that depth passes further down is reported as passed down, not as backed by a signature.
- **Data availability as leanDA defines it.** Where `DaHeld` holds through a node's matrix, the cells the DA root commits to are a codeword of leanDA's erasure code, the encoding of one payload per row (`daMatrix_encodes`). `DaHeld` gives a matrix whose Merkle commitment is the DA root, with codeword rows. That the root binds the matrix, for the real Keccak, is collision resistance of leanDA's commitment (`LeanDa.commitCells`), which is not one of the five games: the collision game covers the listed inputs, the statement digests and the DA-claim digests, and the DA tree is not read through the list. leanDA's position binding in the random-permutation model, a theorem of leanDA's formalization not restated here, is evidence for it.

Completeness, that honest proofs are accepted, is part of leanVM's formalization and is not treated here.

## Reading the code

Statements and proofs are kept apart, as in leanVM's formalization. `RecursionStatement/` contains only definitions and the end statements, and reads top-down. `Recursion/` contains the proofs, and its last files check the end theorems against their statements.

| Where | What |
|---|---|
| `RecursionStatement/Events.lean` | The events of one proof. |
| `RecursionStatement/Tree.lean` | The tree adversary, the tree extractor, and what a good tree and an accepted root are. |
| `RecursionStatement/Games.lean` | The five games, their advantages and the witness game's referee. |
| `RecursionStatement/Aggregation.lean` | The statement of the theorem, with the decoder as a parameter. |
| `RecursionStatement/Cost.lean` | The statements on the extractor's running time: the runs at each node, with the two programs as parameters, and the tree extractor as one program with its budget. |
| `RecursionStatement/Fresh.lean` | The bound with a number for claims on a fresh message, and its hypothesis on Keccak. |
| `RecursionStatement/Generic.lean`, `Ideal.lean` | The games against an ideal permutation, one bound per game. |
| `RecursionStatement/Check.lean`, `Doom.lean`, `Doom/` | leanVM's doom as a program, the parts of the referee. |
| `RecursionStatement/RefereeCost.lean`, `Count.lean`, `Count/` | The referee's running time: the counting model, the counted referee and its budget. |
| `Recursion/Tree.lean`, `Recursion/Aggregation.lean` | The main lemma and the step to the root's claims. |
| `Recursion/Fresh.lean` | The bound for fresh messages: a broken claim gives an event at a node that carries it. |
| `Recursion/Cost.lean` | The running time: each node's extraction as a run, the decoder's budget, and the node count. |
| `Recursion/TreeProgram/` | The tree extractor as one program: its compiled functions, their prices, and that its output is the tree. |
| `Recursion/Count.lean`, `Recursion/Count/` | The counted referee computes the referee within its budget. |
| `RecursionStatement/RootGuard.lean`, `Recursion/RootGuard.lean`, `Recursion/HashReads.lean` | Every commitment's root is absorbed before the challenges that follow it, and the games read Keccak only where the verifier's runs do. |
| `docs/games.md` | The five games in detail, with the argument for each assumption. |
| `docs/report.pdf`, `docs/report.tex` | A short report in the style of a paper. |
| `Recursion/Theorems.lean`, `Recursion/IdealTheorems.lean` | The theorems for leanVM's verifier and aggregation program, checked against their statements, with the axiom checks. |
| `RecursionStatement/Split.lean`, `SplitGuest.lean`, `Recursion/Split/` | The bound on group escapes for a permutation split in two halves, and its proof. |
| `RecursionStatement/Seg/`, `Recursion/Seg/` | leanVM's doom with the two segments of Keccak-f[1600] as parameters, the states at which it reads them, the bound on its groups, and its proofs. |

## Building

leanVM's proofs need a lot of memory, so the build goes through leanVM's own build script, which admits modules by the memory they need, here under a 12 GB cap. A first build takes several hours.

```sh
lake exe cache get
systemd-run --user --scope -p MemoryMax=12G -- python3 -I .lake/packages/lean-vm/formal/lake-build.py . --no-scope --mem 10
```

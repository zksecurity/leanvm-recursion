# leanVM recursion

A Lean 4 theory of recursive signature aggregation in [leanVM](https://github.com/leanEthereum/leanVM), with Keccak as a fixed function and not a random oracle. Its theorem is about the Lean model of leanVM's verifier and aggregation program. It bounds the probability that a root proof is accepted while a signature or data-availability claim on a uniformly random message is not held by the tree of proofs extracted from the adversary's output, and the output breaks neither collision resistance of Keccak-256 nor a game for a knowledge assumption on the prover. The bound has a number in it and holds under one hypothesis on Keccak, a quantitative form of correlation intractability. The tree is extracted to a chosen depth $d$, and a claim handed to a node below that depth is not covered.

leanVM is a minimal hash-based zkVM for post-quantum Ethereum. Its main job is aggregation: one proof attests to a batch of signatures, and proofs are verified inside further proofs, so that a single root proof stands for a whole tree. leanVM comes with its own [Lean formalization](https://github.com/leanEthereum/leanVM/tree/main/formal), which proves that one proof is knowledge sound when Keccak is modelled as a random permutation. This project imports that formalization as a dependency and adds the step from one proof to the tree. A [short report](docs/report.pdf) summarizes the work in the style of a paper.

## The theorem

The adversary is a program $\mathcal{A}$ of leanVM's cost machine. It is run within a budget $t$ on a uniformly random leanXMSS message $m$ and outputs four things: a root statement, a root proof, the data-availability (DA) root it presents with them, and the list $L$ of Keccak-256 inputs it computed. From that output a fixed, computable extractor recovers a tree of proofs and witnesses down to a depth $d$ (`depth` in Lean); it reads each node's witness out of an execution with leanVM's compiled guest witness decoder. If Keccak satisfies the hypothesis below for a cost $c_K$ of one Keccak-f evaluation, then

```math
\Pr_{m}\big[\,\text{root accepted} \,\wedge\, \text{a claim on } m \text{ not held} \,\wedge\, \text{no awareness break} \,\wedge\, \text{no collision}\,\big] \;\le\; e_{d,t} \cdot \big(2^{-128} + 2^{-177}\big) + 3\,|\mathcal{A}|\,t \cdot 2^{-256},
```

where $e_{d,t} = t/c_K + 12674 \cdot (16^{d+1} - 1)/15$ counts the Keccak-f evaluations in play and $|\mathcal{A}|$ is the program's size. In Lean:

```lean
theorem aggregationSoundness (keccakCost : ℕ)
    (hKeccak : ∀ (A : Cost.MachineProgram) (depth budget : ℕ),
      Pr[message | ∃ o ∈ A.treeOutput budget message, EscapeOnMessage depth message o] ≤
          keccakEvaluations keccakCost depth budget * roundError + A.size * budget * 2⁻¹ ^ 256 ∧
      Pr[message | ∃ o ∈ A.treeOutput budget message, BadBatchingOnMessage depth message o] ≤
          keccakEvaluations keccakCost depth budget * batchingError + A.size * budget * 2⁻¹ ^ 256 ∧
      Pr[message | ∃ o ∈ A.treeOutput budget message, BadMembershipOnMessage depth message o] ≤
          keccakEvaluations keccakCost depth budget * membershipError + A.size * budget * 2⁻¹ ^ 256)
    (A : Cost.MachineProgram) (depth budget : ℕ) :
    Pr[message | ∃ o ∈ A.treeOutput budget message,
        RootAccepted o.statement o.proof o.daRoot ∧ ¬ MessageClaimsHeld depth message o ∧
        ¬ BreaksAwareness depth o ∧ ¬ FindsCollision depth o] ≤
      keccakEvaluations keccakCost depth budget * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        3 * A.size * budget * 2⁻¹ ^ 256
```

`AggregationSoundness` in `RecursionStatement/Aggregation.lean` is this statement, and `Recursion/Theorems.lean` proves it.

**The adversary and the probability.**

- `Pr[message | E]` is the probability that a uniformly random message has the property `E`.
- `A.treeOutput budget message` is the program's output on the message: `A` run on the message, its output if the run's price is at most the budget, parsed as a tree output. It is `none` when the run does not finish within the budget or the output does not parse, so `∃ o ∈ A.treeOutput budget message, E` says that the run gives an output `o` with the property `E`.
- `A.size` counts one per node of the program's function bodies, and a number literal by its 64-bit limbs.

**The hypothesis**, `hKeccak`, is the assumption on Keccak that the number rests on. It quantifies over every program, depth and budget, and bounds three events, each with no collision among the listed inputs, by the Keccak-f evaluations in play times the error of a challenge, plus $|\mathcal{A}|\,t \cdot 2^{-256}$. Its one parameter is `keccakCost`.

- A statement *carries* the message (`CarriesMessage`) when it lists a claim on the message, or when its DA digest is the one the outer verifier expects for a DA root that depends on the message, and not the zero digest.
- A DA root *depends on* the message when it reaches the message through the listed inputs (`ReachesMessage`): it is the Keccak-256 digest of a listed input that contains the message's bytes, or that contains a digest that reaches the message. A matrix with the message in a cell has such a root when the inputs of the cell's Merkle path are listed.
- `EscapeOnMessage` is an escape at a node that carries the message: a bad group of challenges in that node's proof.
- `BadBatchingOnMessage` is a bad batching challenge at a node that carries the message and has a child that carries it.
- `BadMembershipOnMessage` is a bad membership challenge for a DA root that depends on the message: a node's matrix opens the claim the outer verifier derives from the root, while a row is not a codeword.
- `keccakCost`, written $c_K$, is the least number of steps of the cost machine in which the adversary evaluates Keccak-f. A smaller value is a weaker hypothesis and a weaker bound; at $c_K = 1$ the hypothesis counts one evaluation per step. leanVM's compiled Keccak-f costs at most 335259 (its `keccakF_cost`), so a value above that is not believable.
- `keccakEvaluations keccakCost depth budget` is $t/c_K + 12674 \cdot$ `maxTreeNodes depth`, the Keccak-f evaluations in play: those the program can pay for, and the verifier's on the proofs of a tree of depth $d$, at most 12674 permutation calls on each of at most `maxTreeNodes depth` $= (16^{d+1} - 1)/15$ nodes (`extractorRunningTime`).
- `roundError`, `batchingError` and `membershipError` are the errors of the three places where Keccak computes a challenge: a group of challenges in leanVM's round-by-round soundness proof, the challenges that combine the claims of child proofs, and the challenge derived from a DA root. Each bounds the probability that a uniformly random challenge is bad.
- `A.size * budget * 2⁻¹ ^ 256` is the price of answers stored in the program: a program of size $|\mathcal{A}|$ can contain winning outputs for about $|\mathcal{A}|$ messages, found beforehand.
- The bound is vacuous when the Keccak-f evaluations in play reach $2^{128}$.

The hypothesis separates what is proved from what is assumed.

- **Proved: the bad challenges are few.** That `roundError` is at most $2^{-128}$ is leanVM's round-by-round soundness theorem for its proof system (`leanVmCert_bound`), which contains its analysis of WHIR, of the sumchecks and of the proofs of work. That `batchingError` is $17 \cdot 2^{-191}$ is leanVM's theorem on its batching (`batchε_eq_pow`), and that `membershipError` is at most $(2^{14} - 1) \cdot 2^{-192}$ is leanDA's count. The hypothesis is stated with the three errors and the conclusion with their bounds, so these theorems are used in the proof. In the conclusion, $2^{-177}$ is the batching and membership errors, $17 \cdot 2^{-191}$ and $(2^{14} - 1) \cdot 2^{-192}$, rounded up (`batching_add_membership_le`).
- **Assumed: Keccak does not find them faster than by trying.** A uniformly random challenge is bad with probability equal to the error, so $e$ attempts with random challenges succeed with probability at most $e$ times the error. The hypothesis says that with Keccak's outputs in place of random challenges a program does no better than with the Keccak-f evaluations in play as attempts, up to the term for stored answers. For a random oracle this is a lemma. For a fixed function it is an assumption.

The hypothesis is stated for the events of leanVM's own proof system and not as a general property of Keccak. It is not expected to hold for every program: a program that contains Keccak-256 collisions can violate it (see "A limit of the hypothesis" below). It is modelled on zero-testing [LS24, FS26] (see [the five games](docs/games.md)). The module docstring of `RecursionStatement/Aggregation.lean` says where the message enters the challenges and describes the scenarios the hypothesis is shaped against.

**The event.**

- The root is accepted (`RootAccepted`) when three things hold.
  - leanVM's verifier, run with the real Keccak, accepts the root proof for the root statement.
  - The statement's deferred claim on the guest bytecode holds, a check the outer verifier makes itself.
  - The statement's DA digest is the one the outer verifier expects for the DA root. The outer verifier derives a membership challenge from the root with a Keccak sponge, as leanDA's `membership_challenge` does, and expects the digest of the root with that challenge. Without a DA root it expects the zero digest.
- The tree holds the root's claims on the message (`MessageClaimsHeld`) when two things hold in the tree extracted down to depth $d$.
  - Every leanXMSS or leanSPHINCS claim of the root statement on the message has a signature in the tree that verifies, or was passed down to depth $d$, where extraction stopped.
  - A DA root that depends on the message is held (`DaHeld`).
- The tree holds the DA root (`DaHeld`) when one of three things is the case.
  - Some node of the tree holds a matrix whose Merkle root is the DA root, which passes the membership test at the root's challenge, and whose rows are codewords of leanDA's Reed–Solomon code.
  - The claim was passed down to depth $d$.
  - The DA digest derived from the root is the zero digest. The guest reads a zero digest as no claim, so this case is in the definition. It needs a preimage of zero under Keccak-256, and nothing in the bound charges it.
- `BreaksAwareness` and `FindsCollision` are two of the five games described below. The event is that the output wins neither, so by a union bound the probability that the root is accepted and a claim on the message is not held is at most the theorem's bound plus the probabilities that the output wins the awareness game and the collision game.

**Why a uniformly random message.** For a fixed hash, no such bound holds for every program and every statement: a program can have an accepted proof of a false statement written into it. A message drawn after the program is fixed cannot be prepared for. A statement's digest is the public input of its proof, so the message enters every challenge of the proof of a statement with a claim on it.

**Why awareness and collisions are in the event.** Awareness is a knowledge assumption on provers. The collisions among Merkle nodes and listed inputs do not absorb the statement, so the message does not enter them. The collision between a node's DA claim and the derived one is counted with them.

## Why recursion needs its own theory

Soundness proofs for hash-based proof systems usually model the hash as a random oracle. The extractor, the algorithm that recovers a witness from a convincing prover, reads the log of the prover's oracle queries, because the Merkle trees the prover built are all in that log.

Recursion breaks this. A recursive proof proves the statement "the verifier accepted a child proof", and the verifier is a program that computes Keccak. A program cannot call an oracle, so the statement is about the actual Keccak function. Extracting the child's witness, and then its children's, needs extraction for proofs checked with the actual Keccak, and there is no query log to read.

So the adversary gives one more output: the list $L$ of the Keccak-256 inputs it computed. The extractor is leanVM's own extractor, reading only $L$ and Keccak's values on it. Keccak is a fixed function throughout. If the verifier accepts and extraction from $L$ does not deliver, one of five events happened: four on Keccak's outputs, and one, awareness, on what the prover knows.

## The five games

Each game is a property of the adversary's output, and the adversary wins it when the property holds. An accepted root whose claims the extracted tree does not hold wins at least one of them, for every output and with no hypothesis (`applicationSoundness`). The theorem uses the games in two ways. Awareness and collision are in the bounded event: the theorem bounds the probability of an accepted root with a claim on the message not held and neither game won. The three correlation-intractability games are what the hypothesis bounds, where the message enters the challenges. [The five games](docs/games.md) describes each one in detail: what the adversary has to do to win, why we believe that is hard for a secure hash function, and what is proved and what is argued.

| Game | The adversary wins when, at some proof in the extracted tree, … | The assumption behind it | In the theorem |
|---|---|---|---|
| Awareness | the verifier relies on a hash input that is missing from $L$, or its column queries come out bad for a word that $L$ holds only in part | A prover knows the hash inputs behind its proofs. | not won, in the event |
| Witness correlation intractability | any other Keccak challenge comes out bad for the witness: an algebraic challenge, or a column query over words whose whole Merkle trees are in $L$ | Keccak's outputs do not land in a small set of bad challenges that was fixed beforehand. | hypothesis, error $2^{-128}$ |
| Batching correlation intractability | Keccak's challenge for combining the child proofs' claims comes out bad for those claims | The same, for the step that folds child claims into one. | hypothesis, error $17 \cdot 2^{-191}$ |
| Membership correlation intractability | the outer verifier's challenge for the DA root comes out bad for the matrix the root commits to: the matrix passes the membership test, but a row is not a codeword | The same, for the challenge derived from the DA root. | hypothesis, error $(2^{14} - 1) \cdot 2^{-192}$ |
| Collision | two different inputs have the same Keccak-256 digest | Keccak-256 is collision resistant. | not won, in the event |

In Lean the games are five one-line definitions over the extracted tree:

```lean
def BreaksAwareness (depth : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree depth, Unaware o.list n

def BreaksWitnessCI (depth : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree depth, EscapeAt o.list n

def BreaksBatchCI (depth : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree depth, BatchBadAt n

def BreaksMembershipCI (depth : ℕ) (o : TreeOutput) : Prop :=
  ∃ n ∈ o.tree depth, MembershipBadAt n

def FindsCollision (depth : ℕ) (o : TreeOutput) : Prop :=
  ListCollision o.list ∨ (∃ n ∈ o.tree depth, DigestCollisionAt n) ∨ DaClaimCollision depth o
```

**Doom and bad challenges.** What "bad challenge" means in the first two games is taken from leanVM's soundness proof. That proof follows a transcript round by round and calls a prefix *doomed* when, roughly, no candidate for the committed data satisfies all the claims made so far. When no valid execution can be extracted, the transcript is doomed as soon as the prover has committed, no later prover message changes that, and an accepted transcript is not doomed at the end. So some group of verifier challenges must take the transcript from doomed to not doomed, which we call an *escape*. For random challenges an escape is unlikely. With a real hash the challenges are computed by Keccak from the transcript, and a challenge is *bad* when it takes a doomed transcript out of doom.

**Listed columns.** leanVM's soundness argument reads each committed word only on its *listed* columns, those with a Merkle opening that the list $L$ explains. A candidate for the word must agree with it on enough listed columns. A longer list lists more columns, so doom depends on the list. The split between the first two games follows from this, and it depends on the kind of challenge.

**Algebraic challenges** are all challenges other than column queries, and their escapes belong to the witness game. For the witness game to be an assumption about Keccak, the bad challenges must form a small set that is fixed before Keccak computes the challenge. Two theorems say that they do. Take any list $L' \supseteq L$ without a collision.

- An escape on $L$ has its challenges in a set that the transcript, read on $L'$, determines before those challenges are computed (`escapeInBadChallenges`).
- That set is at most a $2^{-128}$ share of the challenges, after the discount for the proof of work before them (`badChallengesDensity`).

The set depends on $L'$, and for a fixed function there is no canonical largest list.

**Column queries** are different. A prover that lists only the columns it opens is doomed before its query positions are computed and not after them, with nothing wrong with Keccak. So a bad column query over a word whose whole Merkle tree is not in $L$ counts as an awareness break, together with any accepted Merkle opening that passes through an unlisted input.

## What is proved, assumed and not claimed

**Proved under the hypothesis on Keccak**, for the Lean model of leanVM on the pinned fork branch:

- the theorem (`aggregationSoundness`).

**Proved, with no hypothesis:**

- that an accepted root whose claims the extracted tree does not hold wins one of the five games (`applicationSoundness`);
- the extractor's running time (`extractorRunningTime`, `treeExtractorRunningTime`);
- that an escape at algebraic challenges lies in a set fixed before those challenges, relative to a larger list without a collision, and that the set's share is at most $2^{-128}$ (`escapeInBadChallenges`, `badChallengesDensity`);
- that a program, the *referee*, decides from the adversary's output whether the witness game is won (`leanVmDoomDecides`, `witnessCIReferee_iff`);
- that the referee's doom, written with Keccak's two halves as parameters, reads them only at states fixed before the challenges and keeps escapes as rare at any two functions (`segmentKeysBound`, `segmentDoomReadsKeys`, `segmentDoomSparse`, `splitDoomDecides`).

**Proved in an ideal model:**

- one bound per game in leanVM's random-permutation model (`idealTheorems`);
- a bound on escapes when the permutation is two independent random halves (`SplitGroupEscape`).

**Assumed about Keccak:**

- the hypothesis of the theorem: correlation intractability for the witness, batching and membership relations, with a number, on transcripts that absorb a uniformly random message;
- collision resistance of Keccak-256, which the theorem's event excludes;
- binding of leanDA's commitment, for what `DaHeld` means.

**A limit of the hypothesis.** The hypothesis is stated for every program, and a program can contain Keccak-256 collisions. With a few colliding DA cells written into it, one DA root has many openings, and once the challenge is known one of them passes the membership test with a row that is not a codeword. The message does not prevent this, because the Merkle and DA hashing does not absorb it. In the random-permutation model with precomputed advice such a program violates the hypothesis's membership bound for every message, by a paper argument ([notes/advice.md](notes/advice.md)). So the hypothesis is not expected to hold for every program, and the theorem bounds nothing where it fails. Finding such collisions is at least as hard as finding a Keccak-256 collision, so this is a limit of the statement and not an attack on leanVM.

**Assumed about provers:**

- awareness: the prover lists what it hashes. The theorem's event excludes awareness breaks, and no experiment can refute the assumption. The adversary of the theorem is everything that produced the tree. An aggregator that includes proofs made by others and lists only what it saw wins the awareness game, so the bound is about the joint system that holds all the Merkle trees.

**Not claimed:**

- a bound for claims on a message the program could prepare for: the theorem is about a message drawn after the program is fixed;
- agreement of the Lean model with leanVM's Rust code;
- completeness, that honest proofs are accepted;
- claims below depth $d$: $d$ is chosen by whoever applies the theorem, and extraction costs about $16^d$ node runs;
- a running time for the referee, and so an efficient way to check a win of the witness game;
- a bound for Keccak's own two halves, or a bound on acceptance when the permutation is split: the split bound is about ideal halves and about escapes.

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

The four events are an unlisted hash input, a collision among the listed inputs, a bad column query over a word the list leaves incomplete, and every other bad challenge. The first and third make up the awareness game, and the fourth is the witness game.

**The tree.** In the recursive setting the program is leanVM's aggregation program, the *guest*. A node of the tree has a statement, which is a list of signature claims and a data-availability claim. Its witness holds raw signatures, a data matrix and child nodes with their own statements and proofs. The tree extractor repeats the single-proof extraction level by level. At a node it runs leanVM's extractor on the list to get an execution of the guest, runs the decoder on that execution to read off the node's witness, and continues with the witness's children.

```lean
def treeNodes (L : List Bytes) :
    ℕ → ℕ → NodeStatement → Proof → List TreeNode
  | level, 0, s, π => [⟨level, s, π, nodeDecoding L s π⟩]
  | level, depth + 1, s, π => ⟨level, s, π, nodeDecoding L s π⟩ ::
      match nodeDecoding L s π with
      | some decoding => decoding.witness.children.flatMap fun child ↦
          treeNodes L (level + 1) depth child.statement child.proof
      | none => []
```

It is an ordinary computable function of the adversary's output: no randomness, no search and no rewinding.

**Every failure is one of the five events.** A tree is *good* when every node's decoded witness satisfies leanVM's relation for the statement its parent gave it:

- every signature claim is backed by a raw signature that verifies, or is passed to a child;
- the data-availability claim is opened at the node, is empty, or is passed to a child;
- every child's proof is accepted;
- the children's claims about the program are folded correctly into the node's own.

If the root is accepted, the tree is good, or an event of the awareness, witness, batching or collision game holds at one of its nodes (`treeSoundness`). The step from a good tree to the root's claims adds two events. A node's DA claim whose digest equals the expected one without being the claim the outer verifier derives is a collision. A matrix that opens the derived claim with a row that is not a codeword breaks the membership game.

```lean
theorem applicationSoundness (L : List Bytes) (depth : ℕ) (s : NodeStatement) (π : Proof)
    {daRoot : Option Digest} (h : RootAccepted s π daRoot) :
    (SignaturesHeld depth s (extractTree L depth s π) ∧
        DaHeld depth daRoot s (extractTree L depth s π)) ∨
      (∃ n ∈ extractTree L depth s π, NodeEvent L n) ∨
      DaClaimCollisionIn daRoot (extractTree L depth s π) ∨
      ∃ n ∈ extractTree L depth s π, MembershipBadAt n
```

`NodeEvent L n` is the disjunction of the events of the awareness, witness, batching and collision games at the node `n`. The statement has no probability in it. Its proof uses leanVM's guest soundness theorem for its compiled decoder (`compiledGuestKnowledgeSoundness`).

**The event is at a node that carries the message.** The hypothesis bounds bad challenges only where the transcript absorbs the message, so the proof follows a claim on the message that is not held down the tree. At an explained node the claim is backed by a signature or passed to a child whose statement lists it, and that child's proof is accepted unless the node's batching challenge is bad. A claim that is neither backed nor at depth $d$ therefore ends at a node that lists it and has an event of its own proof, or that passes it to a child and has a bad batching challenge (`xmss_claim_event`, `sphincs_claim_event`). The same holds for the digest of a DA root that depends on the message (`da_digest_event`).

**The bound.** An accepted root with a claim on the message not held is then an awareness break, a collision, or one of the three events of the hypothesis (`claimsNotHeld_cases`). The event excludes the first two, and the theorem is the union bound over the other three, with the three errors of the hypothesis replaced by their proved bounds (`roundError_le`, `batchingError_eq`, `membershipError_le`).

## The extractor's running time

leanVM's formalization has a cost machine: a small functional language whose steps are priced in 64-bit word operations, with programs of bounded size that run within a budget. leanVM's single-proof extractor and its witness decoder are programs of it, with proved prices. The tree extractor runs both at every node: the extractor on the node's statement digest, its proof and the Keccak-256 evaluations at the listed inputs, and the decoder on the execution the extractor returns. The extractor program is leanVM's own, entered at the point where it has already turned hash queries into hash evaluations.

**The runs at each node.** For an adversary's list $L$ and a tree of depth $d$, the runs of the two programs cost at most

```math
\frac{16^{d+1} - 1}{15} \cdot \Big(\mathsf{ExtractorBudget}\big(2^{30}\text{ rows}, |L|\big) + \mathsf{DecoderBudget}\big(2^{35}\text{ steps}, 2^{30}\text{ words}\big)\Big)
```

word operations. In Lean:

```lean
theorem nodeExtractionComputed (L : List Bytes) (s : NodeStatement) (π : Proof) :
    nodeExtractionRun compiledEvaluationsExtractor L s π = nodeExecution L s π

theorem extractorRunningTime (L : List Bytes) (depth : ℕ) (s : NodeStatement) (π : Proof) :
    (extractTree L depth s π).length ≤ maxTreeNodes depth ∧
      treeRunsBudget L depth s π ≤
        maxTreeNodes depth * (nodeExtractorBudget L + nodeDecoderBudget)
```

The first theorem says that the extractor program computes the execution the tree extractor uses at each node, within the budget `nodeExtractorBudget L`. That budget is leanVM's extractor budget at the largest stack its verifier admits, $2^{30}$ rows, and at the list's length.

The second theorem has two parts. A tree of depth $d$ has at most `maxTreeNodes depth` $= (16^{d+1} - 1)/15$ nodes, because leanVM's guest soundness gives every decoded node at most 16 children. And the budgets of all runs behind the tree add up to at most that many nodes times `nodeExtractorBudget L + nodeDecoderBudget`. The decoder's budget is leanVM's at $2^{35}$ steps and $2^{30}$ words of memory, the largest an extracted execution has.

For a list of $2^{20}$ inputs, a node's extractor budget is $2^{82} + 2^{54.1}$ word operations, the first term being leanVM's worst-case price for list decoding at the largest stack, and its decoder budget is about $2^{56.3}$. A tree of depth 2 has at most 273 nodes, about $2^{90.1}$ word operations in all.

**The whole extractor as one program.** The two theorems above count the runs and leave out the work between them. A second statement counts that work too, for the tree extractor written as one program of the cost machine. The program contains leanVM's compiled extractor and decoder and calls them at each node. The rest is compiled with leanVM's compiler: the guest's seed and the Keccak-256 evaluations at the listed inputs, computed once, and at each node the statement's digest, the copy of the execution's memory into the decoder's input, and the node's children. Keccak-256 over bytes is compiled on top of leanVM's compiled Keccak-f[1600]. In Lean:

```lean
theorem treeExtractorRunningTime (L : List Bytes) (depth : ℕ) (s : NodeStatement) (π : Proof) :
    (Cost.outputWithin TreeProgram.treeExtractorProgram treeExtractorSizeBound
        (treeExtractorBudget L depth s) (encodeTreeExtractorInput L depth s π)).bind decodeTree =
      some (extractTree L depth s π)
```

The program's input is the guest program, the list, the depth, the root statement and its proof. Its size, 473982, is within `treeExtractorSizeBound`, the sum of leanVM's two size bounds. Its output, parsed, is the tree the extractor defines. The budget `treeExtractorBudget L depth s` has four parts:

- the seed;
- the listed evaluations, at most four blocks of Keccak-256 per input;
- the root statement's digest, at the root statement's size, because the program hashes the root statement and reads every other statement off a decoded witness;
- `maxTreeNodes depth` times a node's budget.

A node's budget is the two budgets above, plus the digest of a statement that a decoded witness can hold (at most $2^{30}$ claims and 24 deferred cells), the memory copy, and a constant and a term in the limbs of $d$ for building the tree. Each Keccak-256 call is priced per block of 136 bytes, at most 774000 for a block, of which leanVM's Keccak-f costs 335259.

For a list of $2^{20}$ inputs, a node's budget is $2^{82} + 2^{56.6}$ word operations. The seed adds $2^{38.5}$ and the listed evaluations $2^{41.6}$. A tree of depth 2 costs about $2^{90.1}$ word operations in all.

## Checking a win of the witness game

A win of the collision game is a colliding pair, which anyone can check with two hash evaluations. A win of the witness game is an escape, and doom is defined by a quantifier over all codewords close to a committed word. So it is not clear from the definition that a win can be checked at all.

The *referee* is a program that takes the adversary's output and answers whether the witness game is won. It runs the tree extractor and, at every node, evaluates doom along the proof's transcript to look for an escape. It finds the codewords that doom quantifies over by list decoding, with leanVM's decoder. Its doom agrees with leanVM's definition (`leanVmDoomDecides`), and on a list without a collision it answers yes exactly when the witness game is won (`witnessCIReferee_iff`).

So a win of the witness game can be decided from the adversary's output. No running time is proved for the referee, and it is not claimed to be an efficient test of the assumption.

## How rare the events are for an ideal hash

The hypothesis, awareness and collision resistance are assumptions. As evidence that they are reasonable, each game is bounded in leanVM's random-permutation model, where Keccak-f[1600] is a uniformly random permutation that the adversary queries in both directions. The adversary makes $Q_A$ permutation queries and outputs $N$ records of the event's kind, for example $N$ proofs, and the bound is on the probability that the event holds at any of them.

These bounds are evidence and not part of the theorem. They bound each game separately. There is no statement about the whole tree against an ideal hash, because the tree's statements are about a guest that computes the real Keccak.

**Awareness and witness correlation intractability** together, with $Q = Q_A + 12674\,N$ and $Q' = Q_A + 12674 \cdot 2^{30} \cdot N$:

```math
Q \cdot 2^{-128} \;+\; 9\,Q^2 \cdot 2^{-256} \;+\; Q'^2 \cdot 2^{-508}
```

**Batching correlation intractability** at nodes with fewer than $M$ children, where $Q_B$ is the number of queries of one batching check and $Q = Q_A + N\,Q_B$. leanVM's guest soundness gives every decoded node at most 16 children, so every node of the tree is covered with $M = 17$:

```math
Q \cdot \max(M, 1) \cdot 2^{-191} \;+\; 5\,Q^2 \cdot 2^{-256} \;+\; \big(Q_A + N\,Q_B \cdot 2^{32}\big)^2 \cdot 2^{-508}
```

**Collision**, in three parts. A collision among the listed inputs, for programs whose encoding has at most $b$ bytes:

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

**Membership correlation intractability**, for $N$ matrices of at most 1024 rows, with $Q = Q_A + 263171\,N$ and $Q' = Q_A + 2229251\,N$, the queries and the permutation calls of committing to a matrix and deriving its challenge:

```math
Q \cdot 2^{-178} \;+\; 65\,Q^2 \cdot 2^{-256} \;+\; Q'^2 \cdot 2^{-508}
```

Every node of the tree with a bad membership challenge gives such a record at Keccak.

In each bound the first terms come from leanVM's analysis against a random oracle, $2^{-128}$ per query being the soundness error of its proof system, and the last term is the price of moving from random oracles to the random permutation underneath Keccak. The number of records enters only through the queries needed to check them, never as a factor in front.

**A permutation split in two.** leanVM's proof system proves Keccak-f[1600] in two segments of twelve rounds and commits to the states between them, so doom evaluates the two segments. In the model above, the random permutation that computes the challenges is independent of the Keccak inside doom. Two results let the test for doom read the halves of the permutation that computes the challenges.

- `SplitGroupEscape` bounds escapes when the permutation is $V \circ U$ for two independent uniform permutations and the test for doom may read both halves.
- The referee's doom is written with two segment functions as parameters (`doomAt`), and is such a test. At any two functions an escape from it is as rare over uniform challenges as leanVM's bound says (`segmentDoomSparse`). At Keccak's own two segments, which are permutations, it is leanVM's doom on the histories the verifier can reach (`leanVmDoomDecides`, `splitDoomDecides`).

These are bounds on escapes at ideal halves. They do not bound acceptance at $V \circ U$, and they are not statements about Keccak. [The five games](docs/games.md) has the statements and the numbers.

## The model and what is trusted

- **Lean's kernel and its three standard axioms.** There is no `sorry` and no `native_decide`, and the final files check the axioms of the theorem and of the lemmas behind it.
- **leanVM's formalization as the model.** The verifier, the extractor, the guest program and the relation a node must satisfy are leanVM's definitions. Whether they match the deployed Rust code is not claimed here; leanVM's formalization compares itself against the implementation on test vectors.
- **leanVM's proofs, rebuilt here, on a fork branch.** This project's build checks leanVM's proof of guest soundness along with its own. "leanVM's formalization" in this repository is the pinned [fork branch](https://github.com/mitschabaude-bot/leanVM/tree/zks/split) ([its changes](https://github.com/mitschabaude-bot/leanVM/compare/e4dcb8d54...zks/split)), which is leanVM's formalization with five changes:
  - one large kernel check is split into twelve, so that it builds in 12 GB of memory;
  - the guest program's limit of 16 children, its own range check, is added to what its guest soundness statement gives;
  - its soundness argument reads committed words on their listed columns, and the games use the resulting `leanVmCert`;
  - its compiled extractor is entered where the hash evaluations are already computed, with its price;
  - its last step from an accepted run to an escape is stated for any doom predicate, with leanVM's own as an instance.
- **Data availability as leanDA defines it.** `DaHeld` gives a matrix whose Merkle commitment is the DA root, with codeword rows. Its cells are a codeword of leanDA's erasure code, the encoding of one payload per row (`daMatrix_encodes`). That the root binds the matrix, for the real Keccak, is collision resistance of leanDA's commitment (`LeanDa.commitCells`). This is not one of the five games: the collision game covers the listed inputs, the statement digests and the DA-claim digests, and the DA tree is not read through the list. leanDA's position binding in the random-permutation model, a theorem of leanDA's formalization not restated here, is evidence for it.

## Reading the code

Statements and proofs are kept apart, as in leanVM's formalization. `RecursionStatement/` contains only definitions and the end statements, and reads top-down. `Recursion/` contains the proofs, and its last files check the end theorems against their statements.

Statements:

| Where | What |
|---|---|
| `RecursionStatement/Events.lean` | The events of one proof. |
| `RecursionStatement/Tree.lean` | The tree adversary, the tree extractor, and what a good tree and an accepted root are. |
| `RecursionStatement/Games.lean` | The five games and the witness game's referee. |
| `RecursionStatement/Aggregation.lean` | The statement of the theorem, with its hypothesis on Keccak written out. |
| `RecursionStatement/BadChallenges.lean` | The bad challenges of a transcript read on a larger list, and the bound on their share. |
| `RecursionStatement/Cost.lean` | The extractor's running time: the runs at each node, and the tree extractor as one program with its budget. |
| `RecursionStatement/Check.lean`, `Doom.lean`, `Doom/` | leanVM's doom as a program with the two segments of Keccak-f[1600] as parameters, and the parts of the referee. |
| `RecursionStatement/Generic.lean`, `Ideal.lean` | The games against an ideal permutation, one bound per game. |
| `RecursionStatement/Split.lean`, `SplitGuest.lean` | The bound on escapes for a permutation split in two halves. |
| `RecursionStatement/Seg/` | The states at which doom reads the two segments, doom after the Keccak reduction's first product read, and the bound on its escapes. |
| `RecursionStatement/RootGuard.lean` | Every commitment's root is absorbed before the challenges that follow it. |

Proofs:

| Where | What |
|---|---|
| `Recursion/Theorems.lean`, `Recursion/IdealTheorems.lean` | The theorem and the other end statements for leanVM's verifier and aggregation program, checked against their statements, with the axiom checks. |
| `Recursion/Core.lean` | The statement about one proof. |
| `Recursion/Tree.lean` | Every accepted root whose claims the tree does not hold wins one of the five games. |
| `Recursion/Aggregation.lean` | The theorem: a claim on the message that is not held gives an event where the message enters the challenges. |
| `Recursion/BadChallenges.lean`, `Recursion/Density/` | The bad challenges and their share. |
| `Recursion/Cost.lean` | Each node's extraction as a run, the decoder's budget, and the node count. |
| `Recursion/TreeProgram/` | The tree extractor as one program: its compiled functions, their prices, and that its output is the tree. |
| `Recursion/Doom.lean`, `Recursion/Doom/`, `Recursion/Check.lean` | The referee's doom agrees with leanVM's, and the referee decides the witness game. |
| `Recursion/Rom/`, `Recursion/Rpm/` | The bounds against an ideal hash. |
| `Recursion/Split/`, `Recursion/Seg/` | The split-permutation bound, and doom at any two segment functions. |
| `Recursion/RootGuard.lean`, `Recursion/HashReads.lean` | The root is absorbed first, and the games read Keccak only where the verifier's runs do. |

Documents:

| Where | What |
|---|---|
| `docs/games.md` | The five games in detail, with the argument for each assumption. |
| `docs/report.pdf`, `docs/report.tex` | A short report in the style of a paper. |
| `notes/` | Research and design notes written by LLM agents during the work. They are not maintained with the code. |

## Building

leanVM's proofs need a lot of memory, so the build goes through leanVM's own build script, which admits modules by the memory they need, here under a 12 GB cap. A first build takes several hours.

```sh
lake exe cache get
systemd-run --user --scope -p MemoryMax=12G -- python3 -I .lake/packages/lean-vm/formal/lake-build.py . --no-scope --mem 10
```

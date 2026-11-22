# leanVM recursion

A Lean 4 theory of recursive signature aggregation in [leanVM](https://github.com/leanEthereum/leanVM), with Keccak as a fixed function and not a random oracle.

Its theorem is about the Lean model of leanVM's verifier and aggregation program with one change: a uniformly random *salt* is published once, and every hash call on data the adversary chooses is keyed by a *seed* derived from it. In words, the theorem says:

- **The event.** A root proof is accepted, some claim of its statement (a signature or a data-availability claim) is not held by the tree of proofs extracted from the adversary's output, and the adversary listed the hash inputs behind its proofs. For an ideal permutation, a prover that lists the inputs it hashed after the salt was published has listed them, except with small probability.
- **The bound.** The probability of that event, over the salt, is at most about $2\,(t + E)/\tau \cdot 2^{-128}$. Here $t$ is the adversary's running time, $E$ is the running time of the extractor on the tree, and $\tau$ is the number of steps one evaluation of Keccak-f costs the adversary. For a tree of 1,300 proofs, about the tree of 900,000 signatures, the proved figure at $\tau = 1$ is $2^{-58}$ for adversaries of up to $2^{60}$ steps.
- **What it assumes about Keccak.** One hypothesis, stated on four small games about the salted hash that contain no tree and no recursion: the adversary wins each of them no more often than it would against an ideal permutation. For an ideal permutation the hypothesis is proved, also against adversaries that hold data computed before the salt.
- **What it assumes about programs.** One hypothesis: the salted aggregation program is correct, and its decoder runs within a bound. The salted aggregation program runs in Rust on a branch of a fork of leanVM, and its correctness proof there is in progress. The extractor, at a node and over the tree, is a proved program with a proved running time.

leanVM is a minimal hash-based zkVM for post-quantum Ethereum. Its main job is aggregation: one proof attests to a batch of signatures, and proofs are verified inside further proofs, so that a single root proof stands for a whole tree. leanVM comes with its own [Lean formalization](https://github.com/leanEthereum/leanVM/tree/main/formal), which proves that one proof is knowledge sound when Keccak is modelled as a random permutation. This project imports that formalization as a dependency and adds the step from one proof to the tree. A [short report](docs/report.pdf) summarizes the work in the style of a paper.

## Why recursion needs its own theory

Soundness proofs for hash-based proof systems usually model the hash as a random oracle. The extractor, the algorithm that recovers a witness from a convincing prover, reads the log of the prover's oracle queries, because the Merkle trees the prover built are all in that log.

Recursion breaks this. A recursive proof proves the statement "the verifier accepted a child proof", and the verifier is a program that computes Keccak. A program cannot call an oracle, so the statement is about the actual Keccak function. Extracting the child's witness, and then its children's, needs extraction for proofs checked with the actual Keccak, and there is no query log to read.

So the adversary gives one more output: the list $L$ of the Keccak-256 inputs it computed. The extractor reads only $L$, the proofs and Keccak's values. Keccak is a fixed function throughout.

## The change to leanVM: a published salt

**Why a salt.** For a fixed hash function without a key, no bound of this kind holds for every program. A program can have Keccak-256 collisions, or an accepted proof of a false statement, written into it, computed once beforehand. With a few colliding data-availability cells, for example, one data-availability root has many openings, and once the challenge is known one of them passes the membership test with a row that is not a codeword ([notes/advice.md](notes/advice.md)). A salt drawn after the program is fixed, and entering every hash call on data the adversary chooses, turns such stored work into work for other inputs.

**The salt and the seed.** These are the definitions of `RecursionStatement/Salted/Hash.lean`.

- The *salt* $\rho$ is a uniform 256-bit string, published once.
- The *seed* is $\sigma = \text{Keccak-256}(\rho \,\|\, \text{tag} \,\|\, \text{bytecode})$, where the tag and the bytecode are leanVM's version tag and the aggregation program's bytecode, the input of leanVM's IV (`seedOfSalt`). The prover and the outer verifier compute it once per salt. The aggregation program never sees $\rho$, so its bytecode does not depend on the salt.
- The *keyed hash* under a seed $s$ is $H_s(x) = \text{Keccak-256}(s \,\|\, 0^{240} \,\|\, x)$, with 240 zero bytes (`keyedHash`). The key and the zeros fill two blocks of 136 bytes, so the blocks of $x$ sit where they sit in $\text{Keccak-256}(x)$.

**Which calls the seed keys.**

- The keyed hash computes the Merkle leaves and nodes of every proof, the data-availability (DA) cells and nodes, the two digests of a statement's lists of signature claims, and the digest of a DA claim.
- A statement's digest is $\text{Keccak-256}(\sigma \,\|\, d_1 \,\|\, d_2 \,\|\, d_{\mathrm{DA}} \,\|\, \text{cells})$, with $d_1, d_2$ the keyed digests of the claim lists, $d_{\mathrm{DA}}$ the DA digest and the cells those of the deferred claim (`saltedStatementDigest`).
- A proof's transcript starts at Keccak-f[1600] of the seed's four words, the statement digest's four words and the seed's four words again (`transcriptSeed`).
- The batching of child claims starts at Keccak-f[1600] of the seed and the digest of leanVM's batching label (`batchingSeed`).
- The membership challenge of a DA root $R$ is squeezed once from Keccak-f[1600] of the seed, $R$ and the digest of leanDA's membership label (`membershipChallenge`).
- Signature verification inside the aggregation program uses the unsalted Keccak-256.

Every string these functions hash, except the seed's own input, starts with the seed's 32 bytes.

**The seed as a second public digest.** A node's public input is two digests: its statement's digest under the seed in memory words 0 and 1, and the seed itself in memory words 2 and 3 (`nodeInputAt`). leanVM's verifier binds one public digest to two memory words with one challenge $r$ and one claim per limb at the point $(r, 0, \dots, 0)$. The verifier of `RecursionStatement/SecondDigest/` adds, with the same challenge, a second claim per limb at $(r, 1, 0, \dots, 0)$, which binds words 2 and 3 to the seed (`publicInputPhase₂`). So an execution extracted from a node's proof holds the seed in its memory, and every node of the tree runs under the published seed by the validity of its own extracted execution, with no hash comparison between two seeds. That verifier has its own doom certificate, with every group's error at most $2^{-128}$ after the proof of work (`secondDigestCertificate`).

**What the salt model means, and what it does not mean.**

- The budget in the bound counts all work done by anyone since the salt was published. Work done before that is the program's description, counted by its bit length.
- The guarantee is over the draw of the salt. It cannot be checked for the salt that is deployed.
- A program built for the deployed salt, after its publication, is not ruled out. It is charged for: its construction is work after the salt, and it counts in the budget.
- The salt has to be generated so that nobody could know it or steer it before it is published. If an adversary can choose among $n$ candidate salts, every bound is multiplied by $n$. If it can choose the salt, the theorem says nothing.

## The theorem

The end statement to read first is `SaltedAggregationSoundnessOfNodeProgram`, the one with the fewest hypotheses. It names the node extractor program, which is defined with its proofs, so the statement is in `Recursion/NodeExtractor/Soundness.lean` and not in `RecursionStatement/`. `Recursion/Theorems.lean` proves it (`saltedNodeProgramSoundness`):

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

The pieces, in the order a reader meets them.

**The program that is a parameter.**

- `G : SaltedGuest` is the salted aggregation program, the *guest*: a leanISA program, a program of leanVM's cost machine that decodes a node's seed, statement and witness from an execution, and that decoder's size bound and budget.
- `G.KnowledgeSound` is the guest's correctness, in the form of leanVM's guest soundness theorem: on every valid execution for a public input of two digests, the decoder outputs a seed equal to the second digest, a statement whose digest under that seed is the first digest, and a witness with at most 16 children that satisfies the salted node relation under that seed. The salted node relation is leanVM's node relation with every hash and sponge taken under the seed (`SaltedNodeRelation`, `RecursionStatement/Salted/Node.lean`).
- `G.DecodesWithin B C` bounds the decoder: on every execution that a node's extraction returns, the decoder's budget is at most `B`, and every child of the decoding it outputs has a statement of at most `C` signature claims.

These are the only hypotheses on a program. The extractor is built from `G` and proved.

**The node extractor.** A *node extractor* (`NodeExtractor`, `RecursionStatement/Salted/TreeProgram.lean`) is a program of the cost machine with prices: `X.price D s` at an index of the list with `D` levels and a proof of size `s`, and `X.acceptedPrice D` on a proof that the verifier accepts, whose size is at most `X.acceptedSize`. It *extracts* for `G` (`X.Extracts G`) when, on the seed, a statement digest $d$, an index of a list $L$ under the keyed hash and a proof, it outputs, within its price, the execution that the erasure-decoding extractor described below returns at the verifier with a second public digest for the public input $(d, \sigma)$ (`nodeExtractionAt`).

- `nodeExtractorOf G S` (`Recursion/NodeExtractor/Extractor.lean`) is the program `nodeProgramOf G.program` with the price `nodeBudget` and the accepted size `S`. It extracts for `G` when every proof the verifier accepts has size at most `S` (`AcceptedWithin G S`, `nodeExtractorExtracts`). The verifier here is the one a node runs on a child: the verifier with a second public digest, under the seed and the keyed hash, that defers the claim on the bytecode.
- Every proof that verifier accepts has size at most `acceptedProofSize`, which is 706579 (`acceptedProofsWithin`, `acceptedProofSizeFigure`). The reason is that the verifier accepts only if the proof's stream and its openings are consumed, and each opening has the commitment's shape. So an accepted proof has a stream of at most 8192 scalars and at most 8 phases of at most 256 openings, each with a leaf of at most 64 words and a path of at most 32 siblings (`acceptedProofShape`).
- So `nodeExtractorOf G acceptedProofSize` extracts for `G` with no further hypothesis.

**The tree extractor.** `extractor` is the *salted tree extractor*, the program `treeProgramOf G X` of `Recursion/ErasureTree/`, here at `X = nodeExtractorOf G acceptedProofSize`. Once for the tree it computes the key's state and the index of the list under the keyed hash. Then it walks the tree with a table of the nodes met so far; at a node it computes the statement's digest under the seed, runs the node extractor, and runs the guest's decoder on the execution it returns. `saltedTreeExtractorExtracts` proves that it outputs the tree's distinct nodes within the budget `saltedTreeBudget G X B C depth nodes size`, a formula in the depth, the number of distinct nodes and the size of the adversary's output.

**The general forms.** Each of these has the same hypothesis on Keccak and the same conclusion, with one more hypothesis in its head, and the end statement follows from each.

- `SaltedAggregationSoundnessOfAcceptedSize` (`saltedNodeExtractorSoundness`, `Recursion/NodeExtractor/Soundness.lean`) takes a bound `S` on the size of accepted proofs as a hypothesis, `AcceptedWithin G S`, and uses `nodeExtractorOf G S`.
- `SaltedAggregationSoundnessOfNodeExtractor` (`saltedTreeExtractorSoundness`, `RecursionStatement/Salted/TreeProgram.lean`) takes any node extractor `X` with `X.Extracts G`, and uses the salted tree extractor on it.
- `SaltedAggregationSoundness` (`saltedAggregationSoundness`, `RecursionStatement/Salted/Statement.lean`) takes any tree extractor. Its head is `∀ G : SaltedGuest, G.KnowledgeSound → ∀ T : TreeExtractor, T.Extracts G →`, with `T.program` in place of `extractor` and `reductionBudget G A T depth nodes budget` in place of the salted reduction budget. A *tree extractor* (`TreeExtractor`) is a program of the cost machine with a budget, a function of the depth, a number of nodes and the size of the adversary's output. `T.Extracts G` says: run on the seed, the depth and an output whose extracted tree has at most `nodes` distinct nodes, within its budget, it outputs a list of those distinct nodes. The tree is the one `saltedTree` defines, with every node extracted by the erasure-decoding extractor described below.

**The adversary and the probability.**

- `Pr[salt | E]` is the probability that a uniformly random salt has the property `E`.
- `A` is any program of the cost machine, the adversary. `A.treeOutput budget (saltInput G salt)` is its output when run on the salt and its seed: its output if the run's price is at most `budget`, parsed as a root statement, a root proof, the list $L$ and a DA root, if any. It is `none` otherwise, so `∃ o ∈ A.treeOutput …, E` says that the run gives an output `o` with the property `E`.
- `A.bitLength` is the length of the program's binary encoding, in which every number of the program (literals, tags, positions, function indices) is written out (`RecursionStatement/Salted/Program.lean`).

**The event.**

- `SaltedRootAccepted G salt o`: the verifier with the second public digest, with the seed as IV and the keyed hash, accepts the root proof for the public input of the root statement's digest and the seed; the statement's deferred claim holds of the guest's bytecode; and the statement's DA digest is the one the outer verifier expects under the seed: the keyed digest of the claim $(R, z)$ it derives from the DA root $R$, with $z$ the membership challenge, or the zero digest without a DA root.
- `ClaimsHeldAt G salt depth o`: in the tree extracted under the seed down to level `depth`, every leanXMSS and leanSPHINCS claim of the root statement has a raw signature at some node that verifies, or sits in the list of a node at level `depth` (and if every node at that level backs its own claims, every claim has a raw signature); and for a DA root $R$, some node's matrix opens the derived claim $(R, z)$ under the keyed hash and its rows are codewords of leanDA's Reed–Solomon code, or the root statement's DA digest sits at a node at level `depth` (`DaHeldAt`).
- `BreaksAwarenessAt G salt depth o` is the awareness event, described with the games below. The event bounded is that the output does not break awareness.
- `AtMostDistinctNodes nodes (…)`: the extracted tree has at most `nodes` distinct nodes, a node being a triple of level, statement and proof. A child proof that occurs under a node sixteen times is one node. An output whose tree has more distinct nodes is not in the event, so `nodes` is chosen by whoever applies the theorem.

**The reduction.** `P = reductionProgram A extractor depth` runs `A`, runs the tree extractor on the seed, the depth and `A`'s output, and writes the records of the extracted nodes for the four local games (`treeRecords`). Its budget `budget'` is `A`'s budget, the most the tree extractor's budget at the depth and `nodes` is on `A`'s outputs, the records writer's budget, linear in `nodes`, and 16 for its entry (`saltedReductionBudget`, and `reductionBudget` in the general form). Its bit length is at most $S$, `A`'s bit length and the bits the reduction adds (`bitLength_reductionProgram_le`). `SaltedReduction` states, with no hypothesis on Keccak, that the event's probability is at most the sum of `P`'s probabilities of winning the four local games.

**The hypothesis on Keccak** is the assumption the number rests on. For every program `P` and budget, with `S` its bit length and `e` its effort, each local game is won with probability at most a bound at `(S, e)`.

- `keccakCost`, written $\tau$, is the number of steps of the cost machine that one evaluation of Keccak-f[1600] costs the adversary. It is a parameter: there is one hypothesis for each $\tau$, and the theorem holds for each.
- `P.recordsOutput G budget salt` is `P`'s output on the salt and its seed within the budget, parsed as records, one part for each local game.
- `checkEvaluations G P budget` is the most evaluations of Keccak-f[1600] that the challenger's check of `P`'s records takes, over the salts (`Records.evaluations`). That the checks take at most this many is proved (`recordsCheckWithinEvaluations`).
- The effort is $e = t/\tau + w$, with $t$ the budget and $w$ these checking evaluations.
- `collisionBound S e` is $2e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508}$ plus the advice term.
- `zeroTestBound δ S e` is $2e\,\delta + 14 e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508}$ plus the advice term, at the density $\delta$ of the game's bad challenges.
- `adviceBound S e` is $\big(24(S+512)\,e + 6\big) \cdot 2^{-256} + \big(24(S+512) + 16\big)\,e^2 \cdot 2^{-512}$, the price of $S$ bits of precomputed advice.

The densities separate what is proved from what is assumed.

- **Proved: the bad challenges are few.** `proofError` is $2^{-128}$. At every group of a proof's challenges, after the discount of the proof of work before it, the share of challenges bad on the group's boundary is at most $2^{-128}$ (`secondDigestBadChallengesDensity`), and so is the share at which a query group passes an unsupported member or residual (`queryPassDensityAtLevel`, `queryPassDensityAtLast`). These rest on leanVM's round-by-round soundness analysis, which contains its analysis of WHIR, of the sumchecks and of the proofs of work. `batchingError` is $17 \cdot 2^{-191}$, leanVM's theorem on its batching, and `membershipError` is at most $(2^{14} - 1) \cdot 2^{-192}$, leanDA's count. In the conclusion, $2^{-177}$ is the last two rounded up.
- **Assumed: Keccak does not find them faster than an ideal permutation would.** A uniformly random challenge is bad with probability at most the density, so $e$ attempts succeed with probability at most about $e$ times the density. The hypothesis says that a program does no better with Keccak's outputs, up to a factor of two and the terms in $e^2$ and $S$. For an ideal permutation it is a theorem (see "Evidence for the hypothesis and for awareness"). For Keccak it is an assumption.

**The bound as a curve.** Write $t$ for the adversary's budget, $E$ for the extractor's budget on the tree and $w$ for the checking evaluations. Then $e = (t + E + \text{writer})/\tau + w$, the writer's budget and $w$ are small next to $E$, and the main term of the bound is

```math
2\,e\,\big(2^{-128} + 2^{-177}\big) \;\approx\; \frac{2\,(t + E)}{\tau} \cdot 2^{-128}.
```

The terms in $e^2$ are below $2^{-3.5}$ of it for $e \le 2^{120}$, and the advice terms are below $2^{-20}$ of it for programs of fewer than $2^{100}$ bits. The bound reaches 1 near $t = 2^{127}\tau$.

The line to compare with is the single-proof line $t \cdot 2^{-128}$: what $t$ attempts at uniformly random challenges achieve against one proof. The bound is at that line up to two things. One bit, the factor 2, is lost to advice: it is the factor of the transfer from preset edges to advice. And there is a floor at $E$: the extractor's work is in the budget, so the bound does not fall below $2E/\tau \cdot 2^{-128}$.

**The figures.** `SaltedNodeProgramFigures` (`saltedNodeProgramFigures`, `Recursion/NodeExtractor/Figures.lean`) evaluates the bound of the end statement at $\tau = 1$, where nothing is assumed about the cost of Keccak-f, for trees of proofs of leanVM's largest shape, a stack of $2^{30}$ rows. It assumes:

- the adversary's budget $t$ is at most $2^{60}$ steps;
- its outputs have the sizes of the table: a list that holds every committed word completely has $2^{30}$ inputs a node, each of encoding size about $2^9$;
- the adversary's bit length and the bits the reduction adds are at most $2^{64}$, the checking evaluations of the reduction's records at most $2^{60}$, and the depth below $2^{64}$;
- the guest decoder's budget is at most $2^{57}$, and a child's statement has at most $2^{20}$ signature claims (`G.DecodesWithin B C` at $B \le 2^{57}$, $C \le 2^{20}$). The decoder is the salted guest's, so this is an assumption about the salted guest; leanVM's budget of its deployed guest's decoder at $2^{35}$ steps is about $2^{56.35}$.

The node extractor's prices are proved, not assumed: at an index of at most 51 levels and a proof of size $s$ its price is at most `nodeConst + 1589 * s`, where `nodeConst` is its price at a proof of size 0 at the largest shape, and this is at most $2^{54}$ for $s \le 2^{20}$, so on every accepted proof (`nodeExtractorPriceFigure`). Under the assumptions above, the tree extractor's budget $E$ (bounded in the proof of `saltedNodeFigures`, through `nodeFiguresBudget`) and the bound are, for trees of 40 and of 1,300 distinct nodes (about the trees of 30,000 and of 900,000 signatures) and of 273 between them:

| Distinct nodes | Output size at most | $E$ at most | Bound at most |
|---|---|---|---|
| 40 | $2^{45}$ | $9 \cdot 2^{60} \approx 2^{63.2}$ | $2^{-63}$ |
| 273 | $2^{48}$ | $2^{66}$ | $2^{-60}$ |
| 1,300 | $2^{50}$ | $9 \cdot 2^{65} \approx 2^{68.2}$ | $2^{-58}$ |

In all three, $E$ is larger than $t$, so the bounds are near the floor $2E \cdot 2^{-128}$. The single-proof line at $t = 2^{60}$ is $2^{-68}$. A reader who believes that no program evaluates Keccak-f[1600] in fewer than $\tau$ steps can read the bound at that $\tau$ and gains about $\log_2 \tau$ bits. The theorem gives no reason to believe a value above 1: an upper bound on the price of one implementation of Keccak-f is not a lower bound for every program.

## The four local games and awareness

A *local game* is played for a salt and its seed. A player is a program that receives both and outputs records; a challenger checks them. A game has no tree, no extractor and no recursion in it: each is a predicate on the records, the salt and the guest program (`RecursionStatement/Salted/Games.lean`). A record names the strings the challenger hashes, and the challenger computes them itself.

| Game | The player outputs | It wins when | Bound in the hypothesis |
|---|---|---|---|
| Collision (`WinsCollision`) | listed inputs, statements, DA claims, DA roots | among the salt's string and the strings the records name under the seed, two different strings have one Keccak-256 digest, or one has the zero digest | `collisionBound` |
| A proof's challenge groups (`WinsProof`) | a list and pairs of a statement and a proof | the list has no collision, the verifier accepts a proof with the answers the list explains, and on the history read through the list a group without an opening has challenges bad on its boundary, or a query group passes an unsupported member over a word the list holds completely | `zeroTestBound proofError`, $2^{-128}$ |
| Batching (`WinsBatching`) | children and batching hints | at most 16 children of the bytecode's shape, hints of $\log_2 \lvert\text{bytecode}\rvert$ rounds, and a bad batching challenge | `zeroTestBound batchingError`, $17 \cdot 2^{-191}$ |
| Membership (`WinsMembership`) | a DA root and a matrix | the matrix opens the claim derived from the root under the seed, and a row is not a codeword | `zeroTestBound membershipError`, $\le (2^{14} - 1) \cdot 2^{-192}$ |

**Collision.** The strings are the listed inputs keyed under the seed, statement preimages under the seed with their keyed claim lists, keyed DA-claim preimages, and the salt's own string. All but the salt's start with the seed. A win is a colliding pair or a zero digest, which anyone can check. Collision resistance is part of the hypothesis, with a number, and not an event excluded by the theorem.

**A proof's challenge groups.** This is the game of the Fiat–Shamir challenges of one proof. What makes a challenge bad is taken from leanVM's soundness proof, which follows a transcript round by round and calls a prefix *doomed* when no candidate for the committed data satisfies the claims made so far. A *group* is the run of challenges and openings between two prover moves, and its *boundary* is the history before it. Its challenges are *bad* on the boundary when some reading of the history with fewer listed columns is doomed there and not after them (`BadChallenges`). The second event concerns the query groups of the WHIR opening, which choose the columns to open: a member of the next level's list, or the final residual, whose encoding does not agree with the folded word on enough listed columns, satisfies the claim glued at the end of the query group (`QueryPassComplete`). The game counts it only at a level whose committed word the list holds completely.

**Batching.** A node verifies up to 16 child proofs and folds their claims about the program into one: a random linear combination with powers of one challenge, then a sumcheck. A challenge is bad when a child claim is false and the combination of the errors is zero, or when a round's polynomial is not the true one and agrees with it at the challenge. The bad set is the set of roots of a nonzero polynomial of low degree, fixed by data absorbed before the challenge. The round count is fixed because a round's bad challenges depend on the number of rounds.

**Membership.** The outer verifier derives the challenge $z$ from the DA root and expects the digest of $(R, z)$. A matrix opens the claim when its keyed Merkle root is $R$ and each row has inner product zero with the dual codeword of $z$. For a row that is not a codeword, at most $2^{14} - 1$ of the $2^{192}$ challenges are bad.

The three games other than collision are modelled on zero-testing [FS26, Definition 11]: a hash and a commitment have the property if it is hard to find committed data whose test polynomial is not zero and vanishes at the hash of the commitment.

**Awareness** (`BreaksAwarenessAt`, `RecursionStatement/Salted/Tree.lean`) is what the extracted tree charges to the prover's knowledge of its list. At some node of the tree, one of two things happens.

- *An unlisted input* (`Unlisted`): the verifier accepts the node's proof by hashing an input that is not in $L$.
- *A query group over an incomplete word* (`QueryPassIncomplete`): a query group passes an unsupported member or residual at a level whose committed word $L$ does not hold completely.

The second event is charged to the prover and not to Keccak because it happens with nothing wrong with Keccak: an honest prover that lists only the columns it opens has too few listed columns for the later rounds' codeword to be supported. What awareness asks is that on every accepted proof of the tree the list holds, of each level's committed word, all of its columns or enough of them: at least the level's threshold of listed columns on which the encoding of the message the later rounds determine agrees with the folded word. The same event at a level whose word is complete, and a bad group without an opening, are charged to Keccak, in the game of a proof's challenge groups.

Awareness is a knowledge assumption on provers. It is not about Keccak alone and no experiment can refute it: any adversary breaks it on purpose by listing nothing. The adversary of the theorem is everything that produced the tree: an aggregator that includes proofs made by others and lists only what it saw breaks awareness, so the bound is about the joint system that holds all the Merkle trees. For an ideal permutation, awareness is proved for the list of what the prover hashed after the salt (see "Evidence for the hypothesis and for awareness"). [The games](docs/games.md) has the argument for each assumption.

## Evidence for the hypothesis and for awareness

For an ideal permutation the hypothesis is a theorem, at each of the four games. In these statements Keccak-f[1600] is a uniformly random permutation $\pi$ of the 1600-bit states, Keccak-256 is the sponge over $\pi$, the adversary queries $\pi$ and $\pi^{-1}$ at most $Q$ times, and $e = Q + w$ with $w$ the evaluations of checking its records.

- **Without advice** (`saltedIdealTheorems`, `RecursionStatement/Salted/Ideal.lean`): the collision game is won with probability at most $e^2 \cdot 2^{-256} + e^2 \cdot 2^{-508}$, and each other game at most $e\,\delta + 7e^2 \cdot 2^{-256} + e^2 \cdot 2^{-508}$ at its density $\delta$. These are within the hypothesis's bounds at every $S$.
- **From preset edges** (`saltedPresetTheorems`, `RecursionStatement/Salted/Preset.lean`): the adversary fixes beforehand a consistent list of $P_0$ edges of $\pi$, and $\pi$ is uniform among the permutations that contain them. Each bound grows by $2P_0(1 + 2^{-1000}) \cdot 2^{-256} + (2eP_0 + 7e^2) \cdot 2^{-512} + e \cdot 2^{-760}$. The reason is that the challenger's chains of calls start at states with the salt or the seed in their first lanes and capacity zero, and continue by capacities, so they meet the preset edges only with that probability.
- **Against $S$ bits of advice** (`adviceTheorems`, `RecursionStatement/Salted/Advice.lean`): $\pi$ is drawn, a first stage that sees all of it writes $S$ bits, then the salt is drawn and the second stage plays. The transfer from preset edges to advice of [CDG18, Theorem 1, part 2] is proved in Lean (`AdviceTransfer`), and with it the four games are won with probability at most the hypothesis's bounds `collisionBound S e` and `zeroTestBound δ S e`, for $6(S + 512)e + e \le 2^{590}$.

So a program that holds collisions, proofs or tables computed from the permutation before the salt does not win the local games more often than the hypothesis allows, when the permutation is ideal. This covers any precomputation that fits in $S$ bits, which is what the salt is for.

Three things separate these theorems from the hypothesis.

- **Queries and steps.** The ideal-model theorems count an adversary by its queries to $\pi$ and $\pi^{-1}$. The main theorem counts a program by its steps of the cost machine, through $e = t/\tau + w$. No theorem connects the two.
- **The Keccak-f inside doom.** leanVM's proof system proves Keccak-f[1600] inside its own proofs, so leanVM's doom evaluates Keccak-f on committed rows. In the ideal model the permutation that computes the challenges is ideal and the Keccak-f inside doom stays the fixed function. The hypothesis also asserts that the Keccak-f evaluated inside doom has no usable relation to the Keccak-f that computes the challenges, which the ideal-model proofs do not see. The repository's results on a permutation split in two halves are evidence for this, for leanVM's verifier with one public digest; [the games](docs/games.md) states them.
- **One fixed function.** Averaging over a random permutation does not certify one fixed permutation.

**Awareness against an ideal permutation** (`chainAwarenessTheorems`, `RecursionStatement/Salted/Awareness.lean`). In the experiment of the game of a proof's challenge groups, the list is read off the adversary's queries instead of being taken from its output.

- *A chain.* A transcript of queries holds a chain for a byte string $m$ when some of its forward queries to $\pi$, in the transcript's order, absorb the blocks of $m$'s padding one after the other from the zero state: each query's input has the capacity of the state before it, the zero state and then the answer of the query before.
- *The chain reading.* Under the seed $\sigma$, the list is the strings $x$ whose keyed input $\sigma \,\|\, 0^{240} \,\|\, x$ has a chain in the adversary's transcript (`chainList`). With advice, the transcript is the second stage's, after the salt is drawn.
- *Without advice* (`SaltedChainAwarenessRpm`), awareness is broken at some proof of the records with probability at most $e \cdot 2^{-128} + 10e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508}$.
- *From $P_0$ preset edges* (`SaltedChainAwarenessPreset`), at most that bound plus the preset term above, for $P_0 + e \le 2^{590}$.
- *Against $S$ bits of advice* (`SaltedChainAwarenessAdvice`), at most `zeroTestBound proofError S e` $+ \, 6e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508}$, for $6(S + 512)e + e \le 2^{590}$, through the transfer `AdviceTransfer`.
- *Jointly with the proof game* (`SaltedChainEventsRpm`, `SaltedChainEventsPreset`, `SaltedChainEventsAdvice`), the same bounds hold for the awareness events and the events of the game of a proof's challenge groups together, at that list.

In plain words: for an ideal permutation, a prover that lists what it hashed after the salt was published is aware, whatever it stored before.

The list is defined by chains because the list as leanVM's extractor reads a query log is not robust to stored edges: one forward query at a state of capacity zero with an answer of capacity zero empties it (`ReplayShadowed`), and an adversary that fixed such an edge before the salt, or holds it as advice, has it for free. Other queries hide no chain (`ChainListMonotone`), the chain reading holds the extractor's reading (`QueriedListInChainList`), and without preset edges the two agree except with probability at most $8Q^2 \cdot 2^{-512}$ (`ChainReadingAgrees`).

The theorem's awareness is at the list the adversary outputs. The ideal-model statements say that, against an ideal permutation, the list of the keyed inputs it queried after the salt is a list at which awareness is broken only with these probabilities. They are about the records of one game, not about the tree, and they count queries, not steps.

## The extractor

**What it does.** The extractor for one proof (`extractE`, `RecursionStatement/Extractor.lean`) reads the list only through its *index*: at a digest and a length, the one listed input with that digest and length, if exactly one distinct listed input has them (`listIndex`). For a tree the index is built once. At a proof the extractor has four steps.

1. *The replay.* It runs the verifier on the proof with the hash answered through the index, and inverts every commitment's Merkle tree through the index. A column below a digest the index does not answer is marked absent.
2. *The opening's values.* Along the replay it follows the WHIR opening level by level: the fold challenges of each level and the values each level reads after its fold rounds.
3. *The backward pass.* WHIR commits to a word level by level, and each column of a level's word holds several *lanes*, field elements that the level's fold challenges combine into one. Let $\kappa$ be the number of variables of a level's message. From the final polynomial, at every level from the last to the first, it encodes the message the later levels give, folds the level's committed word with the level's challenges on its listed columns, keeps the listed columns where the two agree, and, if there are at least $2^{\kappa}$ of them, decodes every lane of the word from its values on $2^{\kappa}$ of those columns with an erasure decoder (`RecursionStatement/ErasureDecoder.lean`). The lanes of the first level are the *stack*, the committed columns of the execution.
4. *The run.* It runs the stack as leanVM's extractor runs a candidate, at the layout the proof announces, and returns the execution of that run.

**Why.** leanVM's own extractor list-decodes the first committed word. Its worst-case price at the largest stack is about $2^{82}$ word operations a node, and in this theorem the extractor's work is in the budget. The later rounds of the proof locate the errors, so decoding from erasures suffices, and its price is far smaller (below).

**Its statement about one proof** (`ErasureCore`, `RecursionStatement/Erasure.lean`), proved for the verifier with a second public digest (`secondDigestStatementAboutOneProof`):

```lean
def ErasureCore : Prop :=
  ∀ (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof), Accepted V hash perm π →
    (¬ ∃ t, extractE V hash (listIndex hash L) perm π = some t ∧ V.valid t) →
    Unlisted V hash perm L π ∨ Collision V.prog hash L ∨
      BadGroup V hash perm L π ∨ ∃ i, QueryPassAt V hash perm L π i
```

If the verifier accepts and the extractor returns no valid execution, then an input outside the list was hashed, two listed inputs collide, a group without an opening has bad challenges, or a query group passes an unsupported member or residual. The hash and the permutation are parameters, so the statement holds at the keyed hash under the seed. Its proof uses that at every level of every proof size the threshold exceeds $2^{\kappa}$ and the number of queries (`deployedThresholdsSeparate`). On a larger list without a collision, a bad group stays a bad group, and a passing query group over a complete word stays one or becomes a bad group (`secondDigestBadGroupOnLargerList`, `secondDigestQueryPassOnLargerList`), so the bad sets are fixed before the group's challenges.

**Its price.** Prices are steps of the cost machine, 64-bit word operations. Every part of the extractor is compiled to the cost machine, proved to compute what the extractor defines, and priced; the statements are pinned in `Recursion/Theorems.lean`. The parts of the backward pass (`RecursionStatement/ErasureCost.lean`), at the largest proof size:

- the erasure decoder of a level's lanes, $2^{47.1}$ at the first level (`erasureLevelDecodeCompiled`, `erasureDecoderFigures`);
- the inversion of the six committed words through an index of 39 levels, $2^{48.2}$ (`erasureMarkedInversionCompiled`, `erasureMarkedFigures`);
- the backward pass with these inversions, $2^{48.9}$ (`erasureBackwardCompiled`, `erasureBackwardFigures`);
- the index of the list for Keccak-256, built once, $3402130$ a listed input for at most $2^{39}$ inputs (`erasureListIndexCompiled`, `listedIndexPrice_39`).

The replay of the verifier at a node is compiled in the same way (`Recursion/NodeExtractor/`). leanVM's verifier program is written with continuations, so each of its phases is written in state-passing form, proved equal to the program's run of that phase, compiled and priced. At the largest shape:

- reading the announced sizes and the layout, at most $2^{38}$ (`readSizesCompiled`, `readSizesFigure`), and the bus balance, at most $2^{50}$ (`busCompiled`, `busFigure`);
- the public-input phase for two digests, at most $2^{19}$ (`publicPhaseCompiled`, `publicPhaseFigure`);
- the commitment to the stack (`commitStackCompiled`), the sumcheck (`sumcheckCompiled`), the bus's GKR walk, at most $2^{33}$ (`gkrWalkCompiled`, `gkrWalkFigure`), the table phase, at most $2^{29}$ (`tablePhaseCompiled`, `tablePhaseFigure`), the Keccak phase, at most $2^{32}$ (`keccakPhaseCompiled`, `keccakPhaseFigure`), and ring switching, at most $2^{25}$ (`ringSwitchCompiled`, `ringSwitchFigure`);
- the phases before the opening together, the *front*, at most $2^{52}$ (`frontRun`, `frontCompiled`, `frontFigure`);
- the WHIR opening, at most $2^{40}$ (`whirOpeningCompiled`, `whirOpeningFigure`), whose levels give the extractor the fold challenges and the residual (`whirOpeningValues`).

The node extractor puts these together. What the extractor reads off the replay is what the state-passing replay returns (`nodeReplayView`); a node's extraction is one function of the replay, the backward pass and the run of the first level's lanes (`nodeExtractionData`); and the program `nodeProgramOf` outputs it within `nodeBudget` (`nodeExtractorOutput`), at most $2^{54}$ on an accepted proof (`nodeExtractorPriceFigure`).

The salted tree extractor's parts are compiled, proved and priced in the same way (`RecursionStatement/Salted/ExtractorCost.lean`, `RecursionStatement/Salted/TreeProgram.lean`):

- the index of the list under the keyed hash, built once, at the lengths the inversions read (`keyedIndexCompiled`, `keyedIndexPrice`);
- the walk with the table of the nodes met so far, which lists the tree's distinct nodes (`nodeTableDistinct`, `visitPrice`);
- the tree extractor as one program, on a node extractor and the guest decoder's bounds, within `saltedTreeBudget` (`saltedTreeExtractorExtracts`).

The salted guest's decoder budget is a parameter of the salted guest, bounded by the hypothesis `G.DecodesWithin B C`. The figures take it at $2^{57}$, above leanVM's proved budget of its deployed guest's witness decoder at $2^{35}$ steps, about $2^{56.35}$.

## What is proved, what is assumed, and what is not claimed

**Proved**, for the Lean model of leanVM with the salt, on the pinned fork branch:

- the end statement (`saltedNodeProgramSoundness`), under the hypothesis on Keccak and the hypotheses on the salted guest, and its general forms (`saltedNodeExtractorSoundness`, `saltedTreeExtractorSoundness`, `saltedAggregationSoundness`);
- the node extractor as a program with its price (`nodeExtractorExtracts`, `nodeExtractorPriceFigure`), every phase of the verifier's replay in state-passing form, compiled and priced, and the size of an accepted proof (`acceptedProofsWithin`);
- the salted tree extractor as one program, on a node extractor, with its budget (`saltedTreeExtractorExtracts`), and the figures at $\tau = 1$ under their assumptions (`saltedNodeProgramFigures`);
- with no probability in it, for a correct salted guest: an accepted root with a claim not held and no awareness break makes the records of the extracted tree's distinct nodes win a local game (`saltedTreeRecordsWin`);
- with no hypothesis on Keccak: the reduction (`saltedReduction`), and that the challenger's checks take at most the counted evaluations (`recordsCheckWithinEvaluations`);
- the statement about one proof for the erasure-decoding extractor, the certificate of the verifier with a second public digest, and the densities $2^{-128}$;
- the erasure decoder's correctness (`erasureDecoderCorrect`) and the prices of the extractor's parts listed above;
- the four local games against an ideal permutation, without advice, from preset edges and against $S$ bits of advice;
- awareness against an ideal permutation at the chain reading of the adversary's queries, alone and jointly with the game of a proof's challenge groups, without advice, from preset edges and against $S$ bits of advice (`chainAwarenessTheorems`).

**Assumed about Keccak:** the hypothesis on the four local games, collision resistance under the keyed hash among them, at the step count $\tau$; and with it, that the Keccak-f inside doom has no usable relation to the Keccak-f that computes the challenges.

**Assumed about provers:** awareness, which the theorem's event excludes. For an ideal permutation it is proved at the list of what the prover hashed after the salt; for Keccak it is an assumption.

**Assumed about a program: the salted guest.** Its correctness and its decoder's bounds (`G.KnowledgeSound`, `G.DecodesWithin B C`) are the one hypothesis about a program, and the figures take the decoder's budget at most $2^{57}$ and a child's statement at most $2^{20}$ claims. The guest is leanVM's aggregation program with the keyed hashes, the three seedings and the second public digest. Where it stands, on the branch [`zks/salted`](https://github.com/mitschabaude-bot/leanVM/tree/zks/salted) of the fork of leanVM, is not a result of this repository:

- It exists in Rust and runs: a salted tree proves and verifies.
- Differential tests compare the Lean definitions with the Rust code and find them in agreement: 3,000 cases of the verifier, the deferring verifier, the wire encoding, the salted hashes and digests, and 144 checks of the salted node relation on real aggregations.
- Against the deployed guest, it takes about 11% more proving steps in recursion: 482,819 against 433,777 cycles for a 2-to-1 recursion over leaves of 900 signatures. Its code size is 456,530, of a limit of 524,288.
- Its correctness proof in the fork's formalization is in progress. The functions unchanged from the deployed guest carry over by a transfer lemma, and the main function, the Merkle code, the data-availability functions and the batching are proved. The child verifier and the decoder are open.

**Not claimed:**

- a bound for an adversary that knows, chooses or steers the salt;
- a proof that the Lean model agrees with leanVM's Rust code: for the salted guest the agreement is tested, not proved, and there is no deployed salted leanVM;
- completeness, that honest proofs are accepted;
- claims below depth $d$, and outputs whose tree has more than `nodes` distinct nodes;
- anything about the signature schemes: the theorem's conclusion is that a signature verifies at the unsalted Keccak-256;
- that the root binds the DA matrix. `DaHeldAt` gives a matrix of codewords under the DA root; that the root has no second matrix is collision resistance of the keyed hash on the strings of a DA tree, which no game here checks.

## The model and what is trusted

- **Lean's kernel and its three standard axioms.** There is no `sorry` and no `native_decide`, and the end files check the axioms of the theorems and of the lemmas behind them.
- **leanVM's formalization as the model.** The verifier, the extractor's run of a candidate, the batching and the relation a node must satisfy are leanVM's definitions, taken under the seed. Whether leanVM's definitions match its Rust code is not claimed here; leanVM's formalization compares itself against the implementation on test vectors.
- **leanVM's proofs, rebuilt here, on a fork branch.** "leanVM's formalization" in this repository is the pinned [fork branch](https://github.com/mitschabaude-bot/leanVM/tree/zks/split) ([its changes](https://github.com/mitschabaude-bot/leanVM/compare/e4dcb8d54...zks/split)), which is leanVM's formalization with five changes:
  - one large kernel check is split into twelve, so that it builds in 12 GB of memory;
  - the guest program's limit of 16 children, its own range check, is added to what its guest soundness statement gives;
  - its soundness argument reads committed words on their listed columns;
  - its compiled extractor is entered where the hash evaluations are already computed, with its price;
  - its last step from an accepted run to an escape is stated for any doom predicate, with leanVM's own as an instance.
- **The verifier with a second public digest** is defined in this repository (`RecursionStatement/SecondDigest/`, `LeanVmSecondDigest/`), with its doom certificate proved here on top of leanVM's.
- **Data availability as leanDA defines it.** The matrix, its cells, its commitment and the membership test are leanDA's, with the cell and node hash keyed.

## Reading the code

Statements and proofs are kept apart, as in leanVM's formalization. `RecursionStatement/` contains definitions and end statements and reads top-down. `Recursion/` contains the proofs, and its last files check the end theorems against their statements. The end statements at the node extractor program are in `Recursion/NodeExtractor/`, because that program is defined there.

Statements:

| Where | What |
|---|---|
| `RecursionStatement/Salted/Hash.lean` | The salt, the seed, the keyed hash, the three seedings and the salted digests. |
| `RecursionStatement/Salted/Node.lean` | The salted node relation, the salted guest and its correctness. |
| `RecursionStatement/Salted/Tree.lean` | The outer verifier for a salt, the salted tree, what it holds, distinct nodes, and awareness. |
| `RecursionStatement/Salted/Games.lean`, `Generic.lean`, `Checks.lean` | The four local games, with the answers of Keccak as parameters, and the challenger's checks with their evaluations. |
| `RecursionStatement/Salted/Program.lean` | The bit length of a program, shifted programs, and the records writer. |
| `RecursionStatement/Salted/Statement.lean` | The records of the tree, the tree extractor as a program, the reduction, and the theorem with its hypothesis on Keccak written out. |
| `RecursionStatement/Salted/TreeProgram.lean`, `ExtractorCost.lean`, `Figures.lean` | The node extractor, the guest decoder's bounds, the salted tree extractor's budget and the end statement with a node extractor; the prices of the tree extractor's parts; the figures. |
| `RecursionStatement/SecondDigest/` | The verifier with a second public digest, its seeding and its certificate. |
| `RecursionStatement/Extractor.lean`, `Erasure.lean` | The erasure-decoding extractor, and its statement about one proof with its events and densities. |
| `RecursionStatement/ErasureDecoder.lean`, `ErasureCost.lean` | The erasure decoder, and the prices of the extractor's parts. |
| `RecursionStatement/BadChallenges.lean`, `Events.lean` | Bad challenges on a boundary, and the events of one proof. |
| `RecursionStatement/Salted/Ideal.lean`, `Preset.lean`, `Advice.lean`, `RecursionStatement/Advice.lean` | The local games against an ideal permutation: without advice, from preset edges, and against advice, with the transfer. |
| `RecursionStatement/Salted/Awareness.lean` | Awareness against an ideal permutation at the chain reading of the adversary's queries. |
| `RecursionStatement/Doom.lean`, `RecursionStatement/Doom/` | leanVM's doom, computed with Keccak's two twelve-round segments as parameters. |
| `RecursionStatement/Seg/`, `Split.lean`, `SplitGuest.lean`, `RootGuard.lean` | The evidence for leanVM's verifier with one public digest: the doom at two segment functions, the split permutation, and the root absorbed before the challenges. |

Proofs:

| Where | What |
|---|---|
| `Recursion/Theorems.lean`, `Recursion/IdealTheorems.lean` | The end theorems, checked against their statements, with the axiom checks. |
| `Recursion/Salted/` | The salted node and tree, the records, the writer, the bit length, the reduction and the theorem. |
| `Recursion/Salted/Ideal/`, `Preset/`, `Advice.lean`, `Recursion/Advice/`, `Recursion/Rpm/`, `Recursion/Rom/` | The local games against an ideal permutation, and the transfer to advice. |
| `Recursion/Salted/Chain/` | Awareness at the chain reading against an ideal permutation. |
| `Recursion/NodeExtractor/` | The verifier's phases in state-passing form, compiled and priced; the node extractor program and its price; the size of an accepted proof; the end statement at the node extractor program and its figures. |
| `Recursion/ErasureTree/`, `Recursion/TreeProgram/` | The salted tree extractor program, its budget, the end statement with a node extractor, and the figures at any node extractor within their bounds. |
| `Recursion/SecondDigest/`, `LeanVmSecondDigest/` | The verifier with a second public digest: its program, its phase, its certificate and its densities. |
| `Recursion/Extractor/`, `Recursion/Density/` | The erasure-decoding extractor's statement about one proof, its densities and its bad sets on larger lists. |
| `Recursion/Decoder/`, `Recursion/ErasureCost/` | The erasure decoder's correctness, and the compiled parts of the backward pass with their prices. |
| `Recursion/Doom/` | The computed doom decides leanVM's doom. |
| `Recursion/Seg/`, `Recursion/Split/`, `Recursion/RootGuard.lean` | The evidence for leanVM's verifier with one public digest. |

Documents:

| Where | What |
|---|---|
| `docs/games.md` | The four local games and awareness in detail, with the argument for each assumption. |
| `docs/report.pdf`, `docs/report.tex` | A short report in the style of a paper. |
| `notes/` | Research and design notes written by LLM agents during the work. They are not maintained with the code. |

## Building

leanVM's proofs need a lot of memory, so the build goes through leanVM's own build script, which admits modules by the memory they need, here under a 12 GB cap. A first build takes several hours.

```sh
lake exe cache get
systemd-run --user --scope -p MemoryMax=12G -- python3 -I .lake/packages/lean-vm/formal/lake-build.py . --no-scope --mem 10
```

## References

- [CDG18] Sandro Coretti, Yevgeniy Dodis and Siyao Guo. *Non-uniform bounds in the random-permutation, ideal-cipher, and generic-group models.* CRYPTO 2018. [ePrint 2018/226](https://eprint.iacr.org/2018/226)
- [FS26] Georg Fuchsbauer and Marek Sefranek. *Plonk without random oracles.* [ePrint 2026/200](https://eprint.iacr.org/2026/200)

# The theorem, piece by piece

The end statement of the project, with every definition it mentions, its general forms, the bound as a curve and the proved figures. The [README](../README.md) gives the summary.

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

**The node extractor.** A *node extractor* (`NodeExtractor`, `RecursionStatement/Salted/TreeProgram.lean`) is a program of the cost machine with prices: `X.price D s` at an index of the list with `D` levels and a proof of size `s`, and `X.acceptedPrice D` on a proof that the verifier accepts, whose size is at most `X.acceptedSize`. It *extracts* for `G` (`X.Extracts G`) when, on the seed, a statement digest $d$, an index of a list $L$ under the keyed hash and a proof, it outputs, within its price, the execution that the erasure-decoding extractor ([the extractor](extractor.md)) returns at the verifier with a second public digest for the public input $(d, \sigma)$ (`nodeExtractionAt`).

- `nodeExtractorOf G S` (`Recursion/NodeExtractor/Extractor.lean`) is the program `nodeProgramOf G.program` with the price `nodeBudget` and the accepted size `S`. It extracts for `G` when every proof the verifier accepts has size at most `S` (`AcceptedWithin G S`, `nodeExtractorExtracts`). The verifier here is the one a node runs on a child: the verifier with a second public digest, under the seed and the keyed hash, that defers the claim on the bytecode.
- Every proof that verifier accepts has size at most `acceptedProofSize`, which is 706579 (`acceptedProofsWithin`, `acceptedProofSizeFigure`). The reason is that the verifier accepts only if the proof's stream and its openings are consumed, and each opening has the commitment's shape. So an accepted proof has a stream of at most 8192 scalars and at most 8 phases of at most 256 openings, each with a leaf of at most 64 words and a path of at most 32 siblings (`acceptedProofShape`).
- So `nodeExtractorOf G acceptedProofSize` extracts for `G` with no further hypothesis.

**The tree extractor.** `extractor` is the *salted tree extractor*, the program `treeProgramOf G X` of `Recursion/ErasureTree/`, here at `X = nodeExtractorOf G acceptedProofSize`. Once for the tree it computes the key's state and the index of the list under the keyed hash. Then it walks the tree with a table of the nodes met so far; at a node it computes the statement's digest under the seed, runs the node extractor, and runs the guest's decoder on the execution it returns. `saltedTreeExtractorExtracts` proves that it outputs the tree's distinct nodes within the budget `saltedTreeBudget G X B C depth nodes size`, a formula in the depth, the number of distinct nodes and the size of the adversary's output.

**The general forms.** Each of these has the same hypothesis on Keccak and the same conclusion, with one more hypothesis in its head, and the end statement follows from each.

- `SaltedAggregationSoundnessOfAcceptedSize` (`saltedNodeExtractorSoundness`, `Recursion/NodeExtractor/Soundness.lean`) takes a bound `S` on the size of accepted proofs as a hypothesis, `AcceptedWithin G S`, and uses `nodeExtractorOf G S`.
- `SaltedAggregationSoundnessOfNodeExtractor` (`saltedTreeExtractorSoundness`, `RecursionStatement/Salted/TreeProgram.lean`) takes any node extractor `X` with `X.Extracts G`, and uses the salted tree extractor on it.
- `SaltedAggregationSoundness` (`saltedAggregationSoundness`, `RecursionStatement/Salted/Statement.lean`) takes any tree extractor. Its head is `∀ G : SaltedGuest, G.KnowledgeSound → ∀ T : TreeExtractor, T.Extracts G →`, with `T.program` in place of `extractor` and `reductionBudget G A T depth nodes budget` in place of the salted reduction budget. A *tree extractor* (`TreeExtractor`) is a program of the cost machine with a budget, a function of the depth, a number of nodes and the size of the adversary's output. `T.Extracts G` says: run on the seed, the depth and an output whose extracted tree has at most `nodes` distinct nodes, within its budget, it outputs a list of those distinct nodes. The tree is the one `saltedTree` defines, with every node extracted by the erasure-decoding extractor ([the extractor](extractor.md)).

**The adversary and the probability.**

- `Pr[salt | E]` is the probability that a uniformly random salt has the property `E`.
- `A` is any program of the cost machine, the adversary. `A.treeOutput budget (saltInput G salt)` is its output when run on the salt and its seed: its output if the run's price is at most `budget`, parsed as a root statement, a root proof, the list $L$ and a DA root, if any. It is `none` otherwise, so `∃ o ∈ A.treeOutput …, E` says that the run gives an output `o` with the property `E`.
- `A.bitLength` is the length of the program's binary encoding, in which every number of the program (literals, tags, positions, function indices) is written out (`RecursionStatement/Salted/Program.lean`).

**The event.**

- `SaltedRootAccepted G salt o`: the verifier with the second public digest, with the seed as IV and the keyed hash, accepts the root proof for the public input of the root statement's digest and the seed; the statement's deferred claim holds of the guest's bytecode; and the statement's DA digest is the one the outer verifier expects under the seed: the keyed digest of the claim $(R, z)$ it derives from the DA root $R$, with $z$ the membership challenge, or the zero digest without a DA root.
- `ClaimsHeldAt G salt depth o`: in the tree extracted under the seed down to level `depth`, every leanXMSS and leanSPHINCS claim of the root statement has a raw signature at some node that verifies, or sits in the list of a node at level `depth` (and if every node at that level backs its own claims, every claim has a raw signature); and for a DA root $R$, some node's matrix opens the derived claim $(R, z)$ under the keyed hash and its rows are codewords of leanDA's Reed–Solomon code, or the root statement's DA digest sits at a node at level `depth` (`DaHeldAt`).
- `BreaksAwarenessAt G salt depth o` is the awareness event, described in [the games](games.md). The event bounded is that the output does not break awareness.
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
- **Assumed: Keccak does not find them faster than an ideal permutation would.** A uniformly random challenge is bad with probability at most the density, so $e$ attempts succeed with probability at most about $e$ times the density. The hypothesis says that a program does no better with Keccak's outputs, up to a factor of two and the terms in $e^2$ and $S$. For an ideal permutation it is a theorem (see [the evidence](evidence.md)). For Keccak it is an assumption.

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

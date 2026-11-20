# The erasure-decoding extractor: specification and correctness theorem

Research note, 2026-11-20. It is the one specification of an extractor for leanVM proofs that does not list-decode, for a single proof and for a tree of proofs. For one proof it follows the later rounds of the proof backwards from the final polynomial, finds at every level the listed columns where the committed word agrees with the codeword those rounds determine, and decodes from them. For a tree it builds one index of the list and reads it at every node. The note is written to be read by itself. Its sources are [erasure-extractor.md](erasure-extractor.md) (the proposal), [extractor-referee.md](extractor-referee.md) (the report on the proposal) and [extractor-spec-referee.md](extractor-spec-referee.md) (the report on this specification, called the referee report below). It reads this repository at revision `e36a981`, leanVM's formalization at the pinned revision `8d96fc4`, ArkLib at `31ff7dd` and CompPoly at `e28da34`. Nothing here is checked by Lean, and no Lean was run. Section 7 says for every statement whether it is proved here and refereed, proved here and not refereed, taken from a Lean theorem, an estimate, or open.

## Answers in short

1. **The extractor for one proof.** Replay the verifier on the proof to get the shape of the opening, the roots, the fold challenges of every level and the final polynomial. Invert every commitment's Merkle tree through the index of the list, marking a column whose leaf the list does not hold as absent. From the last level to the first: encode the message held so far, fold the level's word with the level's challenges on its listed columns, keep the listed columns where the two agree, and interpolate every lane of the word on $2^{\kappa}$ of those columns. The lanes of the first level are the stack, which is run as leanVM's extractor runs a candidate.
2. **The extractor for a tree.** The digests of the listed inputs and the index that inverts a Merkle tree through them are computed once. A node's extraction reads the index and its own proof, and neither the list nor a digest of a listed input. A node is extracted once however often it occurs in the tree. Section 2.7.
3. **The theorem.** If the verifier accepts and the extractor returns no valid execution, then one of four events holds: an unlisted input, a collision among the listed inputs, a group of challenges without an opening that is bad on the listed history in the sense the repository already defines (event R), or a query group at which a member of the next list passes although its encoding is not close to the folded word (event Q). The proof is written out in section 3. It uses the certificate's doom at six kinds of boundary, in the forms of section 1.3, two Lean theorems about doom, and the lemmas of section 3.3.
4. **What the proof rests on.** The unfolding of leanVM's doom in section 1.3 was done by hand from the definitions of leanVM's calculus, here and again in the referee report, conjunct by conjunct. The two agree. The bookkeeping conjuncts and the dooms in front of the opening are not assumed: lemma O obtains them from a reading that stays doomed.
5. **Awareness.** The theorem's awareness clause is "$Q_i$ at a level whose word $W_i$ the list does not hold completely". It is neither implied by the present clause nor implies it: an honest prover that leaves out of the list the unopened part of a later word breaks the new clause and not the present one. An honest prover that lists everything it hashes meets both. Section 3.2.
6. **Cost.** With $N$ the list's length, $D = \lfloor \log_2(N+2) \rfloor + 1$ and $n$ the number of distinct nodes, the tree extractor costs $t_E = \mathrm{Seed} + N\,(c_H + c_I(D)) + n \cdot \mathrm{Node}(D) + \text{small terms}$ word operations, with $c_H = 3104286$ for a digest, $c_I(D) = 171 D^2 + 557 D + 16030$ for an entry of the index and $\mathrm{Node}$ the price of one node, in which the list enters only through the price $c_L(D) = 171 D^2 + 362 D + 42$ of a lookup. At the largest proof size a node costs $2^{56.6}$ with the budgets leanVM proves, of which the guest witness decoder's budget is $2^{56.35}$. One proof of that size needs $2^{27.3}$ listed inputs, and $2^{30.0}$ if its words are complete. On such lists the bound of section 5 at $\tau = 1$ is $2^{-65.1}$ for a tree of 40 nodes, $2^{-62.3}$ for 273 nodes and $2^{-60.0}$ for 1,300 nodes. Section 6.
7. **Which figures are proved.** The largest terms, the decoder's budget and the candidate's run at $2^{35}$ steps, are leanVM's proved budgets, and the prices of a digest, of an entry of the index and of a lookup are proved constants of leanVM and the repository. The prices of the marked inversion, of the backward pass and of the node table are estimates of programs that are not written; at $2^{35}$ steps they are $2^{-6.9}$ of a node.
8. **Not refereed.** The tree extractor of 2.7 and the hash answers through the index in lemma M, the split of Q by the completeness of one word as it is applied in sections 4.3 and 5, the cheaper evaluation on the coset in 2.5, and the cost figures of section 6. Everything else in sections 1 to 5 was confirmed by the referee report.

## 0. Notation

**Fields and codes.** $K$ is the field of $2^{64}$ elements and $E$ its cubic extension, the field of the challenges. For $v < 2^{64}$, $x_v \in K$ is the element whose bits are those of $v$, so $x_v + x_{v'} = x_{v \oplus v'}$. $U_j$ is the span of $x_1, x_2, x_4, \dots, x_{2^{j-1}}$, the set of the $x_v$ with $v < 2^j$. $X_j$ is the novel polynomial basis: $X_j = \prod_{i \in \mathrm{bits}(j)} \hat W_i$ with $\hat W_i(x) = W_i(x)/W_i(x_{2^i})$ and $W_i(x) = \prod_{v < 2^i}(x + x_v)$, so $X_j$ has degree $j$. For $\kappa$ and $R$ with $\kappa + R \le 64$, the encoding of a message $g$ of $2^\kappa$ entries is the word $\mathrm{Enc}_{\kappa,R}(g)(v) = \sum_{j < 2^\kappa} g_j X_j(x_v)$ for $v < 2^{\kappa+R}$ (leanVM's `enc`). Its words form the code $C_{\kappa,R}$, the Reed–Solomon code of dimension $2^\kappa$ on the $n = 2^{\kappa+R}$ points $x_v$.

**Interleaved words.** A word with $2^\ell$ lanes on $n$ columns assigns to every column $v$ and lane $u$ an element of $E$. It is an interleaved codeword when every lane is in the code. Its message is the list of the lanes' messages (`decode`), and for a codeword $V$ with $2^\ell$ lanes of $C_{\kappa,R}$ the joined message $G_V$ has $2^{\ell+\kappa}$ entries, entry $u + 2^\ell j$ being entry $j$ of lane $u$: the lane bits are the low bits (`joinMsg`).

**The ladder.** A stack of $2^\mu$ words of $K$, $16 \le \mu \le 30$, is opened at a rate exponent $R \in \{1,2,3,4\}$ by levels $i = 0, \dots, r-1$. Level 0 folds $\ell_0 = 6$ variables and every later level $\ell_i = 4$. With $\kappa_i = \mu - \sum_{j \le i} \ell_j$ the levels continue until $\kappa_{r-1} \le 5$. The rate exponents are $R_0 = R$ and $R_{i+1} = R_i + 3$. Level $i$ has the code $C_i = C_{\kappa_i, R_i}$ on $n_i = 2^{h_i}$ columns, $h_i = \kappa_i + R_i$, and a number $t_i$ of query positions from a table. A pair $(\mu, R)$ in these ranges is an admissible shape; there are 60.

**At the largest size**, $\mu = 30$ and $R = 4$:

| Level | $\ell_i$ | $R_i$ | $\kappa_i$ | $h_i = \log_2 n_i$ | $t_i$ | $A_i$ |
|---|---|---|---|---|---|---|
| 0 | 6 | 4 | 24 | 28 | 57 | 69602238 |
| 1 | 4 | 7 | 20 | 27 | 33 | 11899246 |
| 2 | 4 | 10 | 16 | 26 | 23 | 2106032 |
| 3 | 4 | 13 | 12 | 25 | 18 | 374547 |
| 4 | 4 | 16 | 8 | 24 | 15 | 67452 |
| 5 | 4 | 19 | 4 | 23 | 12 | 11388 |

**Committed words.** Commitment $i$ is the Merkle root of a tree with $n_i$ leaves and height $h_i$. A leaf holds the $2^{\ell_i}$ lanes of one column: 64 words of $K$ at level 0, stored in reversed order (lane $u$ is word $63 - u$), and $3 \cdot 2^{\ell_i} = 48$ words at later levels, three words for each element of $E$. A leaf is hashed as its words' bytes, 512 bytes at level 0 and 384 later, and a node as the 64 bytes of its two children's digests. The word under the root is $W_i$. An honest lane $u$ of $W_i$ is $\mathrm{Enc}_{\kappa_i,R_i}$ of block $u$ of a message of $2^{\kappa_i + \ell_i}$ entries. At level 0 the message is the stack, and there the lane bits are the high bits: lane $u$ encodes the cells $j + 2^{\kappa_0} u$, $j < 2^{\kappa_0}$ (`blockOf`).

**Folding.** One fold of a word $O$ with a challenge $s$ is the word with lanes $(1-s)\,O(2u) + s\,O(2u+1)$ (`foldN`); it binds the low lane bit. The fold of $W_i$ with all $\ell_i$ challenges $s_i$ of level $i$ has one lane and is written $c_i$: $c_i(v) = \sum_u \mathrm{eq}(s_i, u)\, W_i(v)[u]$.

**Histories.** leanVM's verifier is a program whose runs are lists of events (`Ev`): a scalar read from the proof, a challenge, a proof of work, a commitment with its word, and an opening with the rows it returned. A prover move is a read, a proof of work or a commitment. A boundary is a history that is empty or ends with a prover move. A group is the run of challenges and openings after a boundary, up to the place where the program makes the next prover move or accepts (`GroupEnd`). A history is reachable when it is a run of the program in which every commitment's word is partly shaped (every column is empty or has the commitment's width) and every opening returns the rows of the committed words (`Reachable`).

**The list and the listed history.** With a fixed hash there is no query log. The adversary outputs a list $L$ of hash inputs. The listed history (`listedHistory`) is the history of the verifier's run with the hash answering only the listed inputs and the verifier's own IV input. In it the word of a commitment holds, at a column, the leaf of an opening that climbs to the root through listed inputs, and the empty leaf if there is none. A column is listed when its leaf has the commitment's width. $\Lambda_i$ is the set of listed columns of $W_i$. The word $W_i$ is complete on the list when every column is listed (`Complete` of its root).

**Lists and candidates.** For a word $O$ with $2^\ell$ lanes and listed columns $\Lambda$, $\mathrm{List}_\Lambda(O)$ is the set of interleaved codewords of the level's code that agree with $O$, on all lanes, on at least $A$ columns of $\Lambda$ (`iListOn`). Here $A = A_i = \lceil (\sqrt{\rho_-} + \eta_i)\, n_i \rceil$ with $\rho_- = (2^{\kappa_i} - 1)/n_i$ and a slack $\eta_i$ from a table is the level's threshold (`LevelCode.thr`), and the list has at most $L_i$ members (`listMax`, `card_iListOn_le`). The candidates of $W_0$ are the stacks whose encoding agrees with $W_0$ on at least $A_0$ listed columns (`Candidates`). leanVM proves $A_i \ge 2^{\kappa_i}$ (`two_pow_le_thr`).

**Claims.** A claim is a pair $(\Phi, \sigma)$ of a weight, a multiaffine function of the remaining variables, and a target in $E$. A message $g$ satisfies it when $\sum_x \Phi(x)\, g(x) = \sigma$ (`claimSum`), and a codeword satisfies it when its message does. The verifier's running claim at a point of the opening is the pair of its running weight and running target (`runW`, `WhirStateT.target`). It is computed from the scalars, the challenges and the opened rows, and not from the committed words. $\mathrm{Viol}_\Lambda(O, (\Phi,\sigma))$ says that every member of $\mathrm{List}_\Lambda(O)$ violates $(\Phi,\sigma)$ (`Viol`).

**Readings.** A reading of a history $h$ is a history $h_0$ with the same events, except that every committed word of $h_0$ leaves empty some columns of the word of $h$ and holds the leaf of $h$ at every other column (`ReadsFewer h₀ h`). A reading of $h$ is fixed by saying, for every commitment, which columns it keeps. The program's position, the boundaries and the group ends are the same on $h$ and on a reading (`after_eq_of_readsFewer`, `boundary_iff_of_readsFewer`).

## 1. leanVM's WHIR as formalized, and its doom

### 1.1 The protocol

The verifier's program (`leanVmVerifierProgram`, the body `veBody`) runs the following phases in order.

1. **The announced sizes.** The proof announces the sizes of the tables and the rate exponent. The verifier builds the layout and checks that the sizes are admissible (`readAnnouncedSizes`, `good_of_readSizes`).
2. **The stack's root.** The commitment of $W_0$ (`commitStack`). This is the only commitment in front of the opening.
3. **The bus and the table sumcheck** (`verifyBusBalance`, `tablePhaseClaims`). They end in a list of claims on columns of the stack.
4. **The public input** (`publicInputPhase`): one challenge, which adds at most three claims.
5. **The Keccak reduction** (`keccakPhaseClaims`) and **ring switching** (`ringSwitch`).
6. **The stacked opening** (`verifyStackedOpening`): one challenge batches the claims into one claim on the stack, the prover sends the first round polynomial, and the levels follow.

A level $i$ with a next level (`midProg`) runs, in this order:

- $\ell_i$ fold rounds, each a challenge and then a round polynomial of two scalars;
- the commitment of $W_{i+1}$;
- the out-of-domain point $z$, $\kappa_i$ challenges;
- the answer $y$, one scalar, and its intro polynomial, two scalars;
- a proof of work of 17 bits;
- the query group: $t_i$ positions drawn from challenges, a challenge $\lambda$, and the opening of $W_i$ at the positions;
- the query intro polynomial, two scalars.

After the opening the verifier computes $c_i$ at the positions from the opened leaves and adds to its running claim the claim on $y$ with the factor $\lambda$ and the $t_i$ claims "$\mathrm{Enc}_{\kappa_i,R_i}$ of the joined message of $W_{i+1}$ equals $c_i$ at the position" with the factors $\lambda^2, \lambda^3, \dots$ (`glueMid`). The result is the glued claim. For a member $V$ of the list of $W_{i+1}$ with joined message $G_V$, positions $p_1, \dots, p_t$ and the running claim $(\Phi, \sigma)$ before the group, the glued claim holds of $V$ exactly when

```math
\big(\langle \Phi, G_V \rangle - \sigma\big) + \lambda\,\big(G_V(z) - y\big) + \lambda^2 \sum_{k < t} \lambda^k \big(\mathrm{Enc}_{\kappa_i,R_i}(G_V)(p_{k+1}) - c_i(p_{k+1})\big) = 0,
```

where $G_V(z)$ is the multilinear extension of $G_V$ at $z$ (`glueMid_runW`, `glueMid_target`, `enfOf_eq`, `claimSum_inducedWeight`). The lemma `enfOf_eq` needs every returned position to be below $n_i$ and every opened row to have the level's width.

The last level (`finProg`) has, after its fold rounds, the residual $G_r$, a message of $2^{\kappa_{r-1}}$ entries sent in the clear, in place of a commitment and an out-of-domain point. Then come the proof of work, the query group, and the query intro polynomial. The glued claim of the last level is about $G_r$: it holds exactly when $(\langle \Phi, G_r\rangle - \sigma) + \lambda \sum_{k<t} \lambda^k (\mathrm{Enc}_{\kappa_{r-1},R_{r-1}}(G_r)(p_{k+1}) - c_{r-1}(p_{k+1})) = 0$ (`glueFin_runW`, `glueFin_target`). The tail rounds, a plain sumcheck on $G_r$, and a terminal check end the run.

**Four points that an implementation has to get right.** The public-input phase is one challenge between the table sumcheck and the Keccak reduction. The two intro polynomials of a level are prover moves, so the query group ends before the second one. At level 0 the lanes of a leaf are its words in reversed order. In the listed history an unlisted column holds the empty leaf, while leanVM's computed committed word (`committedLeaves`) holds a leaf of zeros there.

**Openings.** The program opens columns at one place, the query group of a level, and that group follows a proof of work. So no group in front of level 0's query group opens a column, and a group either always or never opens a column. The repository proves the first half for the query group (`mustOpen_queryFrag`); the second half is read off the program's text and has no Lean statement.

**What the verifier hashes.** The run asks the hash at the IV input, at the bytes of an opened leaf that has the commitment's width, and at node inputs of 64 bytes on the leaf's path (`openOne_eq_some_true_iff`). The IV input's length is 1 modulo 8 (`ivInput_length_mod`), so it is neither a node input nor a leaf.

### 1.2 How the calculus composes doom

leanVM's doom is a predicate $D$ on histories, the field `D` of the certificate `leanVmCert`. The certificate is built from a specification of the whole program (`leanVmSpec`, `Spec.toCert`), and a specification's doom `D h₀ l` is a predicate of a start history $h_0$ and the local history $l$ after it. The certificate's doom is the specification's from the empty history (`toCert_D`). The following rules are read off the definitions.

- **(C1) Sequence** (`Spec.bindD`). For a program $p$ followed by $f$: strictly inside $p$ the doom is $p$'s. At the history where $p$ returns it is $p$'s there and the start doom of $f$. After that it is $f$'s alone, taken from the history at which $p$ returned.
- **(C2) Leaves.** The doom of a read, a commitment, a proof of work, a challenge or an opening, after its one event, is its postcondition at the new history, and before the event it is its precondition (`Spec.readE`, `commitP`, `grindP`, `sampleD`, `queryD`). The doom of a sub-program without prover moves is its postcondition where it returns and true before (`noMoveD`).
- **(C3) An existential precondition** (`Spec.exPre`). For a family of specifications indexed by a witness: the doom is "some witness's precondition holds at the start history, and the doom of the chosen witness's specification holds". The first conjunct is evaluated once, at the start history. The witness is taken by a classical choice from that proposition.
- **(C4) A frame** (`Spec.frame`). The doom is an invariant of the start history and the framed specification's doom.
- **(C5) No change.** Consequence, a return invariant, a transport along an equality of programs and a change of the follower's allowance keep the doom (`Spec.mono`, `retInv`, `congr`, `anyT`). A case split is the doom of the branch taken (`Spec.ite`), and a dead branch has the doom false (`Spec.dead`).

Two consequences. By (C1) and (C2), the doom after a leaf's event is the leaf's postcondition whatever held before, so doom can begin to hold on a history on which it did not. By (C1), a conjunct that an enclosing rule evaluates at an earlier history stays in the doom of every later history in its scope.

At a return of $p$, the start doom of $f$ is implied by the doom of $p$ there, because a specification's doom at a return gives its postcondition, the postcondition gives the follower's precondition, and a precondition gives the start doom (`post`, `start_D`). The repository's executable doom uses this to drop the second conjunct of (C1) (`bindB`).

### 1.3 The doom at the boundaries

**The outer conjunct.** Let $h_T$ be the history at which the table sumcheck returns. leanVM's `restSpec` puts everything after it under one existential precondition over the point of the table sumcheck. So for every boundary $h$ after $h_T$,

```math
D(h) \iff \Gamma(h_T) \wedge \mathrm{Val}(h) \wedge D_{\mathrm{loc}}(h).
```

- $\Gamma(h_T)$, the frozen condition, says: there is a point of the table sumcheck such that the claims returned by the table sumcheck contain a claim on each of the 25 Keccak output lanes at the point's low coordinates (`OutLanesAt`); no candidate of $W_0$ satisfies those claims, the public lines and the Keccak predicate at that point (`PubPre`); and the history's only commitment is the stack's, of level 0's shape (`StackShape`).
- $\mathrm{Val}(h)$ collects the conditions on returned values under which the specifications are not dead: the announced value is good (`Good`), the table sumcheck returned at most 545 claims, the public-input phase at most 3, the Keccak reduction at most 550, and the ring claim is multilinear (`restSpec`, `pubPartAt`, `keccakPart`, `stackedPart`). leanVM proves each for every value the program returns (`good_of_readSizes`, `retOK_busTable`, `retOK_publicInputPhase`, `retOK_keccakPhase`, `ringSwitch_ret_multilinear`).
- $D_{\mathrm{loc}}(h)$ is the doom of the phase the boundary is in.

$\Gamma$ and $\mathrm{Val}$ depend on the committed words only through the candidates of $W_0$ and the shape of its commitment. $\Gamma$ is true when $W_0$ has no candidate and its commitment has the shape. The frames on the public input, the Keccak reduction and ring switching add `StackShape` only while those phases run, so no frame conjunct remains in the opening.

**The chosen point.** By (C3) the point of the table sumcheck that the later local dooms refer to is chosen from the proposition at $h_T$. Two histories whose words $W_0$ have different candidates have different propositions and can have different chosen points, and then different local dooms in the public input and the Keccak reduction. The proof of section 3 compares the dooms of two histories only when they are the same history up to the commitment of a word $W_i$ with $i \ge 1$ (lemma C), so $h_T$ and the chosen point are the same. At level 0 it uses (D1) and (D3) only.

**In front of the opening.** Before the stack's root the doom is false (`leanVmSpec_D_nil`, `readSizesSpec`). After the root it is the root's postcondition, with the start doom of the bus, which the postcondition implies: the announced layout is the verifier's layout at some sizes $s$, no candidate of $W_0$ satisfies the leanISA relation at $s$ for the public input (`CommitDoom`, the relation `M3Holds`), and the stack's shape (`CommitPost`, `commitSpec_D`, `realSpec_D`). In the bus and the table sumcheck every leaf's doom is of one form: the stack's shape at the root, and "no candidate of $W_0$ puts the current statement in the current relation" (`HDoom`), with conditions on the number of scalars read. After $h_T$ the dooms of the public input, the Keccak reduction and ring switching are $\Gamma$, $\mathrm{Val}$ and "no candidate of $W_0$ satisfies" a predicate of the phase (`PubPost`, `KeccakPre`, `RingPre`, `RingPost`), and after the batching challenge "no candidate satisfies the batched claim" with the shape (`WhirPre`). The forms of these predicates were read; the bus and the table sumcheck were not unfolded leaf by leaf, here or in the referee report. The repository's executable doom is that unfolding in Lean (`busTableB`, `tablePhaseB`, `restPubB`). The proof uses the front only through (D1), (D2) and the dependence of $\Gamma$ and $\mathrm{Val}$ on $W_0$ alone.

**In the opening.** $D_{\mathrm{loc}}$ at the boundaries and group ends of a level $i$ with a next level, as a conjunction. $\mathrm{Book}_i$ stands for the bookkeeping conjuncts of the level: the number of fold challenges so far, the arithmetic $\kappa_i + \sum_{j \le i} \ell_j = \mu$, that every glued claim's weight is multiaffine on the variables left when it was glued (`GluedOK`), that the current round polynomial has three coefficients and sums to the target (`QuadOK`), and that the history has the commitments $0, \dots, i$ with the $i$-th of the level's height and width and partly shaped (`ShapeOK`).

| Point of the run | Name | $D_{\mathrm{loc}}$ |
|---|---|---|
| Level $i$, after the round polynomial of fold round $j < \ell_i$ | | $\mathrm{Book}_i \wedge \mathrm{Viol}_{\Lambda_i}(\mathrm{fold}^j(W_i), \text{running claim})$ (`FoldInv`) |
| End of level $i$'s fold rounds | $b_i$ | $\mathrm{Book}_i \wedge \mathrm{Viol}_{\Lambda_i}(c_i, (\Phi_i, \sigma_i))$ (`AfterFold`) |
| After the commitment of $W_{i+1}$ | $m_i$ | the doom at $b_i$, and the new commitment has the next level's height and width and is partly shaped (`MidC`) |
| End of the out-of-domain group | $o_i$ | the doom at $m_i$, $z$ has $\kappa_i$ coordinates, and the members of $\mathrm{List}_{\Lambda_{i+1}}(W_{i+1})$ have distinct values at $z$ (`OodC`, `OodSep`) |
| After the answer, its intro polynomial and the proof of work | $g_i$ | the doom at $o_i$, and the intro polynomial sums to $y$ |
| End of the query group | $e_i$ | the doom at $g_i$, and $\mathrm{Viol}_{\Lambda_{i+1}}(W_{i+1}, \text{glued claim})$ (`GlueC`) |
| After the query intro polynomial, the start of level $i+1$ | $a_{i+1}$ | the doom at $e_i$, and the intro polynomial sums to its target |
| After the first fold challenge of level $i+1$ | | the doom of level $i+1$ alone (`FoldMid`) |

At the last level: after the residual and the proof of work, $g_{r-1}$, the doom is that at $b_{r-1}$ and that the residual has $2^{\kappa_{r-1}}$ entries. At the end of the query group, $e_{r-1}$, it is that at $g_{r-1}$ and "$G_r$ violates the glued claim" (`GlueFinC`). In the tail it is "the folded residual violates the running claim", with bookkeeping, and it does not mention a committed word (`TailInv`, `TailMid`, `TailDone`). At acceptance the history is not doomed.

The name $a_0$ is used for the boundary after the stack's root.

**A boundary the table leaves out.** A round polynomial is two scalars, so there is a boundary between them, with an empty group. Its doom is `FoldMid` in the fold rounds and the invariant of the enclosing move elsewhere. Lemma P covers it, because (D2) applies to every prover move.

**How this was read.** From `foldRoundsSpec`, `midQuerySpec`, `midTailSpec`, `midSpec`, `finQuerySpec`, `finTailSpec`, `finSpec`, `tailSpec`, `levelsSpec`, `whirSpec`, `stackedSpec` and the assembly `restSpec`, `realSpec`, `bodySpec`, `leanVmSpec`, with rules (C1) to (C5). Two places deserve a word. At $e_i$ the query fragment returns, so the doom is its postcondition `GlueC`, and the start doom of the intro polynomial that follows is the same predicate. At $a_{i+1}$ the intro polynomial returns, so its doom there, `GlueC` and the sum condition, is joined with the start doom of level $i+1$, which is `LevelPre` and is implied by them (`levelPre_next`). After the next event the doom is level $i+1$'s alone.

### 1.4 The facts about doom that the proof uses

Each is stated for the certificate's doom $D$ on reachable histories of the verifier's program, readings included.

- **(D1) After the root.** If the announced value is good, the stack's commitment is the history's only commitment and has level 0's shape, and no candidate of $W_0$ satisfies the leanISA relation at the announced sizes, then the history is doomed at $a_0$. Read from `leanVmSpec_D_commit` with `CommitPost`. Only this direction is a theorem, and only this direction is used. leanVM's `doomed_of_not_extracted` derives its hypotheses for the history of an accepted run from the events before the root, the root's shape and that its word is partly shaped; all three are the same on a reading.
- **(D2) Prover moves and the end.** A prover move keeps doom, and a history at which the program accepts is not doomed. Read from the certificate's fields `read`, `grind`, `commit` and `final`, which `Spec.toCert` proves for reachable histories. `commit` asks the new word to be partly shaped, which a reachable reading supplies.
- **(D3) Doom gives the local statement.** At $b_i$: doomed implies $\mathrm{Viol}_{\Lambda_i}(c_i, (\Phi_i,\sigma_i))$. At $o_i$: doomed implies that $\mathrm{List}_{\Lambda_{i+1}}(W_{i+1})$ is separated at $z$. Read from the table of 1.3. On a reading the word in the violation at $b_i$ is the fold of the kept leaves on the kept columns.
- **(D4) The query group adds one conjunct.** For $i < r-1$: the history is doomed at $e_i$ exactly when it is doomed at $g_i$ and $\mathrm{Viol}_{\Lambda_{i+1}}(W_{i+1}, \text{glued claim})$. For $i = r-1$: exactly when it is doomed at $g_{r-1}$ and $G_r$ violates the glued claim. Read from `GlueC`, `GlueFinC` and (C1): the outer conjunct does not change inside the opening, and the group commits nothing. The glued claim is computed from the rows the opening returned and not from the word, so it is the same on every reading that keeps the opened columns.
- **(D5) Which words the doom reads.** The doom at $a_i$, $i \ge 1$, is a conjunction in which the word $W_i$ occurs only in three conjuncts: that its commitment has the shape, that $\mathrm{List}_{\Lambda_i}(W_i)$ is separated at $z$, and $\mathrm{Viol}_{\Lambda_i}(W_i, \text{glued claim})$. The doom at $m_{i-1}$ reads $W_i$ only through the shape of its commitment. The other conjuncts read the words $W_0, \dots, W_{i-1}$, the scalars and the challenges. Read from the table of 1.3 and the form of $\Gamma$ and $\mathrm{Val}$. The statement is for two histories that are equal before the commitment of $W_i$, by the remark on the chosen point in 1.3.

The shape of a commitment, as the doom reads it, is its height, its width and that its word is partly shaped. A reading has the same heights and widths, and its words are partly shaped because the history's are.

### 1.5 Two converses that fail

In the fold rounds, "doomed, so every member of the list of the current word violates the running claim" holds, and after a query group, "doomed, so every member of the next list violates the glued claim" holds. The converses fail, because the doom has the further conjuncts of 1.3.

- **In the fold rounds** the doom is $\Gamma \wedge \mathrm{Val} \wedge \mathrm{Book}_i \wedge \mathrm{Viol}$. *A transcript on which the converse fails:* the prover commits the encoding of a valid stack, lists all of it and is honest up to the start of level 0. Then $\Gamma$ is false, because the valid stack satisfies every claim of the front. In the first fold round the prover sends a round polynomial that is not the true one. After the next challenge the one list member violates the running claim, and the history is not doomed at this boundary or at any later one.
- **After a query group** the doom also contains $\Gamma$, $\mathrm{Val}$, the previous level's statement $\mathrm{Viol}_{\Lambda_i}(c_i, (\Phi_i,\sigma_i))$ and the separation at $z$. So "every member of the next list violates the glued claim" gives doom only on a history on which these hold.

The proof of section 3 uses the converse direction only on readings on which lemma O supplies the other conjuncts.

### 1.6 The thresholds

The proof needs, at every level of every admissible shape, $A_i \ge 2^{\kappa_i} + 1$ and $t_i < A_i$. Both were computed from leanVM's certificate table and query table for the 60 shapes, here and in the referee report, with the same values: the least value of $A_i - 2^{\kappa_i} - 1$ is 35 and the least ratio $A_i / t_i$ is $40/30$, both at $\mu = 16$, $R = 1$, level 2 ($\kappa = 2$, rate exponent 7). The first fact needs no table: the repository proves $(2^{\kappa} - 1)\,2^{\kappa + R} < A^2$ for every level code (`two_pow_mul_lt_thr_sq`), and with $\kappa \ge 1$ and $R \ge 1$ this gives $A > 2^{\kappa}$. The second is a decidable statement over the certificates (`certThr`, `certThr_eq`) and the query table.

Two more facts about the tables are used in examples. At every admissible shape $2^{\kappa_1} \ge 64 > 56 \ge t_1$. A level with $2^{\kappa_i} \le t_i$ exists at some shapes and is then the last level.

## 2. The extractor

### 2.1 Input and output

The extractor for one proof has the type of leanVM's present one with the permutation added and the list read through its index:

```
extractE (prog : LeanIsaProgram) (input : PublicInput) (bytecode : List K)
    (hash : Bytes → Option Digest) (pre : Digest → ℕ → Option Bytes)
    (perm : KeccakState → Option KeccakState) (π : Proof) : Option (Execution prog)
```

- `hash` is the hash, Keccak-256's answers or the keyed hash's in the salted mode.
- `pre d len` is the index of the list $L$: the one listed input of `len` bytes with the digest `d`, and nothing when no listed input of that length has the digest or more than one distinct listed input has it. It is asked at the lengths 64, 384 and 512 only. As a function it is leanVM's `preimage` of the pairs $(x, \texttt{hash}\ x)$ for the listed $x$ of these lengths. A list that holds an input twice holds one distinct input.
- **The index's answers.** The extractor asks the hash through the index: at the IV input the answer is the hash's; at another input $x$ it is the digest $d$ of $x$ when `pre d |x|` is $x$, and nothing otherwise. By lemma M these are the listed answers at every input the verifier's run asks, when the list has no collision.
- `perm` is the permutation of the transcript, Keccak-f[1600]. The present extractor (`Extraction.extract`) does not take it, because it reads only the announced sizes and the first root, which the proof's stream holds in the clear. The new one needs the fold challenges, which the sponge computes.
- The output is an execution of the program or nothing. The tree extractor uses it as it uses the present one (`nodeExecution`, `nodeExecutionAt`): it runs the guest's witness decoder on the execution and continues with the children. Whatever the extractor returns is a valid execution for the public input (2.6), which is all the tree's proofs use of an output (`extract_valid`).

As a program of the cost machine the extractor for one proof receives the statement's digest, the proof and the index, and computes the IV, the sponge and the digests of the proof's opened leaves and path nodes itself. Section 2.7 says how the index is built for a tree.

### 2.2 E1: the replay

Run the seeded verifier on $\pi$ with the hash answered through the index and the permutation `perm` (`Rom.verify` at the seed `leanVmSeed` and the program `leanVmVerifierProgram`), and record the events other than the words. If the run does not accept, return nothing. Otherwise keep:

- the announced layout and the rate exponent $R$, and from them $\mu$ and the ladder: $r$, $\ell_i$, $\kappa_i$, $R_i$;
- for every commitment $i$ its root, height $h_i$ and width (the state's `roots`, which the repository reads as `listedRoots`);
- the fold challenges $s_i \in E^{\ell_i}$ of every level;
- the residual $G_r$.

An accepted replay has opened only columns whose leaf and path the index holds. A replay that skips the opening checks would give the same challenges, because the sponge absorbs no opening; it is not used here, so that the extractor and the theorem read one run.

### 2.3 E2: the words, with absent leaves marked

For every commitment $i$, invert its Merkle tree through the index: from the root downwards, a node's two children are the halves of `pre d 64` for the node's digest `d`, and a leaf is `pre d 512` at level 0 and `pre d 384` later, for the leaf's digest `d`. Where the index returns nothing, because no listed input or more than one distinct listed input has the digest, the subtree below is absent. The result is, for every column $v < n_i$, either a leaf of the level's width or the mark "absent". $\Lambda_i$ is the set of columns with a leaf.

This is leanVM's `subtreeLeavesWith` and `leafOfWith` with the empty leaf in place of a leaf of zeros at the two places where a preimage is missing. leanVM's own inversion fills absent columns with zeros, which is harmless for a list decoder and wrong here: the extractor selects columns, an absent column would fold to zero, and it would be selected when the codeword is zero there, so that the extractor could return a wrong stack or nothing with no event.

**Lemma M (the index's answers and the rebuilt words are the listed history's).** Let no two different listed inputs have one digest. (a) At the IV input and at every input of 64, 384 or 512 bytes the index's answer is the listed answer. (b) For every commitment the word of E2 is the word of the listed history, an absent column being the empty leaf.

*Proof.* (a) At the IV input both are the hash's answer. Let $x$ have one of the three lengths and the digest $d$. If $x$ is listed, it is the only distinct listed input of its length with the digest $d$, so `pre d |x|` is $x$ and the index answers $d$, as the list does. If $x$ is not listed, `pre d |x|` is a listed input or nothing, so it is not $x$, and both answer nothing. (b) Let $v$ be a column. If E2 finds a leaf at $v$, the inputs it found form an opening at $v$ that the listed answers accept, so the listed history has a leaf at $v$. Conversely let an opening at $v$ be accepted through listed answers. Its top node input has the root's digest, so it is the one distinct listed input with that digest and has 64 bytes; E2 finds it and descends to the same child. The same holds at every level down to the leaf. So E2 finds a leaf at $v$, and it is the leaf of the opening. Two accepted openings at $v$ have the same leaf for the same reason, so the listed history's leaf is this one. $\square$

Part (b) was checked in the referee report against leanVM's `preimage`, `subtreeLeaves` and `leafOf` and against the acceptance condition of an opening (`openOne_eq_some_true_iff`: the leaf's width, the path's length, the leaf's digest answered, the climb reaching the root). `preimage` looks among the inputs of the given length and asks that all hits be one byte string, which is "one distinct input". Part (a) has no referee. leanVM proves (b) for its zero-filled inversion and its own reference word (`committedWordC_eq`), and the repository relates that word to the listed history's (`committedWord_getD_extract`).

### 2.4 E3: the backward pass

Set $G := G_r$, a message of $2^{\kappa_{r-1}}$ entries of $E$. For $i = r-1$ down to $0$:

- **a. Encode.** $e := \mathrm{Enc}_{\kappa_i, R_i}(G)$, one forward transform (`novelFwd` on each of the three words of an entry).
- **b. Fold.** For every $v \in \Lambda_i$, $c(v) := \sum_{u < 2^{\ell_i}} \mathrm{eq}(s_i, u)\, W_i(v)[u]$, the verifier's own fold of a leaf (the kernel of `enforcedSum`). At level 0 lane $u$ is word $63 - u$ of the leaf. At later levels lane $u$ is the element of $E$ with the words $3u$, $3u+1$, $3u+2$.
- **c. Select.** $S_i := \{v \in \Lambda_i : c(v) = e(v)\}$. If $|S_i| < 2^{\kappa_i}$, return nothing. Let $T$ be the $2^{\kappa_i}$ smallest elements of $S_i$.
- **d. Decode.** For every lane $u < 2^{\ell_i}$ let $g_u$ be the novel-basis coefficients of the polynomial of degree below $2^{\kappa_i}$ with the value $W_i(v)[u]$ at $x_v$ for $v \in T$ (2.5).
- **e. Join.** For $i \ge 1$: $G :=$ the message of $2^{\kappa_{i-1}}$ entries with $G[u + 2^{\ell_i} j] = g_u[j]$. For $i = 0$: the lanes are over $K$, and the result is the stack $q$ with $q[j + 2^{\kappa_0} u] = g_u[j]$.

The extractor reads every commitment, where the present one reads the first. It does not use the out-of-domain answers, the positions or the opened leaves.

### 2.5 The erasure decoder

**Specification.** Input: $\kappa$, $R$, a set $T$ of $2^\kappa$ column indices below $n = 2^{\kappa+R}$, and a value $y_v$ in $K$ or $E$ for every $v \in T$. Output: the novel-basis coefficients of the one polynomial $f$ of degree below $2^\kappa$ with $f(x_v) = y_v$ for $v \in T$. This is interpolation; it is defined for any values, and it is erasure decoding of the code with the columns outside $T$ erased.

**The fast form.** Let $D = U_{\kappa+R} = \{x_v : v < n\}$, an $\mathbb{F}_2$-subspace of $K$, and

```math
Z_T(x) = \prod_{v \in T} (x + x_v), \qquad Z(x) = \prod_{v \in D \setminus T} (x + x_v), \qquad V_D(x) = Z_T(x)\, Z(x) = \prod_{v < n} (x + x_v).
```

$V_D$ is a linearized polynomial with kernel $D$. So it is additive, it has the constant value $V_D(x_n)$ on the coset $x_n + D$, and its formal derivative is the constant $c_D = \prod_{0 < v < n} x_v$ [LCH14, Lemma 3]. The element $x_n$ is outside $D$ because $\kappa + R \le 28 < 64$ at every level.

1. For $v \in T$ compute $Z(x_v) = c_D / Z_T'(x_v)$, where $Z_T'(x_v) = \prod_{w \in T,\, w \ne v} (x_v + x_w)$.
2. The product $h = f Z$ has degree below $n$, the value $y_v\, Z(x_v)$ at $x_v$ for $v \in T$ and the value 0 on the rest of $D$. One inverse transform on $D$ of this vector gives the novel-basis coefficients of $h$.
3. One forward transform of size $n$ with the shift $x_n$ gives the values of $h$ on the coset $x_n + D$. Of these the $2^\kappa$ values at the points $x_n + x_j$, $j < 2^\kappa$, are used.
4. At those points $f = h \cdot Z_T / V_D(x_n)$, because $Z = V_D / Z_T$ and $Z_T$ has no root outside $D$.
5. One inverse transform of size $2^\kappa$ with the shift $x_n$ gives the novel-basis coefficients of $f$.

*Correctness.* Steps 1 and 4 are the two identities for $Z$: at a root $x_v$ of $Z_T$ the derivative of $V_D = Z_T Z$ is $Z_T'(x_v) Z(x_v)$, and outside $D$ the quotient is defined. Step 2 is the degree count $2^\kappa - 1 + n - 2^\kappa < n$ and the fact that a polynomial of degree below $n$ is fixed by its values on $D$. Step 5 holds because the values of a polynomial of degree below $2^\kappa$ on a coset of $U_\kappa$ determine its coefficients. For values in $E$ the decoder is applied to each of the three words, since every operation is $K$-linear in the values.

**A cheaper step 3.** For $i \ge \kappa$ the polynomial $\hat W_i$ is additive and vanishes on $U_i \supseteq U_\kappa$, so on the coset $x_n + U_\kappa$ it has the constant value $\hat W_i(x_n)$. Hence on that coset $X_j = \theta_{\lfloor j/2^\kappa \rfloor}\, X_{j \bmod 2^\kappa}$ with $\theta_m = \prod_{i \in \mathrm{bits}(m)} \hat W_{\kappa+i}(x_n)$, and $h = \sum_{j' < 2^\kappa} \big(\sum_{m < 2^R} \theta_m\, h_{j' + 2^\kappa m}\big) X_{j'}$ there. So $n$ products and one forward transform of size $2^\kappa$ with the shift $x_n$ give the values of step 3. The referee report points this form out; the identity is proved in this paragraph and has no referee. The prices of section 6 are those of step 3 as stated.

**The locator.** The values needed are $Z_T'(x_v)$ for $v \in T$ and $Z_T(x_n + x_j)$ for $j < 2^\kappa$, the same for all lanes of a level. From them the decoder takes $2^\kappa + 1$ inverses, of the $Z_T'(x_v)$ and of $V_D(x_n)$.

*Directly:* each value is a product of at most $2^\kappa$ factors, $2 \cdot 4^\kappa$ products in $K$ in all.

*By a product tree.* Let $\gamma_j = W_j(x_{2^j})$, so that $\gamma_j X_{2^j} = W_j$ is monic of degree $2^j$ and vanishes on $U_j$. A node at height $j$ of the tree is the product $P$ of $2^j$ of the linear factors $x + x_v$, $v \in T$, a monic polynomial of degree $2^j$. It has $2^j + 1$ coefficients, one more than its values on $2^j$ points determine, so its leading term is carried apart: the tree stores the low part $P^\flat = P - \gamma_j X_{2^j}$, of degree below $2^j$, by its $2^j$ novel-basis coefficients. The leading term is the same for all nodes of a height. A leaf $x + x_v$ has the low part $x_v$.

- *A product.* For two nodes $P$, $Q$ of height $j$: transform the two vectors of $2^{j+1}$ coefficients (the $2^j$ of the low part, then $\gamma_j$ at index $2^j$, then zeros) forward on $U_{j+1}$, multiply the values pointwise, and transform back. The result is $(PQ)^\flat$: the polynomial $PQ - \gamma_{j+1} X_{2^{j+1}}$ has degree below $2^{j+1}$, and it has the values of $PQ$ on $U_{j+1}$ because $X_{2^{j+1}}$ vanishes there.
- *On the coset.* At the root $Z_T = \gamma_\kappa X_{2^\kappa} + Z_T^\flat$. On $x_n + U_\kappa$ the first term is the constant $W_\kappa(x_n)$, so one forward transform of $Z_T^\flat$ with the shift $x_n$ and one addition at every point give $Z_T(x_n + x_j)$.
- *The derivative.* The derivative of $\gamma_\kappa X_{2^\kappa} = W_\kappa$ is the constant $\prod_{0 < v < 2^\kappa} x_v$. By the product rule, and because every $\hat W_i'$ is a constant, $X_j' = \sum_{i \in \mathrm{bits}(j)} \hat W_i'\, X_{j - 2^i}$, so the coefficients of $(Z_T^\flat)'$ take $\kappa\, 2^{\kappa-1}$ products. Its values on $D$ are $2^R$ forward transforms of size $2^\kappa$, one for each coset of $U_\kappa$ in $D$, and the values at the points of $T$ are read off.

The tree is built for $Z_T$, of degree $2^\kappa$, and not for $Z$, of degree $n - 2^\kappa$, which would cost about the factor $2^R$ more. The identities of the three items are proved in the items; the tree as a program is a design.

**The source of the method.** The product of the message polynomial with the locator of the erasures, transformed with the novel basis, is the erasure decoder of [LCH14, Algorithm 2, p. 6]. That algorithm recovers the erased symbols through the formal derivative of the product [LCH14, equations (37) and (38), p. 7]. Here the coefficients of $f$ are wanted, and the division on a shifted coset gives them. The paper computes its locator values through a table of discrete logarithms of the field of the code and two Walsh transforms [LCH14, Appendix, equations (44) to (49), p. 9]; that does not fit a field of $2^{64}$ elements and is not used.

### 2.6 E4: the run, and what the extractor returns

Return leanVM's `candidateExecutionIn` of $q$ at the announced layout: the halting run of the stack's memory image within the layout's step cap, if it has the public boundary of the input.

The extractor is a total deterministic function of its inputs, with no search. It returns nothing in three cases:

| Where | When |
|---|---|
| E1 | the verifier's run through the index's answers does not accept |
| E3c at level $i$ | fewer than $2^{\kappa_i}$ listed columns of $W_i$ agree with the encoding of the message from the later levels |
| E4 | the stack's memory image does not halt within the step cap, or has not the public boundary |

In every other case it returns an execution, and that execution is valid for the public input (`candidateExecutionIn_valid`). So an output is never wrong; the theorem is about the cases with no output.

### 2.7 The extractor for a tree

A tree adversary outputs a root statement, a root proof and one list $L$ for all nodes. The tree extractor (`extractTree`, and `saltedTree` in the salted mode) applies the extractor for one proof at every node with this list, runs the guest's witness decoder on the execution, and continues with the children of the decoded witness, down to the depth. As a function it is the present tree extractor with `extractE` in place of leanVM's extractor. As a program it does no work on the list at a node.

**T1, once: the digests.** For every listed input of 64, 384 or 512 bytes compute its digest. An input of another length is passed over after the test of its length. Under the keyed hash the state after the key's two blocks is computed once and every digest starts from it, so a digest takes as many blocks as under Keccak-256.

**T2, once: the index.** Enter the pairs of an input and its digest into leanVM's preimage index (`preimageIndex`): a sorted map from a pair of a digest and a length to "one input $x$" or "more than one distinct input", a key without an entry meaning no input (`Hits`). An input that is listed twice is one input (`Hits.merge`). Reading the map at a digest and a length (`preimageIn`) is the function `pre` of 2.1 (`preimageIn_preimageIndex`, a Lean theorem with no hypothesis on the pairs). Nothing else of the list is kept: not the list of pairs and not a map from inputs to digests.

**T3, once: the node table.** A sorted map of the nodes met so far, a node being its level, statement and proof, with the node's decoding. A node that is met again is not extracted again and its children are not visited again, since the subtree below a node is a function of the node. So the extraction of 2.1 to 2.6 and the decoder run once for every distinct node, and the tree's walk meets at most $16n + 1$ nodes when $n$ are distinct. The program outputs the distinct nodes, which is what the salted statement asks of a tree extractor (`TreeExtractor.Extracts`).

**What a node's extraction reads.**

- E1 computes the digest of every opened leaf and of every node input on its path and looks each up in the index, to test that the input is the one listed input with its digest: $\sum_i t_i\,(h_i + 1)$ lookups.
- E2 makes at most $2^{h_i} - 1$ lookups at the length 64 and $2^{h_i}$ at the leaf's length for commitment $i$, and fewer when subtrees are absent.
- E3 and E4 do not read the index.

So a node makes at most $2 \sum_i 2^{h_i} + \sum_i t_i\,(h_i + 1)$ lookups, a number fixed by the proof's shape. It reads no listed input that is not an answer of a lookup, and computes no digest of a listed input. The list's length enters a node's price only through the price of one lookup, which grows as $\log^2 N$.

**Why it is the same function.** The index is a function of the list alone, and every node reads the list only through `pre`. So building it once changes no output. The node table changes no output either, because a node's decoding is a function of the list, its statement and its proof.

**What sharing replaces.** The present tree program hands every node the list of evaluations, and leanVM's extractor on evaluations builds its index from them at every node (`evaluationsIndex`). That index first builds a map from every input to its first answer, because its evaluations are an input of the program and can hold one input with two digests. Here the program computes the digests, every input has one, and that map is not needed. Section 6.5 gives the cost of the three variants.

## 3. The events and the theorem

### 3.1 The events

All are properties of the program, the public input, the answers `hash` and `perm`, the list $L$ and the proof $\pi$, read on the listed history $h$.

- **Unlisted** (`Unlisted`, unchanged): the verifier accepts with the hash's answers and not with the answers at the listed inputs and the IV input.
- **Collision** (`Collision`, unchanged): two different inputs among the listed ones and the IV input have one digest.
- **R, a bad group without an opening.** The run accepts, and there are a boundary $h_1$ of the listed history and the end $h_2$ of its group such that `BadChallenges prog input h₁ h₂` holds: the group opens no column, and some reachable reading of $h_1$ is doomed and is not doomed after the group's challenges. This is the repository's predicate, unchanged.
- **Q, an unsupported member passes a query group.** Let $i < r - 1$. Let $(\Phi_i, \sigma_i)$ be the running claim at $b_i$ and $c_i$ the folded word of level $i$ on $\Lambda_i$. A member $V$ of $\mathrm{List}_{\Lambda_{i+1}}(W_{i+1})$ with joined message $G_V$ is *supported* when $\langle \Phi_i, G_V\rangle = \sigma_i$ and $\mathrm{Enc}_{\kappa_i,R_i}(G_V)$ agrees with $c_i$ on at least $A_i$ columns of $\Lambda_i$. $Q_i$ holds when the run accepts, the members of $\mathrm{List}_{\Lambda_{i+1}}(W_{i+1})$ have distinct values at $z$, and some unsupported member satisfies the glued claim at $e_i$. At the last level the residual takes the member's place: $Q_{r-1}$ holds when the run accepts and $G_r$ is unsupported, with the same definition for the message $G_r$, and satisfies the glued claim at $e_{r-1}$. Q is the disjunction of the $Q_i$.

"Supported" is a property of the member and the history up to $g_i$. Only "satisfies the glued claim" depends on the group's challenges.

**The present events are among these, when the list has no collision.** An escape of leanVM's doom at a group without an opening (`LeavesDoom` with no opening) is R, with the listed history as its own reading. R asks the reading to be reachable, and the listed history is reachable when the listed answers are injective, that is, without a collision. An escape at a query group is Q: by (D4) leaving doom at $e_i$ means that some member $V$ of the next list satisfies the glued claim; the doom at $g_i$ gives the separation and $\mathrm{Viol}_{\Lambda_i}(c_i, (\Phi_i,\sigma_i))$; and a supported $V$ would have $\mathrm{Enc}(G_V)$ in the list of $c_i$ satisfying $(\Phi_i,\sigma_i)$. A collision is itself one of the four events, so the condition costs the theorem nothing. The converses fail: R and Q can hold on a history that is never doomed.

### 3.2 The split of Q, and what it does to awareness

**The split.** $Q_i$ at a level whose word $W_i$ is complete on the list is an event for the hypothesis on Keccak, beside R. $Q_i$ at a level whose word $W_i$ is not complete is a break of awareness, beside Unlisted. Only the word of the level counts: the words $W_0, \dots, W_{i-1}$ and $W_{i+1}$ may be incomplete on the hypothesis side. Section 4.3 proves what this needs: $Q_i$ with $W_i$ complete is, on every larger list without a collision, $Q_i$ or R. The repository's present split is coarser: its awareness event at a query group asks some word committed before $g_i$ to be incomplete (`CompleteAt`, `IncompleteQueryEscape`).

**The two awareness events.**

- *Present.* Unlisted, or: the run accepts and for some level $i$ the listed history is doomed at $g_i$, not doomed at $e_i$, and some word among $W_0, \dots, W_{i+1}$ (at the last level $W_0, \dots, W_{r-1}$) is not complete.
- *New.* Unlisted, or: the run accepts and for some level $i$, $Q_i$ holds and $W_i$ is not complete.

**How they compare.** On a listed history that is doomed at $g_i$, "leaves doom at $e_i$" and $Q_i$ coincide, by the paragraph on the present events in 3.1. The new event differs in two ways.

- It drops the condition "doomed at $g_i$". Let the prover prove a true statement honestly and list every hash input of the proof except the leaves and nodes of $W_1$ that no opening uses. The run accepts through the list. The honest stack is a candidate of $W_0$ that satisfies every claim of the front, so $\Gamma$ is false and the listed history is not doomed at any $g_i$: there is no present awareness break, and the present extractor returns the execution. For the new events: the list of $W_1$ is empty, since fewer than $A_1$ of its columns are listed, so $Q_0$ does not hold; at the query group of level 1 the honest member of the list of $W_2$ satisfies the glued claim and is unsupported, since fewer than $A_1$ columns of $W_1$ are listed. So $Q_1$ holds with $W_1$ incomplete, a new awareness break. The extractor of section 2 returns nothing on it, at every admissible shape, because $t_1 < 2^{\kappa_1}$ (1.6).
- It asks completeness of $W_i$ only. A present break at level $i$ with $W_i$ complete and another word incomplete is $Q_i$ on the hypothesis side, and not a new awareness break.

So neither event contains the other. In words: the present assumption asks the list to hold the words committed so far completely only on proofs that are otherwise doomed. The new one asks, on every accepted proof, that the list hold at least $A_i$ columns of every committed word $W_i$ on which it agrees with the codeword that the later rounds determine, or all of $W_i$. An adversary that builds its proofs honestly and lists everything it hashes meets both: every word is complete and every opening climbs through listed inputs. In a tree the new assumption concerns every word of every node's proof.

**No split avoids the stronger demand.** On the transcript of the first item the extractor of section 2 returns nothing, so every sound theorem charges the transcript to some event. An event on the hypothesis side must persist on every larger list without a collision, in particular on the list of all hash inputs of the proof. There the transcript is an honest run of the protocol on complete words, and an event that holds on honest runs would be won by the honest prover with probability close to 1, against the game's bound. So the transcript is on the awareness side under every split.

**Two other extractors.**

- *A hybrid extractor.* Run the extractor of section 2; if it returns nothing and some committed word is incomplete on the list, run leanVM's present extractor. For this extractor the theorem holds with the present awareness event: a failure with all words complete is Unlisted, Collision, R or Q with complete words by theorem E, and a failure with an incomplete word is a failure of the present extractor, so one of the present four events by `singleProofCore`, of which the escapes over complete words and without openings are among R and Q. The price is the running time: the budget of a node is a bound over all outputs, and an output with an incomplete word costs the list decoder. So the hybrid keeps the present assumption and the present number.
- *The fast path as a fallback.* leanVM's extractor first tries the stacks obtained by plain interpolation of $W_0$ (`fastStacks`), which succeeds when $W_0$ is a codeword. Adding this fallback costs about as much as level 0 of the backward pass and covers the honest transcript above. It does not cover a prover that commits a $W_0$ with errors close to a valid stack and under-lists a later word.

So the new awareness assumption is the price of the lower running time. The choice between the extractor of section 2 with the new awareness clause and the hybrid with the present one is a decision about the statement. Sections 4 to 6 are written for the extractor of section 2.

### 3.3 Lemmas

**Lemma U (uniqueness).** Two interleaved codewords of $C_{\kappa,R}$ that agree on $2^\kappa$ columns are equal. *Proof.* Lane by lane, two polynomials of degree below $2^\kappa$ that agree at $2^\kappa$ points are equal. $\square$ (leanVM: `eq_of_isInterleavedCodeword_of_agreeOn`.)

**Lemma A (a reading is reachable).** Let $h$ be a reachable history and $h_0$ a reading of $h$ that keeps, for every opening in $h$, the columns it opens. Then $h_0$ is reachable. *Proof.* By induction along $h$. The program's position after a prefix is the same on both (`after_eq_of_readsFewer`). A read, a challenge and a proof of work are the same events. A commitment's word in $h_0$ is partly shaped: every column is empty or holds the leaf of the word of $h$, which is partly shaped. An opening's rows are the leaves of the committed word at the opened positions modulo $2^{\text{height}}$, provided they have the commitment's width (`answer`); $h_0$ holds the same leaves there. $\square$ A prefix of a reading is a reading of the prefix. In Lean a word is a function of all positions with the period $2^{\text{height}}$, and a reading has to be defined with that period.

**Lemma P (from a reading to R).** Let the run accept. Let $a$ be a boundary or a group end of the listed history, and $b$ a later boundary, a later group end, or the end of the run, with no opening after $a$ up to $b$. Let $h_0$ be a reachable reading of the prefix up to $b$. If $h_0$ is doomed at $a$ and not at $b$, then R holds. *Proof.* After $a$ the run alternates prover moves and groups up to $b$; when $a$ is a group end, the first step after it is a prover move. By (D2) a prover move keeps doom on $h_0$. So there is a boundary $h_1$ between $a$ and $b$ at which $h_0$ is doomed, such that $h_0$ is not doomed at the end $h_2$ of the group of $h_1$. The group opens no column, the prefix of $h_0$ at $h_1$ is a reachable reading of $h_1$, and the events of the group are challenges, the same on $h_0$ and on the listed history. This is `BadChallenges` at $(h_1, h_2)$. $\square$ The case of a group end is used once, in step 1 of theorem E with $a = e_{r-1}$, a history that ends with an opening.

**Lemma O (the reading of the opened columns stays doomed).** Let the run accept through the listed answers, and let $\rho^\circ$ be the reading of the listed history that keeps, of every committed word, exactly the columns opened in the run. Assume $t_i < A_i$ at every level. Then R holds, or $\rho^\circ$ is doomed at every boundary and every group end from $a_0$ to $g_{r-1}$.

*Proof.* $\rho^\circ$ is reachable by lemma A. It lists at most $t_i < A_i$ columns of $W_i$. So on $\rho^\circ$ the word $W_0$ has no candidate and every list is empty. By (D1) $\rho^\circ$ is doomed at $a_0$: the announced value is good and the root has its shape on every accepted run (`good_of_readSizes`, and the shape as in `doomed_of_not_extracted`), and there is no candidate. Now go along the run. A prover move keeps doom by (D2). At a group without an opening, if $\rho^\circ$ is doomed at its start and not at its end, R holds, with $\rho^\circ$ as the reading. At the query group of a level $j < r - 1$, (D4) says that $\rho^\circ$ is doomed at $e_j$ exactly when it is doomed at $g_j$ and every member of the list of $W_{j+1}$ violates the glued claim; the list is empty. These are all the groups before $g_{r-1}$. $\square$

Lemma O delivers, on $\rho^\circ$, every conjunct of the doom at these boundaries: the frozen condition $\Gamma$, the conditions $\mathrm{Val}$ and the bookkeeping $\mathrm{Book}_i$. None of them has to be proved separately.

**Lemma C (two readings that differ in one word).** Let $i \ge 1$ and let $h_1$, $h_2$ be reachable readings of the prefix of the listed history up to $a_i$ that keep the same columns of $W_0, \dots, W_{i-1}$. If $h_1$ is doomed at $m_{i-1}$, so is $h_2$. If $h_1$ is doomed at $a_i$, then $h_2$ is doomed at $a_i$ exactly when the list of $W_i$ on the columns $h_2$ keeps is separated at $z$ and every member of it violates the glued claim. *Proof.* The two readings are the same history before the commitment of $W_i$. By (D5) the dooms of $h_1$ and $h_2$ at $m_{i-1}$ have the same conjuncts except the shape of the commitment of $W_i$, which both have. At $a_i$ they have the same conjuncts except the three that read $W_i$: the shape, the separation and the violation. For the direction from $h_1$: its doom gives all the common conjuncts. $\square$ The glued claim is the same on both readings: its weight and target are computed from the challenges, the scalars and the opened rows, which a reachable reading keeps.

**Lemma S (the next list is separated).** Let the run accept through the listed answers, $t_j < A_j$ at every level, and $1 \le i \le r - 1$. Then R holds, or the members of $\mathrm{List}_{\Lambda_i}(W_i)$ have distinct values at the out-of-domain point $z$ of level $i - 1$. *Proof.* Let $\sigma$ be the reading of the prefix up to $o_{i-1}$ that keeps all listed columns of $W_i$ and, of every earlier word, the opened columns. It is reachable by lemma A, since $W_i$ is not opened before $o_{i-1}$. By lemma O, R holds or $\rho^\circ$ is doomed at $m_{i-1}$, and then $\sigma$ is doomed at $m_{i-1}$ by lemma C. The group from $m_{i-1}$ to $o_{i-1}$ opens no column. If $\sigma$ is not doomed at $o_{i-1}$, R holds by lemma P. If it is, (D3) gives the separation of the list of $W_i$ on the columns $\sigma$ keeps, which are $\Lambda_i$. $\square$

**Lemma L (a level backwards).** Let the run accept through the listed answers, and assume $A_j \ge 2^{\kappa_j} + 1$ and $t_j < A_j$ at every level. Let $0 \le i \le r-1$. Let $U$ be a codeword of $C_i$ with one lane that satisfies the running claim $(\Phi_i, \sigma_i)$ at $b_i$, and let $S$ be the set of columns of $\Lambda_i$ where $U$ and $c_i$ agree, with $|S| \ge A_i$. Then R holds, or there is an interleaved codeword $V$ of $C_i$ with $2^{\ell_i}$ lanes that agrees with $W_i$, on every lane, at every column of $S$, and such that:

- for $i \ge 1$, $V$ satisfies the glued claim at $e_{i-1}$;
- for $i = 0$, $V$ is the encoding of a stack $q$ that satisfies the leanISA relation at the announced sizes for the public input.

*Proof.* Assume R does not hold. For a set $\rho \subseteq S$ with exactly $A_i$ elements, let $\rho^*$ be the reading of the prefix up to $b_i$ that keeps the columns $\rho$ of $W_i$ and, of every earlier word, the opened columns. It is reachable by lemma A: $W_i$ is not opened before $b_i$. No group between $a_i$ and $b_i$ opens a column: for $i \ge 1$ these are the fold rounds of level $i$, and for $i = 0$ everything from the root to the end of level 0's fold rounds.

*Not doomed at $b_i$.* On $\rho^*$ the folded word is $c_i$ on the listed columns $\rho$. $U$ agrees with it on all $A_i$ columns of $\rho$, so $U$ is in its list, and $U$ satisfies the claim. By (D3), $\rho^*$ is not doomed at $b_i$.

*Not doomed at $a_i$.* Otherwise lemma P gives R.

*A member for every $\rho$, when $i \ge 1$.* By lemma O, $\rho^\circ$ is doomed at $a_i$. The readings $\rho^\circ$ and $\rho^*$ keep the same columns of the words before $W_i$. A member of the list of $W_i$ on $\rho$ agrees with $W_i$ on at least $A_i$ columns of $\rho$, so on all of $\rho$; by lemma U there is at most one, since $A_i \ge 2^{\kappa_i}$, and a list of at most one member is separated. By lemma C, $\rho^*$ is doomed at $a_i$ unless the list of $W_i$ on $\rho$ has a member that satisfies the glued claim. So it has one. Call it $V_\rho$; it equals $W_i$ on $\rho$.

*A member for every $\rho$, when $i = 0$.* By (D1), $\rho^*$ is doomed at $a_0$ unless some candidate $q_\rho$ of $W_0$ on $\rho$ satisfies the relation. So there is one. Its encoding $V_\rho$ agrees with $W_0$ on at least $A_0$ columns of $\rho$, so on all of $\rho$.

*One member for all $\rho$.* Let $\rho, \rho' \subseteq S$ have $A_i$ elements and share $A_i - 1$ of them. $V_\rho$ and $V_{\rho'}$ both equal $W_i$ on the shared columns, and $A_i - 1 \ge 2^{\kappa_i}$, so they are equal by lemma U. Any two subsets of $S$ with $A_i$ elements are joined by a chain of such exchanges. So all $V_\rho$ are one codeword $V$, and $V$ equals $W_i$ on the union of the $\rho$, which is $S$ because $|S| \ge A_i$. For $i = 0$ the stack is one $q$, because the encoding of stacks is injective (`encStack_injective`). $\square$

The lemma does not look inside the fold rounds and does not use leanVM's fold rule or the count of exceptional fold challenges. A column where the fold of $W_i$ agrees with $U$ and a lane of $W_i$ is not a codeword lane needs no event of its own: a set $\rho$ that contains it has an empty list at $a_i$ and a member at $b_i$, which is R.

### 3.4 The theorem

**Theorem E.** Let the answers `hash` and `perm`, the program, the public input, the list $L$ and the proof $\pi$ be such that the verifier accepts (`Accepted`), and let the extractor of section 2, on the hash and the index of the list, return no valid execution. Assume $A_i \ge 2^{\kappa_i} + 1$ and $t_i < A_i$ at every level of the announced shape. Then Unlisted, Collision, R or Q holds.

*Proof.* Assume none of the four.

**Step 0, the listed run.** Without Unlisted the verifier accepts through the listed answers. Without Collision the index's answers are the listed answers at every input the run asks, by lemma M (a) and 1.1. So E1 is the run through the listed answers: it does not stop, and its layout, roots, fold challenges and residual are those of the listed history. Without Collision the listed answers are injective (`collision_of_not_answersInj`), the listed history is reachable (`reachable_listedHistory`), and by lemma M (b) the words of E2, with their sets $\Lambda_i$, are the listed history's. So the $c(v)$ of E3b are the values of $c_i$.

**Step 1, the residual is supported.** By lemma O, $\rho^\circ$ is doomed at $g_{r-1}$. Suppose $G_r$ violates the glued claim at $e_{r-1}$. Then $\rho^\circ$ is doomed at $e_{r-1}$ by (D4). It is not doomed at acceptance by (D2), and no opening follows $e_{r-1}$. Lemma P, from the group end $e_{r-1}$, gives R. So $G_r$ satisfies the glued claim, and without $Q_{r-1}$ it is supported: $\langle \Phi_{r-1}, G_r\rangle = \sigma_{r-1}$, and $\mathrm{Enc}_{\kappa_{r-1},R_{r-1}}(G_r)$ agrees with $c_{r-1}$ on at least $A_{r-1}$ columns of $\Lambda_{r-1}$.

**Step 2, a level.** Suppose that at level $i$ the message $G$ the extractor holds satisfies $(\Phi_i, \sigma_i)$ and that $U = \mathrm{Enc}_{\kappa_i,R_i}(G)$ agrees with $c_i$ on at least $A_i$ columns of $\Lambda_i$. Call this $H_i$. Step 1 is $H_{r-1}$. The set $S_i$ of E3c is the set of columns of $\Lambda_i$ where $U$ and $c_i$ agree, and $|S_i| \ge A_i \ge 2^{\kappa_i}$, so the extractor does not stop. Lemma L gives $V_i$ equal to $W_i$ on $S_i$. Every lane of $V_i$ is a codeword, so on $T \subseteq S_i$ the lane of $W_i$ has the values of a polynomial of degree below $2^{\kappa_i}$, and E3d returns its coefficients, the message of the lane of $V_i$. So after E3e the extractor holds the joined message $G_{V_i}$ for $i \ge 1$, and for $i = 0$ the stack $q$ of lemma L. The join of E3e is leanVM's `joinMsg`, and at level 0 the block of lane $u$ is that of `blockOf`.

**Step 3, a query group.** Let $i \ge 1$. $V_i$ agrees with $W_i$ on $S_i$, so it is a member of $\mathrm{List}_{\Lambda_i}(W_i)$, and it satisfies the glued claim at $e_{i-1}$. By lemma S the list is separated at $z$. Without $Q_{i-1}$, $V_i$ is supported: $G_{V_i}$ satisfies $(\Phi_{i-1}, \sigma_{i-1})$ and $\mathrm{Enc}_{\kappa_{i-1},R_{i-1}}(G_{V_i})$ agrees with $c_{i-1}$ on at least $A_{i-1}$ columns of $\Lambda_{i-1}$. This is $H_{i-1}$.

**Step 4, the stack.** Steps 2 and 3 run from $i = r-1$ down to $0$. At level 0 the extractor holds a stack $q$ that satisfies the leanISA relation at the announced sizes, and the sizes are admissible (`good_of_readSizes`). leanVM's `candidateExecution_of_extracted` gives a valid execution as the value of the candidate run of $q$ at the verifier's layout for those sizes, which is the announced layout. That is what E4 returns. This contradicts the hypothesis. $\square$

**What the proof uses.** The facts (D1) to (D5); the Lean theorems `leanVmSpec_D_commit`, `good_of_readSizes`, `candidateExecution_of_extracted`, `encStack_injective`, `reachable_listedHistory`, `after_eq_of_readsFewer`, read as statements; the two shape facts of 1.6; and lemmas M, U, A, P, O, C, S and L. It does not use leanVM's analysis of the bus, the sumchecks, the Keccak reduction, ring switching, the batching or the fold rounds, the list bounds, or the Johnson bound beyond the two shape facts.

### 3.5 Transcripts tried against the theorem

These are accepted transcripts and lists on which one could expect the extractor of section 2 to fail with none of the four events. They were tried here and in the referee report. None gives a failure with no event.

- *A valid stack, a wrong round polynomial in level 0, a later challenge that restores the claim.* No event. Every word is an honest codeword, so every $S_i$ is all of $\Lambda_i$ and the extractor succeeds. A lemma about one fold round would be false on this transcript; lemma L compares only $a_0$ and $b_0$.
- *The same in the front: the bus, the table sumcheck, the Keccak reduction, ring switching, the batching.* All of it lies between $a_0$ and $b_0$ and is absorbed by lemma P on the reading. No statement about the front's local dooms is used.
- *A wrong round polynomial in a fold round of a level $i \ge 1$, restored by the next challenge.* For a set $\rho$ the one member of the list of $W_i$ on $\rho$ then violates the glued claim, so the reading is doomed at $a_i$ and not at $b_i$: R.
- *$W_0$ close to two codewords, the front run for the first and the opening for the second.* The reading that keeps $W_0$ where it agrees with the second has that stack as its only candidate. Either it satisfies the relation and the extractor returns it, or the reading is doomed at $a_0$ and not at $b_0$: R.
- *A word $W_i$ whose listed columns agree with two codewords.* The set $S_i$ is defined from the message the extractor holds, and lemma L speaks of that set only.
- *A column where the fold of $W_i$ agrees with the codeword and a lane of $W_i$ does not.* R, by the remark after lemma L.
- *A word $W_{i+1}$ that is not the fold of the codeword near $W_i$.* $Q_i$, or the member is supported and the extractor follows it. An example: an honest proof up to level $i$, then a codeword $W_{i+1}$ whose message satisfies the running claim and is not the folded message, with positions that fall where the two encodings agree. No present event holds, the present extractor succeeds, the extractor of section 2 stops at level $i$, and $Q_i$ holds. So Q is needed.
- *A later word listed completely that is far from the codeword except at the opened positions.* $Q_i$ at a level whose word is complete.
- *A later word listed on fewer than $A_j$ agreeing columns, with everything else honest.* $Q_j$, with $W_j$ incomplete.
- *Two members of the list of $W_i$ with one value at $z$.* R, by lemma S.
- *A residual that violates the glued claim.* R in the tail, from $e_{r-1}$, by step 1.
- *A prover that lists only the columns it opens.* $Q_{r-1}$ with an incomplete word: the residual is unsupported.
- *The last level with $2^{\kappa} \le t$* (for instance $\kappa = 2$, $t = 30$), *and only the opened columns of $W_{r-1}$ listed.* The extractor does not stop at this level, and $Q_{r-1}$ holds all the same. The event is not necessary for a failure, which the theorem does not claim.
- *An honest prover that leaves one unopened column of $W_0$ out of the list.* No event, and the extractor succeeds, because the column is absent and not selected. With zeros in place of the mark, and fold challenges at which the encoding is zero at that column, the extractor would return a wrong stack with no event.
- *A list that repeats an input.* The index holds one distinct input, and lemma M applies.
- *Two listed columns with the same leaf.* Both are listed, and nothing in the proof separates columns by their leaves.
- *Repeated query positions.* Fewer distinct opened columns; nothing changes.
- *A reading on which doom does not hold.* The proof uses "doomed" only for the reading of the opened columns, where lemma O proves it, and for readings that lemma C compares with it.
- *A level with $2^{\kappa_i} \le |S_i| < A_i$.* The extractor goes on with an interpolant. Under the hypotheses of step 2 this does not happen; when it happens an event holds or a later step returns nothing, and the theorem covers both. The extractor needs no threshold table for this reason.
- *A stack that satisfies the relation and whose run exceeds the step cap.* Excluded by leanVM's `haltingRunC_eq_of_extracted`: the steps are at most the rows of the witness, which are at most the cap.
- *Acceptance through the full answers with other challenges than the listed run's.* Excluded: both runs read the same stream with the same permutation, and the sponge absorbs no opening.

Lemma A is used for readings that drop columns of a word before that word is opened. No reading in the proof drops a column that its prefix opens.

## 4. The densities

### 4.1 R

The repository proves that at every reachable boundary the share of the group's challenges that are bad on it, discounted by the proof of work before the group, is at most $2^{-128}$ (`badChallengesDensity`, the statement `BadChallengesDensity`):

```math
2^{-\min(g, 64)} \cdot \Pr_{\text{challenges}}\big[\texttt{BadChallenges}\ h\ h_e\big] \le 2^{-128},
```

with $g$ the bits of the proof of work that ends $h$. The predicate quantifies over all reachable readings of $h$, so the bound covers every reading the proof of theorem E uses. It is used as it is.

### 4.2 Q

**Lemma Q (the query group for one member).** Fix a reachable history up to $g_i$, $i < r - 1$, in which the members of $\mathrm{List}_{\Lambda_{i+1}}(W_{i+1})$ have distinct values at $z$. Over the group's uniform positions and $\lambda$, the probability that the group's opening is answered and some unsupported member satisfies the glued claim is at most

```math
\Big(\frac{A_i - 1}{n_i}\Big)^{t_i} + \frac{(t_i + 1)\, L_{i+1}}{|E|}.
```

At the last level the probability that an unsupported $G_r$ satisfies the glued claim is at most $((A_{r-1} - 1)/n_{r-1})^{t_{r-1}} + t_{r-1}/|E|$.

*Proof.* Fix the positions. By 1.1 the glued claim of a member $V$ is the vanishing at $\lambda$ of a polynomial of degree at most $t_i + 1$ with the coefficients $d_\Phi = \langle\Phi_i, G_V\rangle - \sigma_i$, $d_z = G_V(z) - y$ and $d_k = \mathrm{Enc}(G_V)(p_k) - c_i(p_k)$; the opened positions are listed, since the opening is answered. A member with a nonzero coefficient satisfies the claim for at most $t_i + 1$ values of $\lambda$, at most $(t_i + 1) L_{i+1}$ values over the list. A member with all coefficients zero has $d_z = 0$, and at most one member $V^*$ has, because $y$ is fixed before the group and the values at $z$ are distinct. If $V^*$ is unsupported and $d_\Phi = 0$, the set $T^*$ of columns of $\Lambda_i$ where $\mathrm{Enc}(G_{V^*})$ and $c_i$ agree has fewer than $A_i$ elements, and all coefficients $d_k$ vanish only if every position is in $T^*$. The positions are independent and uniform among the $n_i$ columns (`retExp_sampleQueries_le`), so this has probability at most $((A_i - 1)/n_i)^{t_i}$. At the last level there is one message, no out-of-domain coefficient and degree $t$. $\square$

This is the argument of leanVM's query rule (`exists_agreeSet`, `card_lambda_bad_le`, `escRet_queryFrag_le` and the three for the last level) with "every member of the list of $c_i$ violates $(\Phi_i,\sigma_i)$" replaced by "the member is unsupported". leanVM's argument uses its hypothesis only to conclude that the one member with the right value at $z$, if it satisfies $(\Phi_i, \sigma_i)$, agrees with $c_i$ on fewer than $A_i$ listed columns. The statements of leanVM's lemmas carry the violation of the whole list, so they are not reused as they are (section 8).

**With the proof of work.** The two bounds are leanVM's `eQuery` and `eQueryFinal`. Every query group follows a proof of work of 17 bits, and the discounted bounds are terms of leanVM's `whirEps`, which is at most $2^{-128}$ at every admissible shape (`levelEps`, `deployed_spec_hyps`). So the discounted density of Q at a boundary $g_i$ is at most $2^{-128}$. The bound has no slack: at $\mu = 30$, $R = 4$, level 0, the first term alone is $\big((A_0 - 1)/n_0\big)^{57} \cdot 2^{-17} = 2^{-128.0001}$.

### 4.3 Each bad set is fixed before its group's challenges

Let $L \subseteq L'$ be lists such that no two inputs of $L'$, the IV input included, have one digest. The hypothesis on Keccak needs: an event on the history read on $L$ is an event with the same challenges at a boundary of the history read on $L'$.

**Lemma T (readings compose).** If $h_0$ is a reading of $h_1$ and $h_1$ a reading of $h_2$, then $h_0$ is a reading of $h_2$. *Proof.* Event by event. For two commitments: a column of the first word is empty or holds the second's leaf, and a column of the second is empty or holds the third's. So a column of the first is empty or holds the third's leaf. $\square$ The repository has reflexivity and the closure under prefixes and suffixes (`readsFewer_refl`, `ReadsFewer.take`, `ReadsFewer.drop`) and no transitivity.

**Corollary (R on a larger list).** If R holds on $L$ at a boundary $h_1$ with group end $h_2$, then the history read on $L'$ has a boundary $h_1'$ and its group end $h_2'$, of the same lengths and with the same events up to the words, such that $h_2'$ is reachable and `BadChallenges` holds at $(h_1', h_2')$. *Proof.* The run through $L$ accepts, so the run through $L'$ makes the same moves and its history, cut at the length of $h_2$, is read by $h_2$ with fewer columns (`xrun_readsFewer`, `listedHistory_readsFewer`). Let $h_0$ be the reading of $h_1$ that witnesses `BadChallenges`. By lemma T it is a reading of $h_1'$. The group has no commitment and no opening, so its events are the same on both histories (`eq_of_readsFewer_noCommit`), and "doomed at $h_0$, not doomed after the group" is the same statement. Boundaries and group ends do not depend on the words. $\square$ The repository's `escapeInBadChallenges` is this statement for the case that the witness is the history read on $L$ itself. It does not cover a reading; lemma T is the step it lacks.

**Proposition ($Q_i$ over a complete $W_i$ on a larger list).** Let $Q_i$ hold on $L$ and let $W_i$ be complete on $L$. Then on $L'$, $Q_i$ holds at the same boundary $g_i$ with the same challenges, or R holds at a group that ends at or before $o_i$.

*Proof.* The run through $L$ accepts, so the run through $L'$ accepts with the same scalars, challenges, positions and opened rows. An opening accepted through $L$ is accepted through $L'$, and $L'$ has no collision, so a column that is listed on $L$ is listed on $L'$ with the same leaf (the argument of lemma M). $W_i$ is complete on $L$, so it is the same word on $L'$, with the same $\Lambda_i$ and the same $c_i$. The running claim $(\Phi_i, \sigma_i)$, the point $z$, the answer $y$ and the glued claim are computed from the scalars, the challenges and the opened rows, so they are the same. Let $i < r - 1$ and let $V$ be the unsupported member on $L$ that satisfies the glued claim. On $L'$ the word $W_{i+1}$ lists the columns it lists on $L$, with the same leaves, and possibly more; so $V$ agrees with it on at least $A_{i+1}$ listed columns and is a member of the list on $L'$. "Unsupported" is a statement about $G_V$, $(\Phi_i,\sigma_i)$, $c_i$ and $\Lambda_i$, so $V$ is unsupported on $L'$, and it satisfies the same glued claim. The list on $L'$ can have more members than the list on $L$. If its members have distinct values at $z$, this is $Q_i$ on $L'$. If not, lemma S on $L'$ gives R on $L'$; in its proof R arises at the group from $m_i$ to $o_i$ or, through lemma O, at an earlier group without an opening. At the last level there is no list: the residual is the same message, it is unsupported on $L'$ and satisfies the glued claim, which is $Q_{r-1}$ on $L'$. $\square$

The argument is the referee report's; it was checked here and has no further referee. The report places R at the out-of-domain group of level $i$. That is not exact: by the proof of lemma S, R can also arise at an earlier group without an opening. This changes nothing in section 5, where every group of the history read on $L'$ is charged alike. Over an incomplete $W_i$ the proposition fails, as it does for the present events: a longer list can list more columns of $W_i$ and turn an unsupported member into a supported one.

## 5. The local game

This section restates, for the events R and Q, the game for a proof's challenge groups of [salted-spec.md](salted-spec.md), section 3, and its bounds, section 4. The other three games of that note are unchanged.

**ZT-P′.** The player receives the salt $\rho$ and the seed $\sigma$ and outputs a list $L$ of byte strings and pairs of a public input of eight lanes and a proof of the guest. It wins if $L$ with the IV input has no collision under the keyed hash and for some pair the verifier with IV $\sigma$ accepts and, on the history read through $L$, R holds or $Q_i$ holds at a level $i$ whose word $W_i$ is complete on $L$.

**The density $\delta_P'$.** The supremum, over public inputs and reachable boundaries $h$ of the verifier's program, of $2^{-\min(g,64)}$ times the probability, over the uniform challenges of the group after $h$, that the group's end is bad. The end is bad when the group opens no column and the challenges are bad on $h$ (`BadChallenges`), or when $h$ is a boundary $g_i$, the next list is separated at $z$, and at the group's end an unsupported member, or at the last level the unsupported residual, satisfies the glued claim. By 4.1 the first kind has discounted probability at most $2^{-128}$, and by 4.2 the second. A boundary's group either always or never opens a column (1.1), so $\delta_P' \le 2^{-128}$. Without that fact, which has no Lean statement, $\delta_P' \le 2^{-127}$.

**The bound in the two-oracle model** (the hash a random function, the duplex's permutation call an independent random function): a player that with the challenger makes at most $e$ oracle queries wins with probability at most

```math
e\,\delta_P' + 7\,e^2 \cdot 2^{-256}.
```

*Proof.* It is the proof of the bound for ZT-P in salted-spec.md, section 4.6, with two changes. Let $L'$ be the set of hash payloads queried in the game. Off the collision event of that proof, $L'$ has no collision and contains $L$. *Case A, R on $L$:* by the corollary of 4.3 the history read on $L'$ has a reachable boundary with the same challenges that are bad on it. *Case B, $Q_i$ with $W_i$ complete on $L$:* by the proposition of 4.3 the history read on $L'$ has $Q_i$ at the boundary $g_i$, or R at a boundary whose group opens no column, with the same challenges. The anchor call of the group, the reconstruction of the boundary from the log before that call, and the reader are as there: that the word under a named root is the same on the final log and on the log before the call makes the reconstructed boundary the one read on $L'$. The reader outputs 1 when the group's end is bad in the sense above; its measure is at most $\delta_P'$. The reader decides R, which ranges over all readings; the charging lemma does not ask it for a running time. $\square$

**The bound in the ideal model with advice** (a uniform permutation, $S$ bits of advice written before the salt, at most $e$ permutation calls of the player and the check): by theorem I of salted-spec.md, whose three steps do not look inside the game,

```math
U_P'(S, e) = 2e\,\delta_P' + 14\,e^2 \cdot 2^{-256} + 2\,e^2 \cdot 2^{-508} + \alpha_S(S, e), \qquad \alpha_S(S,e) = \big(24(S+512)\,e + 6\big) \cdot 2^{-256} + \big(24(S+512) + 16\big)\,e^2 \cdot 2^{-512}.
```

The constants are those of the present game. The Keccak-f inside leanVM's doom stays the fixed function in this model, as there.

**The reduction.** Theorem R of salted-spec.md, section 5.3, takes theorem E in place of the present statement about one proof. Unlisted and $Q_i$ with $W_i$ incomplete are the break of awareness, which the bounded event excludes. A collision among the listed inputs is a win of the collision game. R and $Q_i$ with $W_i$ complete, with no collision, are a win of ZT-P′. The records for ZT-P′ are those for ZT-P: the list and each node's public input and proof. So under the hypothesis of that note in its form on the local games, at $\tau$ steps per evaluation,

```math
\Pr_\rho[\,\text{root accepted} \wedge \text{a claim not held} \wedge \text{no awareness break}\,] \le 2e\,\big(2^{-128} + 2^{-177}\big) + 43\,e^2 \cdot 2^{-256} + 8\,e^2 \cdot 2^{-508} + 4\,\alpha_S(S, e), \qquad e = \Big\lfloor \frac{t + t_E + t_W}{\tau} \Big\rfloor + w,
```

with $t$ the adversary's budget, $t_E$ the tree extractor's (section 6), $t_W$ the writer's and $w$ the check cost. The constants $43 = 1 + 3 \cdot 14$, $8 = 4 \cdot 2$ and $4\alpha_S$ are the sums over the four games. The check cost is unchanged: the check of ZT-P′ runs the verifier once for every pair, as the check of ZT-P does. For $e$ below $2^{100}$ the bound is $2^{-127} e$ to the precision used below.

**Two remarks on the game.** In salted-spec.md the name "(Q)" is the fact that a group either always or never opens a column, and not the event Q of this note. And the win condition of ZT-P′ is not known to be decidable by a program of bounded cost: R ranges over all readings, and Q needs the lists. For the bound in the ideal model this does not matter. For a hypothesis on a fixed function it does, since a game without a referee cannot be lost in an experiment.

**Awareness in the ideal model.** That the awareness event is rare when the list is the adversary's query log is a sketch in salted-spec.md for the present event. For the new event it needs Q over a partly listed word to be rare. Lemma Q gives the bound $((A_i-1)/n_i)^{t_i}$ for a history fixed before the positions. The step from the log at that time to the final log is open, as it is for the present event.

## 6. The cost

All prices are word operations of leanVM's cost machine. $N$ is the length of the list, $D = \lfloor \log_2 (N+2) \rfloor + 1$ the number of levels of a sorted map of $N$ entries, $W = \lfloor (D+1)/64 \rfloor + 1$ the limbs of a position in it ($W = 1$ for $D \le 62$), and $n$ the number of distinct nodes of the tree. A proof's size is its shape $(\mu, R)$, which fixes $r$, $\kappa_i$, $R_i$, $h_i$ and $t_i$. Each line says whether its formula is a theorem of leanVM or the repository, or an estimate. No program of the new parts is written. The digests are priced for Keccak-256, as the repository's tree program prices them.

### 6.1 Once for the tree

**The seed.** The repository's `seedBudget`: $2^{38.5}$.

**The digests of the listed inputs.** $c_H\,N + 3$ with $c_H = 4 \cdot 774000 + 8286 = 3104286 = 2^{21.57}$: the test of an input's length and, for an input of at most 512 bytes, four blocks of Keccak-256 at 774000 a block. This is the repository's `listedEvaluationsBudget` with its `keccakBlockBudget`, a term of the budget that `treeExtractorRunningTime` proves for the present tree program. An input of 64 bytes takes one block and one of 384 bytes three, so the term is an upper bound.

**The index.** $c_I(D)\,N + 9$ with

```math
c_I(D) = 31 \cdot 512 + 162 D^2 + 537 D + 145 + W\,\big(9 D (D+2) + 2 (D+1)\big) + 11, \qquad c_I(D) = 171 D^2 + 557 D + 16030 \ \text{ at } W = 1.
```

This is leanVM's theorem `preimageIndex_cost` for at most $2^D$ pairs of at most 512 bytes, with its `preimageStepPrice`, proved of the compiled `preimageIndex`. At $D = 39$ it is $297844 = 2^{18.18}$ an input.

**A lookup.**

```math
c_L(D) = D\,\big(20 + (162 + 9W)(D + 2)\big) + 42, \qquad c_L(D) = 171 D^2 + 362 D + 42 \ \text{ at } W = 1.
```

This is leanVM's bound of a lookup in a preimage index (`getPre_cost`, in the form of `preimageLookupE_cost`). leanVM proves it for its two indexes. For the preimage index of the pairs it needs the map's invariant and the bound of its weights (the analogue of `evaluationsIndex_bounds`), to be proved. At $D = 39$ it is $274251 = 2^{18.07}$.

**The node table.** An estimate: a lookup and an insertion in a sorted map whose keys are a level, a statement digest and a proof, compared in full where digests agree. A proof of the largest shape has fewer than $2^{16}$ words. With leanVM's price of a sorted map on byte keys this is below $2^{32}$ a visit, and there are at most $16n + 1$ visits.

### 6.2 At a node

**The replay.** At most 12674 permutation calls (leanVM's count of a verifier run, as the repository uses it) at 335259 a call (`keccakF_cost`, proved), and $c_L(D) \sum_i t_i\,(h_i + 1)$ for the lookups: $2^{32.3}$ at the largest shape, where $\sum_i t_i (h_i + 1) = 4329$. The verifier's arithmetic between the calls is not priced; to be proved. leanVM's verifier cost statement counts hash and permutation queries and not machine steps.

**The inversions.** For commitment $i$ with leaves of $w_i$ words, $w_0 = 64$ and $w_i = 48$ later:

```math
\mathrm{inv}_i(D) = 2^{h_i}\,\big(2\,c_L(D) + 468\,w_i + 30760 + 5\,h_i\big).
```

This is the form of leanVM's theorem `subtreeLeavesWithC_cost`, which is proved for the zero-filled inversion at any width and any bound of a lookup's price. For the marked inversion it is an estimate. At the largest shape $\sum_i \mathrm{inv}_i$ is $2^{47.4}$ at $D = 28$ and $2^{48.3}$ at $D = 41$.

**The algebra of the backward pass.** Estimates from three proved constants: 345 per entry and stage of a transform on words of $K$ (the coefficient in the definition `fastPathPrice`; the theorem that bounds the fast path by it was not opened), 27 for a product in $K$ (`kMulCall`), 2823 for an inverse (`invK_cost`). A transform on entries of $E$ is three on words of $K$. With $\lambda_0 = 64$ and $\lambda_i = 48$ words of $K$ per column:

```math
\begin{aligned}
\text{encode}_i &= 3 \cdot 345 \cdot \kappa_i\, n_i, \\
\text{fold}_i &= 27\, m_i\, 2^{\ell_i}\, n_i, \qquad m_0 = 3,\ m_i = 9, \\
\text{lanes}_i &= \lambda_i \big(345\,(2 h_i\, n_i + \kappa_i 2^{\kappa_i}) + 2 \cdot 27 \cdot 2^{\kappa_i}\big), \\
\text{locator}_i &= 2 \cdot 27 \cdot 4^{\kappa_i} + 2823\,(2^{\kappa_i} + 1) \quad \text{directly}, \\
\text{locator}_i &\approx 3 \cdot 345 \cdot \tfrac{\kappa_i(\kappa_i+1)}{2}\, 2^{\kappa_i} + 41\, \kappa_i\, 2^{\kappa_i} + 345\, \kappa_i\,(n_i + 2^{\kappa_i}) + 2823\,(2^{\kappa_i} + 1) \quad \text{by the product tree}.
\end{aligned}
```

In the tree's formula the first term is the three transforms of every product, the second the pointwise products of the tree and the $\kappa_i 2^{\kappa_i - 1}$ products of the derivative, the third the values of the derivative on $D$ and of $Z_T$ on the coset, and the last the inverses. At the largest shape, as $\log_2$:

| Level | Encode | Fold | Lanes | Locator, directly | Locator, tree |
|---|---|---|---|---|---|
| 0 | 42.6 | 40.3 | 48.3 | 53.8 | 42.8 |
| 1 | 41.3 | 38.9 | 46.8 | 45.8 | 40.1 |
| 2 | 40.0 | 37.9 | 45.7 | 37.8 | 38.5 |
| 3 to 5 | below 39 | below 37 | below 45 | below 30 | below 38 |

In all $2^{53.8}$ with the direct locator and $2^{49.1}$ with the tree. With the cheaper step 3 of 2.5 the lanes of level 0 would be $2^{47.4}$.

**The candidate's run.** leanVM's `runWithTables_cost` and `runnerTablesPrice` (proved): $(366041 + 36\ell + 936\kappa)\, s + 45 \cdot 2^{\kappa} + 1738$ for the run of at most $s$ steps, $s$ the layout's step cap, and $(74\kappa + 121)\, 2^\kappa + (74\ell + 121)\, 2^\ell + 73\ell + 357$ for the address tables, taken at $\kappa = \ell = 30$. leanVM's `stackRunPrice` is the first formula at $s = 2^{35}$. One candidate is run, where the present budget runs up to $2^{12} + 1$.

**The guest witness decoder.** leanVM's `guestWitnessDecoderBudget` for an execution of $s$ steps and a memory of $2^{m}$ words, with $\lambda_s = \lfloor\log_2(s+1)\rfloor$: $(s+1)(2^{21} + 2^{13} \lambda_s) + (70m + 374 + 2^{23} + 2^{14}\lambda_s)\, 2^m + 2^{37}(\lambda_s + 16)$. It is part of leanVM's statement of guest soundness; the repository bounds it at $s = 2^{35}$, $m = 30$ (`decoderBudget_le`).

**The statement digest and the memory copy:** $2^{48.5}$, the repository's terms.

### 6.3 The step cap

The run and the decoder are priced at a bound $s$ on the steps of an extracted execution. The extractor's run stops at the layout's step cap, the sum of the heights of the six opcode tables, the memory and the bytecode (`stepCap`).

- **$2^{35}$: proved.** `stepCapLite_le`, for at most six tables of height at most $2^{30}$ and a memory and a bytecode of at most $2^{30}$. The repository's budgets use it.
- **$2^{33}$: to be proved, by arithmetic.** Under the same hypotheses the sum is at most $6 \cdot 2^{30} + 2^{30} + 2^{30} = 2^{33}$. The proof of `stepCapLite_le` gives this with its constant changed.
- **$2^{30}$: to be proved, by a lemma that is not in the sources.** The names `stepCap_le_stack` and `stepCap_le_maxMu` occur only in a module docstring of leanVM's formalization. What is proved there is that each of the eight tables owns a committed column, that these columns are in distinct tables, and that their heights sum to the step cap (`not_isVirtual_capCol`, `capCol_injective`, `sum_kappa_capCol`). Missing is the step that distinct committed columns occupy disjoint blocks of the stack, so that the sum is at most $2^{\mu} \le 2^{30}$.

So the provable budget today is the one at $2^{35}$. As $\log_2$:

| Step bound $s$ | Decoder's budget | Run and tables | Status |
|---|---|---|---|
| $2^{35}$ | 56.35 | 53.59 | proved |
| $2^{33}$ | 54.73 | 51.59 | arithmetic to be proved |
| $2^{30}$ | 53.42 | 48.61 | a lemma to be proved |

### 6.4 The list's length

The lengths of this section count distinct inputs for a proof whose words have pairwise different leaves, as the words of a proof of a real statement have. In a tree of height $h$ a set of $a$ leaves and the nodes above them is then at least $\sum_{j=0}^{h} \lceil a/2^j \rceil$ inputs, about $2a$, with equality when the leaves are the first $a$ columns. Three lengths matter.

- **Below $\sum_i \sum_j \lceil 2^{\kappa_i}/2^j \rceil$ the extractor returns nothing.** E3c needs $2^{\kappa_i}$ listed columns of every $W_i$. At the largest shape this is $2^{25.1}$ inputs.
- **Below $\sum_i \sum_j \lceil A_i/2^j \rceil$ an accepted proof with honest later rounds breaks awareness.** A level with fewer than $A_i$ listed columns that agree with the later rounds' codeword has an unsupported member that passes its query group, which is $Q_i$ with $W_i$ incomplete. At the largest shape this is $2^{27.3}$ inputs. It is the least length on which theorem E promises an output.
- **A list that holds every word completely has $\sum_i (2^{h_i + 1} - 1)$ inputs.** At the largest shape this is $2^{30.0}$.

The referee report gives the second length as the one the extractor needs to succeed. That is not exact in two ways. The extractor itself needs the first length, and the second is what the awareness clause needs. And both are lengths for words with pairwise different leaves: equal leaves and equal subtrees are one input each, so a word with repeated leaves needs fewer inputs, down to $h + 1$ for a constant word. The conclusion drawn from it stands for the proofs that matter: a list of $2^{20}$ inputs is below both lengths at the largest shape, so a node of that shape is not priced at $N = 2^{20}$.

A tree of $n$ distinct nodes of the largest shape needs $n$ times these lengths when its proofs share no leaves. The numbers below are at $N = n \cdot 2^{27.3}$ ("least") and $N = n \cdot 2^{30.0}$ ("complete").

### 6.5 A node and the tree

**The formulas.**

```math
\begin{aligned}
t_E(N, n) &= \mathrm{Seed} + N\,\big(c_H + c_I(D)\big) + 12 + n \cdot \mathrm{Node}(D) + (16n + 1)\, c_V, \\
\mathrm{Node}(D) &= 12674 \cdot 335259 + c_L(D) \sum_i t_i (h_i + 1) + \sum_i \mathrm{inv}_i(D) + \mathrm{Algebra} + \mathrm{Run}(s) + \mathrm{Decoder}(s, m) + \mathrm{Digest},
\end{aligned}
```

with $c_V \le 2^{32}$ the node table's price of a visit, $\mathrm{Algebra} = \sum_i (\text{encode}_i + \text{fold}_i + \text{lanes}_i + \text{locator}_i)$, and the other terms as in 6.1 and 6.2. A node's terms are at its proof's shape; as a budget over all proofs they are taken at the largest shape, at the step bound $s$ and at $m = 30$. For a tree of depth $d$, $n \le (16^{d+1} - 1)/15$ (`length_extractTree_le`).

**A node at the largest shape**, with the tree locator, as $\log_2$, at $D = 39$:

| Part | $s = 2^{35}$ | $s = 2^{33}$ | $s = 2^{30}$ | Basis |
|---|---|---|---|---|
| Replay, hashing and lookups | 32.3 | 32.3 | 32.3 | proved constants; arithmetic not priced |
| Inversions | 48.2 | 48.2 | 48.2 | estimate in a proved form |
| Algebra | 49.1 | 49.1 | 49.1 | estimate |
| Run and tables | 53.59 | 51.59 | 48.61 | proved at $2^{35}$ |
| Decoder's budget | 56.35 | 54.73 | 53.42 | proved at $2^{35}$ |
| Digest and memory copy | 48.5 | 48.5 | 48.5 | proved |
| **Node** | **56.6** | **54.9** | **53.6** | |

The node's figure changes by less than 0.02 between $D = 28$ and $D = 41$. With the direct locator the three totals are $2^{56.8}$, $2^{55.5}$ and $2^{54.7}$. The present node is $2^{82.0}$, the list decoder's worst-case price.

**The tree.** The bound of section 5 at $\tau = 1$ and $t \ll t_E$ is $2^{-127}\, t_E$. All nodes are of the largest shape. As $\log_2$:

| Distinct nodes $n$ | List | $N$ | Once for the tree | $t_E$, $s = 2^{35}$ | Bound | $t_E$, $s = 2^{33}$ | Bound | $t_E$, $s = 2^{30}$ | Bound |
|---|---|---|---|---|---|---|---|---|---|
| 1 | least | 27.3 | 49.0 | 56.6 | −70.4 | 55.0 | −72.0 | 53.7 | −73.3 |
| 1 | complete | 30.0 | 51.6 | 56.6 | −70.4 | 55.1 | −71.9 | 53.9 | −73.1 |
| 40 | least | 32.6 | 54.3 | 61.9 | −65.1 | 60.3 | −66.7 | 59.0 | −68.0 |
| 40 | complete | 35.3 | 57.0 | 61.9 | −65.1 | 60.4 | −66.6 | 59.3 | −67.7 |
| 273 | least | 35.4 | 57.1 | 64.7 | −62.3 | 63.1 | −63.9 | 61.8 | −65.2 |
| 273 | complete | 38.1 | 59.8 | 64.7 | −62.3 | 63.2 | −63.8 | 62.0 | −65.0 |
| 1300 | least | 37.7 | 59.4 | 66.9 | −60.1 | 65.3 | −61.7 | 64.0 | −63.0 |
| 1300 | complete | 40.3 | 62.0 | 67.0 | −60.0 | 65.4 | −61.6 | 64.3 | −62.7 |

The rows at 273 nodes are a full tree of depth 2. The rows at 40 and 1,300 nodes are the sizes named for aggregation trees of 30,000 and of 900,000 signatures; those sizes are taken as given and were not derived here. A tree whose proofs are smaller than the largest shape needs a shorter list, and its bound is no larger than its row's as long as the budgets of the run and the decoder are those of the row.

With an adversary of $t = 2^{64}$ steps the bound is $2^{-127}(t + t_E)$: at $s = 2^{35}$ it is $2^{-62.7}$ for 40 nodes, $2^{-61.6}$ for 273 and $2^{-59.9}$ for 1,300, on either list. The form of the hypothesis that does not charge the extractor's steps gives $2^{-63.0}$ at $t = 2^{64}$ for every tree.

**What dominates.** The decoder's budget and the run, $n$ times. The work on the list is $N \cdot 2^{21.7}$, of which the digests are $N \cdot 2^{21.57}$ and the index $N \cdot 2^{18.2}$; in the table it is at most $2^{-4.9}$ of $t_E$ at $s = 2^{35}$ and at most $2^{-2.2}$ at $s = 2^{30}$.

**The three ways to hold the index, at depth 2, 273 nodes, $s = 2^{35}$.**

| Index | Bound, least list | Bound, complete list |
|---|---|---|
| The preimage index, once (2.7) | $2^{-62.3}$ | $2^{-62.3}$ |
| leanVM's index on evaluations, once, at its budget term | $2^{-62.2}$ | $2^{-61.7}$ |
| leanVM's index on evaluations, at every node, at its budget term | $2^{-57.9}$ | $2^{-55.1}$ |

leanVM's budget term for the index and the leaves is $(N + 2^{30})\,(D'+3)^2\,(2^{15} + 2D' + 2)$ with $D' = \lfloor \log_2(N+2) \rfloor$, the second summand of `leanVmKnowledgeExtractorBudget`, about $2^{25.5}$ an input at these lengths. Most of it is the map from inputs to first answers, whose keys are whole inputs. With the index at every node the step bound does not matter: the three values of $s$ give the same figure to one decimal. The second and third rows are the referee report's figures and reproduce.

### 6.6 What the figures rest on

- **Proved in leanVM or the repository, as constants or formulas:** the price of the permutation, of a block and of a digest of a listed input; the price of an entry of the preimage index; the price of a lookup, up to the invariant lemma of 6.1; the form of an inversion's price; the run and the address tables at the step cap $2^{35}$; the decoder's budget at $2^{35}$ steps; the statement digest, the memory copy and the seed.
- **Arithmetic from proved hypotheses:** everything at $s = 2^{33}$.
- **Open:** everything at $s = 2^{30}$.
- **Estimates of programs that are not written:** the replay's arithmetic, which is not priced at all; the marked inversions; the whole algebra of E3; the node table; and that the new program as a whole costs the sum of its parts with no further overhead.

At $s = 2^{35}$ the proved parts of a node are $2^{56.55}$ and the estimated parts $2^{49.7}$, a ratio of $2^{6.9}$. If the estimates are low by a factor of 10, a node at $s = 2^{35}$ is $2^{56.7}$ in place of $2^{56.6}$, and every bound of that column grows by 0.1 in the exponent. At $s = 2^{33}$ the ratio is $2^{5.2}$ and at $s = 2^{30}$ it is $2^{3.8}$; there the same error gives 0.3 and 0.7, so the column at $2^{30}$ depends on the estimates. The work on the list rests on proved constants, but for a program that is not written, and under the keyed hash on the reuse of the key's state (2.7); without that reuse a digest takes six blocks, and the bounds for 273 and 1,300 nodes on complete lists stay $2^{-62.3}$ and $2^{-60.0}$.

## 7. Status

"Refereed" means confirmed by the referee report on this specification.

| Statement | Where | Status |
|---|---|---|
| The ladder, the order of a level's moves, the folds, the lists, the thresholds | 0, 1.1 | Read in leanVM's sources; refereed |
| $A_i \ge 2^{\kappa_i} + 1$ and $t_i < A_i$ at all 60 shapes | 1.6 | Computed here and in the referee report, same values; the first follows from the Lean lemma `two_pow_mul_lt_thr_sq`; the second has no Lean statement |
| The rules (C1) to (C5) of the calculus | 1.2 | Read off the definitions; refereed |
| The doom in the levels of the opening, $\Gamma$, $\mathrm{Val}$ and the bookkeeping conjuncts | 1.3 | Read off leanVM's specifications; refereed, conjunct by conjunct |
| The forms of the dooms in the bus and the table sumcheck | 1.3 | Read as forms; not unfolded leaf by leaf, here or in the referee report; no step of the proof uses them |
| (D1), (D2) | 1.4 | Lean theorems `leanVmSpec_D_commit` and the fields of `Spec.toCert`, for reachable histories |
| (D3), (D4), (D5) | 1.4 | Read off 1.3; refereed |
| The computed doom equals the certificate's on reachable histories | 8 | Lean theorem `leanVmDoomDecides`; it does not give the conjuncts of (D3) to (D5) and is not the route to them |
| The extractor for one proof | 2.1 to 2.6 | Defined here as an algorithm; no program written |
| Lemma M (b), the marked inversion | 2.3 | Proved; refereed; the zero-filled form is the Lean theorem `committedWordC_eq` |
| Lemma M (a), the hash answers through the index | 2.1, 2.3 | Proved here; not refereed |
| The erasure decoder's fast form | 2.5 | Proved; refereed |
| The cheaper step 3 | 2.5 | Pointed out in the referee report; proved here; not refereed; not used in the prices |
| The locator by a product tree for $Z_T$, the leading term carried apart | 2.5 | The identities proved here; the referee report confirms the count once the leading term is carried apart; the tree as a program is a design |
| The tree extractor with one index and a node table | 2.7 | Specified here; no new mathematical statement; not refereed; no program written |
| Lemma U | 3.3 | Proved; refereed; Lean: `eq_of_isInterleavedCodeword_of_agreeOn` |
| Lemmas A, P, O, C, S, L | 3.3 | Proved; refereed; lemma P in its statement from a boundary or a group end |
| Theorem E | 3.4 | Proved; refereed; step 0 with lemma M (a) not refereed |
| That every present event is among R and Q on a list without a collision | 3.1 | Proved; refereed |
| The comparison of the two awareness events, the honest transcript, the hybrid extractor | 3.2 | Proved; refereed |
| That no split avoids the stronger demand | 3.2 | The referee report's argument |
| The split by the completeness of $W_i$ alone | 3.2, 4.3, 5 | The referee report's argument; checked here, with R placed as in 4.3; no further referee |
| The density of R | 4.1 | Lean theorem `badChallengesDensity` |
| Lemma Q and its bound after the proof of work | 4.2 | Proved; refereed against leanVM's lemmas |
| Lemma T and R on a larger list | 4.3 | Proved; refereed |
| A group either always or never opens a column | 1.1, 5 | Read off the program; half is the Lean lemma `mustOpen_queryFrag`; no Lean statement of the rest |
| The bounds for ZT-P′ in the two-oracle model and with advice | 5 | By the proofs of salted-spec.md with the two cases of section 5; refereed for the split by all words; case B for the split by $W_i$ checked here only |
| The reduction with theorem E | 5 | As theorem R of salted-spec.md, which is conditional on that note's givens |
| Awareness as a theorem of the ideal model | 5 | Open; a sketch for the present event |
| The prices of a digest, an index entry, a lookup, the run, the decoder, the statement digest and the seed | 6.1, 6.2 | leanVM's and the repository's proved formulas, evaluated; the lookup needs one invariant lemma |
| The prices of the marked inversions, the algebra, the node table; the replay's arithmetic | 6.1, 6.2 | Estimates; to be proved; no program |
| The step cap $2^{35}$ | 6.3 | Lean theorem `stepCapLite_le` |
| The step cap $2^{33}$ | 6.3 | Arithmetic; to be proved |
| The step cap $2^{30}$ | 6.3 | Open; a docstring in leanVM's sources, with three of its ingredients proved |
| The three list lengths | 6.4 | Computed here from leanVM's tables; the second and third agree with the referee report's |
| The numbers of 6.5 | 6.5 | Computed here from the formulas; not refereed; the two rows with leanVM's index agree with the referee report's |
| A referee program that decides a win of ZT-P′ | 5, 8 | Open |

## 8. A plan for the formalization

Each step stands by itself and can be merged without the later ones.

**Step 1, the extractor as a definition.** In leanVM's formalization beside the present extractor, or in the fork the repository pins.

- New: the marked inversion (`subtreeLeavesWith` and `leafOfWith` with the empty leaf where a preimage is missing) and lemma M, both parts. The index's answers. A replay that records the events other than the words; the repository's `listedRoots` already reads the roots off the same run. The ladder from the announced shape. The fold of a leaf, which is the kernel of the verifier's `enforcedSum`. The loop E3 with interpolation as its reference definition.
- Reused unchanged: `novelFwd` for the encoding, which leanVM proves on all $2^{\kappa+R}$ points of the domain (`novelFwd_getD`), as E3a needs; `preimage`, `preimageIndex` and `preimageIn_preimageIndex`; `candidateExecutionIn` with its theorems `candidateExecutionIn_valid` and `candidateExecution_of_extracted`; the layout and the step cap.
- **The replay against the listed history.** E1 records events without words by a computable run, and theorem E reads the listed history, which is built with a classical choice of leaves. A lemma that the two have the same events, the same roots and the same returned values is needed; `listedRoots` covers the roots.
- First theorem: whatever the extractor returns is a valid execution. It needs nothing of sections 1 and 3.

**Step 2, the erasure decoder.** Its specification is interpolation, which CompPoly has. Its fast form needs the additive transform with a shift and its inverse, which CompPoly has for values in a module over the field, so for $E$ over $K$ (`AdditiveNTT/Coset.lean`: `ntt` with a shift, `inetwork`). leanVM's own `novelInv` is proved on the first $2^\kappa$ points only (`novelInv_eval`), so it does not give step 5. CompPoly has a unique decoder with errors and no erasure decoder, no erasure locator and no product tree in the novel basis; leanVM's product tree is over hypercube tables.

- New: the identities for $Z$ of 2.5, the equality of the fast form with interpolation, and the direct locator. The product tree is an optimisation for after the cost statement exists.
- **A bridge between the two novel bases.** The decoder is stated in CompPoly over a general basis (`novel`, `ntt`, `inetwork`), while the extractor's encoding and the lists are in leanVM's `enc` and `novelBasis`. Needed: the equality of the two bases and of the two orders of the points at leanVM's basis, or the decoder's specification in leanVM's terms.
- The decoder is of use outside this project, so CompPoly is the place for it.

**Step 3, the statement about one proof.** In the repository.

- **The shape of an accepted run.** Every lemma speaks of the boundaries $a_i, b_i, m_i, o_i, g_i, e_i$ of the listed history with the values returned there (the state after the folds, $z$, $y$, the positions, $\lambda$, the rows, the residual) and of the index of $W_i$ among the commitments. A statement that an accepted history decomposes in this way, with these values, is the base of this step. leanVM does this up to the stack's root only (`after_bind_ret`, `commitStack_after_ret`, `readSizes_ret` in `doomed_of_not_extracted`).
- **The positions.** The form of the glued claim in 1.1, which lemma Q and the definition of Q use, rests on `enfOf_eq`, and that needs every returned position below $n_i$ and every opened row of the width. The second is `length_of_answer`. The first is a property of the values `sampleQueries` returns and has no statement on histories; it is to be proved.
- The events: R as a definition over `BadChallenges`, Q beside it in `RecursionStatement/Events.lean`, with "supported" and the split by the completeness of the level's word (`Complete` at the root of $W_i$, in place of `CompleteAt`).
- **The doom at the boundaries, (D3) to (D5): directly from leanVM's specifications.** Unfold `leanVmSpec` along the history with leanVM's lemmas for a sequence, `bindD_none`, `bindD_some` and `bindD_after`, as in 1.3. The route through the repository's executable doom is not taken. `leanVmDoomDecides` is an equivalence of two predicates of whole histories and carries no conjuncts; on the executable side they appear only after the same positional unfolding (of `bindB`, a match on `retSplit` of each sub-program), and then as Booleans that run the list decoder (`glueCB`, `violC`, `oodSepC`) and have to be turned back into `Viol` and `OodSep` (`violC_iff`, `oodSepC_iff`), with the frozen condition at the point read off the claims (`pubPointOf`) and not at the chosen one. State (D5) for two histories that are equal before the commitment of $W_i$. For lemma C the repository's lemmas on histories alike up to the words (`after_sameH`, `retSplit_sameH`) and on commitments with fewer columns (`listedO_subset_of_commitsFewer`, `laneO_eq_of_commitsFewer`, `iListOn_subset_of_agree`, `oodSep_of_agree`) are of use.
- Lemma A, with readings defined on all positions with the word's period; lemma P from a boundary or a group end; lemmas O, C, S and L, and theorem E, against leanVM's `LevelCode`, `iListOn`, `foldsN`, `decode`, `joinMsg`.
- The two shape facts of 1.6: the first from `two_pow_mul_lt_thr_sq`, the second as a decidable statement over the certificates with `certThr` and `certThr_eq`.
- **Lemma Q, proved again.** leanVM's `exists_agreeSet`, `card_lambda_bad_le`, `escRet_queryFrag_le` and the three for the last level carry the violation of the whole list twice, as a hypothesis and in the conclusion (through `QueryGood` and the callback of `escRet_queryFrag_le`). Lemma Q needs both replaced by statements about unsupported members, so these lemmas are proved again with new statements, along the same lines. Reused as they are: `retExp_queryFrag_le`, `card_glue_bad_le`, `pow_frac_le`, `card_filter_exists_le`. Then a density statement for Q beside `BadChallengesDensity`.
- **The fact that a group either always or never opens a column**, as a Lean statement about the program, beside `mustOpen_queryFrag`. It is needed for $\delta_P' \le 2^{-128}$; without it the density is $2^{-127}$.
- Lemma T, the corollary and the proposition of 4.3 beside `escapeInBadChallenges`.
- Replaced: `Recursion/Core.lean`, the present statement about one proof. Not needed for the theorem: `Recursion/ListExtraction.lean`, which relates the present extractor's zero-filled word to the listed history's, and `Recursion/Escape.lean` as far as it serves the step from a doomed run to an escape.

**Step 4, the extractor as a program of the cost machine, with its price.**

- Reused: the prices of the transforms, the runner, the sorted maps and the field's functions (leanVM's `Cost/Bounds/`); the compiled preimage index with `preimageIndex_cost`, and the lookup with `getPre_cost`; the form of `subtreeLeavesWithC_cost` for the marked inversion; the repository's compiled Keccak with its price (`Recursion/TreeProgram/Keccak.lean`, `KeccakCost.lean`).
- New: the node program with the index as an input in place of the list of evaluations. The invariant of the preimage index of the pairs, for the lookup's price. The verifier's run compiled to the machine and priced; leanVM's compiled extractor replays the verifier's first two steps only, and this is the largest new item on the cost side. Then the marked inversions, the loop and the erasure decoder with their prices.
- The step cap: restate `stepCapLite_le` at $2^{33}$, then prove the block lemma for $2^{30}$, and restate the repository's `decoderBudget_le` with the result.
- Not needed for this extractor: leanVM's index on evaluations with its map of first answers, its list decoder, its fast form and their prices (`Protocol/Extraction/Fast/`, `Cost/Bounds/PM*`, `RothRuckenstein`).

**Step 5, the tree and the reduction.**

- `Recursion/Tree.lean`, `Aggregation.lean` and the salted tree (`Recursion/Salted/`) use the statement about one proof through its conclusion and the extractor through `nodeExecution` and `nodeExecutionAt`. They change in the name of the extractor, in the awareness event ($Q_i$ with $W_i$ incomplete in place of `IncompleteQueryEscape`) and in the witness event (R or $Q_i$ with $W_i$ complete in place of `WitnessEscape`).
- The tree program of 2.7: the digests and the index once, the node table, and the node program at every distinct node. Its budget is $t_E(N, n)$ of 6.5, a function of the number of distinct nodes and of the output's size, which is the form the salted statement asks (`TreeExtractor`, `TreeExtractor.Extracts`). In the unsalted cost statement (`RecursionStatement/Cost.lean`) the node's run takes the index in place of `listedEvaluations`, `nodeExtractorBudget` becomes $\mathrm{Node}(D)$ without the decoder, and `treeExtractorBudget` gains the index's term beside `listedEvaluationsBudget`. `Recursion/TreeProgram/ExtractorCost.lean` changes to the new program and budget; `DecoderCost.lean` takes the new step bound.
- The salted game for a proof's challenge groups (`WinsProof` in `RecursionStatement/Salted/Games.lean`) becomes ZT-P′.
- The witness game's referee program (`RecursionStatement/Check.lean`, `Doom.lean`, `Doom/`, with `witnessCIReferee_iff`) decides the present witness event by evaluating the computed doom on the listed history. A referee for ZT-P′ has to decide R, a statement over all readings, and Q. It is open. The executable doom lists candidates with leanVM's list decoder, so that decoder stays in the build as long as the referee does.
- The bounds against an ideal hash for the present events (`Recursion/Rom/`, `Recursion/Rpm/`, the theorem `coreEvents_rom`) are about awareness and the witness game together. They have to be proved again for the new events: at groups without openings through `badChallengesDensity`, which they do not use today, and at query groups through lemma Q. They are evidence and not part of the theorem, so this step can come last.

**Order.** Steps 1 and 2 are independent of each other and of the rest. Step 3 needs the definition of step 1 and the specification of step 2, not the fast form. Step 4 needs steps 1 and 2. Step 5 needs steps 3 and 4.

## Sources

- [LCH14] *Novel Polynomial Basis and Its Application to Reed–Solomon Erasure Codes.* FOCS 2014; read in the version [arXiv 1404.3458v2](https://arxiv.org/abs/1404.3458), 10 pages. Cited: Lemma 3 on pp. 4–5 (the derivative of a subspace polynomial is a constant); Algorithm 2 on p. 6; the product of the message polynomial with the locator of the erasures and equations (37) and (38) on p. 7; the appendix, equations (44) to (49) on p. 9, where the locator's values are computed from a table of discrete logarithms. The referee report checked the four citations against the paper.

**Read in leanVM's formalization,** as definitions and statements: the calculus of specifications with its rules and leaves; the assembly of the verifier's specification; the specifications of the fold rounds, of a level with and without a next level, of the tail, of the levels and of the stacked opening; the level code, the lists, the folds, the out-of-domain separation, the query lemmas; the candidates and the doom at the root; the statements of the front phases' pre- and postconditions; the extractor, its reference definitions, the Merkle inversion with a preimage lookup, the preimage index and the index on evaluations; the candidate run and the step cap; the certificate table and the query table; the prices and budgets cited in section 6. **In the repository:** the events, the statement about one proof and its proof, the bad challenges and the lemmas on readings, the executable doom's rules and its top level, the tree extractor, the salted tree with its distinct nodes and the salted statement's tree extractor, the cost statements. **In CompPoly:** the declarations of the coset transform.

**Not checked.** The proofs of the Lean theorems cited. The bus and the table sumcheck leaf by leaf. The operation counts behind the estimates of section 6. The proofs of salted-spec.md that section 5 builds on (the charging lemma, the facts off the collision event, theorem I and theorem R), which are taken as given. That an honest run has no R on a complete list, which follows from the density of R as an expectation and is not proved. The sizes of aggregation trees named in 6.5.

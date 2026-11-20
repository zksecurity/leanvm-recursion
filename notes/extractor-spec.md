# The erasure-decoding extractor: specification and correctness theorem

Research note, 2026-11-20. It is the one specification of an extractor for a single leanVM proof that does not list-decode: it follows the later rounds of the proof backwards from the final polynomial, finds at every level the listed columns where the committed word agrees with the codeword those rounds determine, and decodes from them. It consolidates [erasure-extractor.md](erasure-extractor.md) (the proposal) and [extractor-referee.md](extractor-referee.md) (its referee report), applies the report's repairs, and is written to be read without them. It reads this repository at revision `0d563ac`, leanVM's formalization at the pinned revision `8d96fc4`, ArkLib at `31ff7dd` and CompPoly at `e28da34`. Nothing here is checked by Lean, and no Lean was run. Section 7 says for every statement whether it is proved here and refereed, proved here and not refereed, taken from a Lean theorem, or open.

## Answers in short

1. **The extractor.** Replay the verifier on the proof to get the shape of the opening, the roots, the fold challenges of every level and the final polynomial. Invert every commitment's Merkle tree through the list, marking a column whose leaf the list does not hold as absent. From the last level to the first: encode the message held so far, fold the level's word with the level's challenges on its listed columns, keep the listed columns where the two agree, and interpolate every lane of the word on $2^{\kappa}$ of those columns. The lanes of the first level are the stack, which is run as leanVM's extractor runs a candidate.
2. **The theorem.** If the verifier accepts and the extractor returns no valid execution, then one of four events holds: an unlisted input, a collision among the listed inputs, a group of challenges without an opening that is bad on the listed history in the sense the repository already defines (event R), or a query group at which a member of the next list passes although its encoding is not close to the folded word (event Q). The proof is written out in section 3. It uses the certificate's doom at six kinds of boundary, in the forms of section 1.3, two Lean theorems about doom, and five lemmas proved here.
3. **What the proof rests on.** The unfolding of leanVM's doom in section 1.3 was done by hand from the definitions of leanVM's calculus. The referee report confirmed the statements about the levels of the opening. The bookkeeping conjuncts and the dooms in front of the opening, which the report left unchecked, are no longer assumed: lemma O obtains them from a reading that stays doomed, so the proof needs their form only where section 1.3 gives it.
4. **Repairs applied.** The inversion marks absent leaves (the proposal's read them as zeros, and then the extractor could fail with no event). The proof has one lemma per level in place of the proposal's lemma per fold round, which is false at the first level. The two statements about doom that were wrong are replaced by the true ones. The transitivity lemma for readings on a larger list is stated and proved.
5. **New here.** Lemma O (the reading that lists only the opened columns stays doomed, or R holds) and lemma C (two readings that differ in one word have dooms that differ in that word's list only). They replace the report's lemma G and close the bookkeeping. A lemma that a reading is a reachable history. The exact comparison of the awareness assumption with the present one, and a hybrid extractor that keeps the present assumption at the price of the list decoder's running time. The step cap: the bound that leanVM's sources prove is $2^{35}$, the same hypotheses give $2^{33}$, and $2^{30}$ needs a lemma that is stated in a docstring and not proved.
6. **Cost.** At the largest proof size a node costs about $2^{56.8}$ word operations with the budgets leanVM proves, of which the guest witness decoder's budget is $2^{56.35}$. With the step cap at $2^{33}$ it is $2^{55.6}$, and at $2^{30}$ it is $2^{54.8}$. The present node costs $2^{82}$. The prices of the new parts are estimates of programs that are not written.
7. **Not refereed.** Sections 1.3 and 1.4 beyond the level statements, lemmas R, O, C and the proof of theorem E as it now stands, the comparison of the awareness assumptions, the locator through the product of the kept columns, and the cost figures at step cap $2^{33}$.

## 0. Notation

**Fields and codes.** $K$ is the field of $2^{64}$ elements and $E$ its cubic extension, the field of the challenges. For $v < 2^{64}$, $x_v \in K$ is the element whose bits are those of $v$, so $x_v + x_{v'} = x_{v \oplus v'}$. $X_j$ is the novel polynomial basis: $X_j$ has degree $j$. For $\kappa$ and $R$ with $\kappa + R \le 64$, the encoding of a message $g$ of $2^\kappa$ entries is the word $\mathrm{Enc}_{\kappa,R}(g)(v) = \sum_{j < 2^\kappa} g_j X_j(x_v)$ for $v < 2^{\kappa+R}$ (leanVM's `enc`). Its words form the code $C_{\kappa,R}$, the Reed–Solomon code of dimension $2^\kappa$ on the $n = 2^{\kappa+R}$ points $x_v$.

**Interleaved words.** A word with $2^\ell$ lanes on $n$ columns assigns to every column $v$ and lane $u$ an element of $E$. It is an interleaved codeword when every lane is in the code. Its message is the list of the lanes' messages (`decode`), and for a codeword $V$ with $2^\ell$ lanes of $C_{\kappa,R}$ the joined message $G_V$ has $2^{\ell+\kappa}$ entries, entry $u + 2^\ell j$ being entry $j$ of lane $u$: the lane bits are the low bits (`joinMsg`).

**The ladder.** A stack of $2^\mu$ words of $K$, $16 \le \mu \le 30$, is opened at a rate exponent $R \in \{1,2,3,4\}$ by levels $i = 0, \dots, r-1$. Level 0 folds $\ell_0 = 6$ variables and every later level $\ell_i = 4$. With $\kappa_i = \mu - \sum_{j \le i} \ell_j$ the levels continue until $\kappa_{r-1} \le 5$. The rate exponents are $R_0 = R$ and $R_{i+1} = R_i + 3$. Level $i$ has the code $C_i = C_{\kappa_i, R_i}$ on $n_i = 2^{\kappa_i + R_i}$ columns and a number $t_i$ of query positions from a table. A pair $(\mu, R)$ in these ranges is an admissible shape; there are 60.

**At the largest size**, $\mu = 30$ and $R = 4$:

| Level | $\ell_i$ | $R_i$ | $\kappa_i$ | $\log_2 n_i$ | $t_i$ |
|---|---|---|---|---|---|
| 0 | 6 | 4 | 24 | 28 | 57 |
| 1 | 4 | 7 | 20 | 27 | 33 |
| 2 | 4 | 10 | 16 | 26 | 23 |
| 3 | 4 | 13 | 12 | 25 | 18 |
| 4 | 4 | 16 | 8 | 24 | 15 |
| 5 | 4 | 19 | 4 | 23 | 12 |

**Committed words.** Commitment $i$ is the Merkle root of a tree with $n_i$ leaves. A leaf holds the $2^{\ell_i}$ lanes of one column: 64 words of $K$ at level 0, stored in reversed order (lane $u$ is word $63 - u$), and $3 \cdot 2^{\ell_i}$ words at later levels, three words for each element of $E$. The word under the root is $W_i$. An honest lane $u$ of $W_i$ is $\mathrm{Enc}_{\kappa_i,R_i}$ of block $u$ of a message of $2^{\kappa_i + \ell_i}$ entries. At level 0 the message is the stack, and there the lane bits are the high bits: lane $u$ encodes the cells $j + 2^{\kappa_0} u$, $j < 2^{\kappa_0}$ (`blockOf`).

**Folding.** One fold of a word $O$ with a challenge $s$ is the word with lanes $(1-s)\,O(2u) + s\,O(2u+1)$ (`foldN`); it binds the low lane bit. The fold of $W_i$ with all $\ell_i$ challenges $s_i$ of level $i$ has one lane and is written $c_i$: $c_i(v) = \sum_u \mathrm{eq}(s_i, u)\, W_i(v)[u]$.

**Histories.** leanVM's verifier is a program whose runs are lists of events (`Ev`): a scalar read from the proof, a challenge, a proof of work, a commitment with its word, and an opening with the rows it returned. A prover move is a read, a proof of work or a commitment. A boundary is a history that is empty or ends with a prover move. A group is the run of challenges and openings after a boundary, up to the place where the program makes the next prover move or accepts (`GroupEnd`). A history is reachable when it is a run of the program in which every commitment's word is partly shaped (every column is empty or has the commitment's width) and every opening returns the rows of the committed words (`Reachable`).

**The list and the listed history.** With a fixed hash there is no query log. The adversary outputs a list $L$ of hash inputs. The listed history (`listedHistory`) is the history of the verifier's run with the hash answering only the listed inputs and the verifier's own IV input. In it the word of a commitment holds, at a column, the leaf of an opening that climbs to the root through listed inputs, and the empty leaf if there is none. A column is listed when its leaf has the commitment's width. $\Lambda_i$ is the set of listed columns of $W_i$.

**Lists and candidates.** For a word $O$ with $2^\ell$ lanes and listed columns $\Lambda$, $\mathrm{List}_\Lambda(O)$ is the set of interleaved codewords of the level's code that agree with $O$, on all lanes, on at least $A$ columns of $\Lambda$ (`iListOn`). Here $A = A_i = \lceil (\sqrt{\rho_-} + \eta_i)\, n_i \rceil$ with $\rho_- = (2^{\kappa_i} - 1)/n_i$ and a slack $\eta_i$ from a table is the level's threshold (`LevelCode.thr`), and the list has at most $L_i$ members (`listMax`, `card_iListOn_le`). The candidates of $W_0$ are the stacks whose encoding agrees with $W_0$ on at least $A_0$ listed columns (`Candidates`). leanVM proves $A_i \ge 2^{\kappa_i}$ (`two_pow_le_thr`).

**Claims.** A claim is a pair $(\Phi, \sigma)$ of a weight, a multiaffine function of the remaining variables, and a target in $E$. A message $g$ satisfies it when $\sum_x \Phi(x)\, g(x) = \sigma$ (`claimSum`), and a codeword satisfies it when its message does. The verifier's running claim at a point of the opening is the pair of its running weight and running target (`runW`, `WhirStateT.target`). $\mathrm{Viol}_\Lambda(O, (\Phi,\sigma))$ says that every member of $\mathrm{List}_\Lambda(O)$ violates $(\Phi,\sigma)$ (`Viol`).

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

where $G_V(z)$ is the multilinear extension of $G_V$ at $z$ (`glueMid_runW`, `glueMid_target`, `enfOf_eq`, `claimSum_inducedWeight`). The lemma `enfOf_eq` needs every opened position to be listed.

The last level (`finProg`) has, after its fold rounds, the residual $G_r$, a message of $2^{\kappa_{r-1}}$ entries sent in the clear, in place of a commitment and an out-of-domain point. Then come the proof of work, the query group, and the query intro polynomial. The glued claim of the last level is about $G_r$: it holds exactly when $(\langle \Phi, G_r\rangle - \sigma) + \lambda \sum_{k<t} \lambda^k (\mathrm{Enc}_{\kappa_{r-1},R_{r-1}}(G_r)(p_{k+1}) - c_{r-1}(p_{k+1})) = 0$ (`glueFin_runW`, `glueFin_target`). The tail rounds, a plain sumcheck on $G_r$, and a terminal check end the run.

**Four points that an implementation has to get right.** The public-input phase is one challenge between the table sumcheck and the Keccak reduction. The two intro polynomials of a level are prover moves, so the query group ends before the second one. At level 0 the lanes of a leaf are its words in reversed order. In the listed history an unlisted column holds the empty leaf, while leanVM's computed committed word (`committedLeaves`) holds a leaf of zeros there.

**Openings.** The program opens columns at one place, the query group of a level, and that group follows a proof of work. So no group in front of level 0's query group opens a column, and a group either always or never opens a column. The repository proves the first half for the query group (`mustOpen_queryFrag`); the second half is read off the program's text and has no Lean statement.

### 1.2 How the calculus composes doom

leanVM's doom is a predicate $D$ on histories, the field `D` of the certificate `leanVmCert`. The certificate is built from a specification of the whole program (`leanVmSpec`, `Spec.toCert`), and a specification's doom `D h₀ l` is a predicate of a start history $h_0$ and the local history $l$ after it. The certificate's doom is the specification's from the empty history (`toCert_D`). The following rules are read off the definitions.

- **(C1) Sequence** (`Spec.bindD`). For a program $p$ followed by $f$: strictly inside $p$ the doom is $p$'s. At the history where $p$ returns it is $p$'s there and the start doom of $f$. After that it is $f$'s alone, taken from the history at which $p$ returned.
- **(C2) Leaves.** The doom of a read, a commitment, a proof of work, a challenge or an opening, after its one event, is its postcondition at the new history, and before the event it is its precondition (`Spec.readE`, `commitP`, `grindP`, `sampleD`, `queryD`). The doom of a sub-program without prover moves is its postcondition where it returns and true before (`noMoveD`).
- **(C3) An existential precondition** (`Spec.exPre`). For a family of specifications indexed by a witness: the doom is "some witness's precondition holds at the start history, and the doom of the chosen witness's specification holds". The first conjunct is evaluated once, at the start history.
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

$\Gamma$ and $\mathrm{Val}$ depend on the committed words only through the candidates of $W_0$ and the shape of its commitment. $\Gamma$ is true when $W_0$ has no candidate and its commitment has the shape.

**In front of the opening.** Before the stack's root the doom is false (`leanVmSpec_D_nil`, `readSizesSpec`). After the root it is the root's postcondition, with the start doom of the bus, which the postcondition implies: the announced layout is the verifier's layout at some sizes $s$, no candidate of $W_0$ satisfies the leanISA relation at $s$ for the public input (`CommitDoom`, the relation `M3Holds`), and the stack's shape (`CommitPost`, `commitSpec_D`, `realSpec_D`). In the bus and the table sumcheck every leaf's doom is of one form: the stack's shape at the root, and "no candidate of $W_0$ puts the current statement in the current relation" (`HDoom`), with conditions on the number of scalars read. After $h_T$ the dooms of the public input, the Keccak reduction and ring switching are $\Gamma$, $\mathrm{Val}$ and "no candidate of $W_0$ satisfies" a predicate of the phase (`PubPost`, `KeccakPre`, `RingPre`, `RingPost`), and after the batching challenge "no candidate satisfies the batched claim" with the shape (`WhirPre`). I read the forms of these predicates and did not unfold the bus and the table sumcheck leaf by leaf. The repository's executable doom is that unfolding in Lean (`busTableB`, `tablePhaseB`, `restPubB`), and the proof below uses the front only through (D1), (D2) and the dependence of $\Gamma$ and $\mathrm{Val}$ on $W_0$ alone.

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

**How this was read.** From `foldRoundsSpec`, `midQuerySpec`, `midTailSpec`, `midSpec`, `finQuerySpec`, `finTailSpec`, `finSpec`, `tailSpec`, `levelsSpec`, `whirSpec`, `stackedSpec` and the assembly `restSpec`, `realSpec`, `bodySpec`, `leanVmSpec`, with rules (C1) to (C5). Two places deserve a word. At $e_i$ the query fragment returns, so the doom is its postcondition `GlueC`, and the start doom of the intro polynomial that follows is the same predicate. At $a_{i+1}$ the intro polynomial returns, so its doom there, `GlueC` and the sum condition, is joined with the start doom of level $i+1$, which is `LevelPre` and is implied by them (`levelPre_next`). After the next event the doom is level $i+1$'s alone.

### 1.4 The facts about doom that the proof uses

Each is stated for the certificate's doom $D$ on reachable histories of the verifier's program, readings included.

- **(D1) After the root.** If the announced value is good, the stack's commitment is the history's only commitment and has level 0's shape, and no candidate of $W_0$ satisfies the leanISA relation at the announced sizes, then the history is doomed at $a_0$. Read from `leanVmSpec_D_commit` with `CommitPost`. leanVM's `doomed_of_not_extracted` derives its hypotheses for the history of an accepted run from the events before the root, the root's shape and that its word is partly shaped; all three are the same on a reading.
- **(D2) Prover moves and the end.** A prover move keeps doom, and a history at which the program accepts is not doomed. Read from the certificate's fields `read`, `grind`, `commit` and `final`, which `Spec.toCert` proves for reachable histories.
- **(D3) Doom gives the local statement.** At $b_i$: doomed implies $\mathrm{Viol}_{\Lambda_i}(c_i, (\Phi_i,\sigma_i))$. At $o_i$: doomed implies that $\mathrm{List}_{\Lambda_{i+1}}(W_{i+1})$ is separated at $z$. Read from the table of 1.3.
- **(D4) The query group adds one conjunct.** For $i < r-1$: the history is doomed at $e_i$ exactly when it is doomed at $g_i$ and $\mathrm{Viol}_{\Lambda_{i+1}}(W_{i+1}, \text{glued claim})$. For $i = r-1$: exactly when it is doomed at $g_{r-1}$ and $G_r$ violates the glued claim. Read from `GlueC`, `GlueFinC` and (C1): the outer conjunct does not change inside the opening.
- **(D5) Which words the doom reads.** The doom at $a_i$, $i \ge 1$, is a conjunction in which the word $W_i$ occurs only in three conjuncts: that its commitment has the shape, that $\mathrm{List}_{\Lambda_i}(W_i)$ is separated at $z$, and $\mathrm{Viol}_{\Lambda_i}(W_i, \text{glued claim})$. The doom at $m_{i-1}$ reads $W_i$ only through the shape of its commitment. The other conjuncts read the words $W_0, \dots, W_{i-1}$, the scalars and the challenges. Read from the table of 1.3 and the form of $\Gamma$ and $\mathrm{Val}$.

The shape of a commitment, as the doom reads it, is its height, its width and that its word is partly shaped. A reading has the same heights and widths, and its words are partly shaped because the history's are.

### 1.5 The two statements of the proposal that were wrong

The proposal said that at the start of level 0 and in the fold rounds a history is doomed exactly when every member of the list of the current word violates the running claim, and that after a query group it is doomed exactly when every member of the next list violates the glued claim. Both directions "doomed, so every member violates" hold. The converses fail, because the doom has the further conjuncts of 1.3.

- **In the fold rounds** the doom is $\Gamma \wedge \mathrm{Val} \wedge \mathrm{Book}_i \wedge \mathrm{Viol}$. *A transcript on which the converse fails:* the prover commits the encoding of a valid stack, lists all of it and is honest up to the start of level 0. Then $\Gamma$ is false, because the valid stack satisfies every claim of the front. In the first fold round the prover sends a round polynomial that is not the true one. After the next challenge the one list member violates the running claim, and the history is not doomed at this boundary or at any later one.
- **After a query group** the doom also contains $\Gamma$, $\mathrm{Val}$, the previous level's statement $\mathrm{Viol}_{\Lambda_i}(c_i, (\Phi_i,\sigma_i))$ and the separation at $z$. So "every member of the next list violates the glued claim" gives doom only on a history on which these hold.

The proof of section 3 uses the converse direction only on readings on which lemma O supplies the other conjuncts.

### 1.6 The thresholds

The proof needs, at every level of every admissible shape, $A_i \ge 2^{\kappa_i} + 1$ and $t_i < A_i$. The first holds because $A_i > \sqrt{(2^{\kappa_i}-1)\, n_i}$ with $n_0 \ge 2 \cdot 2^{\kappa_0}$, $\kappa_0 \ge 10$, and $n_i \ge 16 \cdot 2^{\kappa_i}$ at later levels. The referee report computed both from leanVM's tables for the 60 shapes: the least value of $A_i - 2^{\kappa_i} - 1$ is 35 and the least ratio $A_i / t_i$ is $40/30$. I did not recompute them. In Lean they are two decidable statements over the parameter tables.

## 2. The extractor

### 2.1 Input and output

The extractor has the type of leanVM's present one with the permutation added:

```
extractE (prog : LeanIsaProgram) (input : PublicInput) (bytecode : List K)
    (answers : Bytes → Option Digest) (keys : List Bytes)
    (perm : KeccakState → Option KeccakState) (π : Proof) : Option (Execution prog)
```

- `answers` are the hash's answers at the listed inputs and at the verifier's IV input, and `keys` the listed inputs. In the repository these are `listedTable prog hash L` and `L`, with `hash` Keccak-256's answers, or the keyed hash's in the salted mode.
- `perm` is the permutation of the transcript, Keccak-f[1600]. The present extractor (`Extraction.extract`) does not take it, because it reads only the announced sizes and the first root, which the proof's stream holds in the clear. The new one needs the fold challenges, which the sponge computes.
- The output is an execution of the program or nothing. The tree extractor uses it as it uses the present one (`nodeExecution`, `nodeExecutionAt`): it runs the guest's witness decoder on the execution and continues with the children. Whatever the extractor returns is a valid execution for the public input (2.6), which is all the tree's proofs use of an output (`extract_valid`).

As a program of the cost machine it receives the statement's digest, the proof and the Keccak-256 evaluations at the listed inputs, as the present program does, and computes the IV and the sponge itself.

### 2.2 E1: the replay

Run the seeded verifier on $\pi$ with the hash answering `answers` and the permutation `perm` (`Rom.verify` at the seed `leanVmSeed` and the program `leanVmVerifierProgram`), and record the events other than the words. If the run does not accept, return nothing. Otherwise keep:

- the announced layout and the rate exponent $R$, and from them $\mu$ and the ladder: $r$, $\ell_i$, $\kappa_i$, $R_i$;
- for every commitment $i$ its root, height $\kappa_i + R_i$ and width (the state's `roots`, which the repository reads as `listedRoots`);
- the fold challenges $s_i \in E^{\ell_i}$ of every level;
- the residual $G_r$.

The replay answers the hash from the list, so an accepted replay has opened only listed columns, and its events are those of the listed history. A replay that skips the opening checks would give the same challenges, because the sponge absorbs no opening; it is not used here, so that the extractor and the theorem read one run.

### 2.3 E2: the words, with absent leaves marked

For every commitment $i$, invert its Merkle tree through the list: from the root downwards, a node's two children are the halves of the one listed input of 64 bytes with the node's digest, and a leaf is the one listed input of the leaf's length, $8 \cdot 64$ bytes at level 0 and $8 \cdot 48$ later, with the leaf's digest. Where no listed input, or more than one, has the digest, the subtree below is absent. The result is, for every column $v < n_i$, either a leaf of the level's width or the mark "absent". $\Lambda_i$ is the set of columns with a leaf.

This is leanVM's `subtreeLeaves` and `leafOf` with the empty leaf in place of a leaf of zeros at the two places where a preimage is missing. leanVM's own inversion fills absent columns with zeros, which is harmless for a list decoder and wrong here: the extractor selects columns, an absent column would fold to zero, and it would be selected when the codeword is zero there.

**Lemma M (the rebuilt word is the listed history's; proved here, not refereed).** If no two different listed inputs have one digest, then for every commitment the word of E2 is the word of the listed history, an absent column being the empty leaf. *Proof.* Let $v$ be a column. If E2 finds a leaf at $v$, the inputs it found form an opening at $v$ that the listed answers accept, so the listed history has a leaf at $v$. Conversely let an opening at $v$ be accepted through listed answers. Its top node input has the root's digest, so it is the one listed input with that digest and has 64 bytes; E2 finds it and descends to the same child. The same holds at every level down to the leaf. So E2 finds a leaf at $v$, and it is the leaf of the opening. Two accepted openings at $v$ have the same leaf for the same reason, so the listed history's leaf is this one. $\square$ leanVM proves the statement for its zero-filled inversion and its own reference word (`committedWordC_eq`), and the repository relates that word to the listed history's (`committedWord_getD_extract`).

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

**The fast form.** Let $D = \{x_v : v < n\}$, an $\mathbb{F}_2$-subspace of $K$, and

```math
Z_T(x) = \prod_{v \in T} (x + x_v), \qquad Z(x) = \prod_{v \in D \setminus T} (x + x_v), \qquad V_D(x) = Z_T(x)\, Z(x) = \prod_{v < n} (x + x_v).
```

$V_D$ is a linearized polynomial with kernel $D$. So it is additive, it has the constant value $V_D(x_n)$ on the coset $x_n + D$, and its formal derivative is the constant $c_D = \prod_{0 < v < n} x_v$. The element $x_n$ is outside $D$ because $\kappa + R \le 28 < 64$ at every level.

1. For $v \in T$ compute $Z(x_v) = c_D / Z_T'(x_v)$, where $Z_T'(x_v) = \prod_{w \in T,\, w \ne v} (x_v + x_w)$.
2. The product $h = f Z$ has degree below $n$, the value $y_v\, Z(x_v)$ at $x_v$ for $v \in T$ and the value 0 on the rest of $D$. One inverse transform on $D$ of this vector gives the novel-basis coefficients of $h$.
3. One forward transform with the shift $x_n$ gives the values of $h$ on the $2^\kappa$ points $x_n + x_j$, $j < 2^\kappa$.
4. At those points $f = h \cdot Z_T / V_D(x_n)$, because $Z = V_D / Z_T$ and $Z_T$ has no root outside $D$.
5. One inverse transform of size $2^\kappa$ with the shift $x_n$ gives the novel-basis coefficients of $f$.

*Correctness (proved in the proposal and confirmed by its referee).* Steps 1 and 4 are the two identities for $Z$: at a root $x_v$ of $Z_T$ the derivative of $V_D = Z_T Z$ is $Z_T'(x_v) Z(x_v)$, and outside $D$ the quotient is defined. Step 2 is the degree count $2^\kappa - 1 + n - 2^\kappa < n$ and the fact that a polynomial of degree below $n$ is fixed by its values on $D$. Step 5 holds because the values of a polynomial of degree below $2^\kappa$ on a coset of the span of $x_1, x_2, x_4, \dots, x_{2^{\kappa-1}}$ determine its coefficients. For values in $E$ the decoder is applied to each of the three words, since every operation is $K$-linear in the values.

**The locator.** The values needed are $Z_T'(x_v)$ for $v \in T$ and $Z_T(x_n + x_j)$ for $j < 2^\kappa$, the same for all lanes of a level. *Directly:* each is a product of at most $2^\kappa$ factors, $2 \cdot 4^\kappa$ products in $K$ in all. *By a product tree:* multiply the $2^\kappa$ linear factors of $Z_T$ pairwise along a binary tree; a product of two polynomials of degree $2^j$ is formed from their values on $2^{j+1}$ points by two forward transforms and one inverse transform. Then one forward transform gives $Z_T$ on the coset, and the formal derivative of $Z_T$, evaluated on $D$ by one more forward transform, gives $Z_T'$ on $T$. The proposal built the tree for $Z$, of degree $n - 2^\kappa$; building it for $Z_T$, of degree $2^\kappa$, is cheaper by about the factor $2^R$. The tree is a design and is not specified further here.

**The source of the method.** The product of the message polynomial with the locator of the erasures, transformed with the novel basis, is the erasure decoder of [LCH14, Algorithm 2, p. 6]. That algorithm recovers the erased symbols through the formal derivative of the product [LCH14, equations (37) and (38), p. 7]. Here the coefficients of $f$ are wanted, and the division on a shifted coset gives them. The paper computes its locator values through a table of discrete logarithms of the field of the code and two Walsh transforms [LCH14, Appendix, equations (44) to (49), p. 9]; that does not fit a field of $2^{64}$ elements and is not used.

### 2.6 E4: the run, and what the extractor returns

Return leanVM's `candidateExecutionIn` of $q$ at the announced layout: the halting run of the stack's memory image within the layout's step cap, if it has the public boundary of the input.

The extractor is a total deterministic function of its inputs, with no search. It returns nothing in three cases:

| Where | When |
|---|---|
| E1 | the verifier's run through the listed answers does not accept |
| E3c at level $i$ | fewer than $2^{\kappa_i}$ listed columns of $W_i$ agree with the encoding of the message from the later levels |
| E4 | the stack's memory image does not halt within the step cap, or has not the public boundary |

In every other case it returns an execution, and that execution is valid for the public input (`candidateExecutionIn_valid`). So an output is never wrong; the theorem is about the cases with no output.

## 3. The events and the theorem

### 3.1 The events

All are properties of the program, the public input, the answers `hash` and `perm`, the list $L$ and the proof $\pi$, read on the listed history $h$.

- **Unlisted** (`Unlisted`, unchanged): the verifier accepts with the hash's answers and not with the answers at the listed inputs and the IV input.
- **Collision** (`Collision`, unchanged): two different inputs among the listed ones and the IV input have one digest.
- **R, a bad group without an opening.** The run accepts, and there are a boundary $h_1$ of the listed history and the end $h_2$ of its group such that `BadChallenges prog input h₁ h₂` holds: the group opens no column, and some reachable reading of $h_1$ is doomed and is not doomed after the group's challenges. This is the repository's predicate, unchanged.
- **Q, an unsupported member passes a query group.** Let $i < r - 1$. Let $(\Phi_i, \sigma_i)$ be the running claim at $b_i$ and $c_i$ the folded word of level $i$ on $\Lambda_i$. A member $V$ of $\mathrm{List}_{\Lambda_{i+1}}(W_{i+1})$ with joined message $G_V$ is *supported* when $\langle \Phi_i, G_V\rangle = \sigma_i$ and $\mathrm{Enc}_{\kappa_i,R_i}(G_V)$ agrees with $c_i$ on at least $A_i$ columns of $\Lambda_i$. $Q_i$ holds when the run accepts, the members of $\mathrm{List}_{\Lambda_{i+1}}(W_{i+1})$ have distinct values at $z$, and some unsupported member satisfies the glued claim at $e_i$. At the last level the residual takes the member's place: $Q_{r-1}$ holds when the run accepts and $G_r$ is unsupported, with the same definition for the message $G_r$, and satisfies the glued claim at $e_{r-1}$. Q is the disjunction of the $Q_i$.

"Supported" is a property of the member and the history up to $g_i$. Only "satisfies the glued claim" depends on the group's challenges.

**The present events are among these.** An escape of leanVM's doom at a group without an opening (`LeavesDoom` with no opening) is R, with the listed history as its own reading. An escape at a query group is Q: by (D4) leaving doom at $e_i$ means that some member $V$ of the next list satisfies the glued claim; the doom at $g_i$ gives the separation and $\mathrm{Viol}_{\Lambda_i}(c_i, (\Phi_i,\sigma_i))$; and a supported $V$ would have $\mathrm{Enc}(G_V)$ in the list of $c_i$ satisfying $(\Phi_i,\sigma_i)$. The converses fail: R and Q can hold on a history that is never doomed.

### 3.2 The split of Q, and what it does to awareness

**The split.** Call the committed words at $g_i$ *complete* when every word committed before $g_i$, that is $W_0, \dots, W_{i+1}$ (at the last level $W_0, \dots, W_{r-1}$), has an accepted opening through listed inputs at every position (the repository's `CompleteAt`). Q over complete words is an event for the hypothesis on Keccak, beside R. Q with some word incomplete is a break of awareness, beside Unlisted. This is how the present events are split: an escape at a column query over an incomplete word is the awareness event `IncompleteQueryEscape`.

**How the awareness assumption becomes stronger.** The present awareness event at a query group needs the listed history to be doomed before the group. The new one does not. Three statements make the difference exact.

- Every present awareness break is a new one: `IncompleteQueryEscape` implies Q with an incomplete word, by the paragraph above.
- The converse fails. Let the prover be honest with a valid stack, list $W_0$ completely and list a later word $W_j$ only on the columns it opens. The listed history is never doomed after the table sumcheck, because the valid stack is a candidate that satisfies every claim; so there is no present awareness break, and the present extractor succeeds. For the new events: the list of $W_j$ is empty, so $Q_{j-1}$ does not hold, but at the next query group that reads $c_j$, the member of the list of $W_{j+1}$ (or the residual) satisfies the glued claim and is unsupported, since fewer than $A_j$ columns of $W_j$ are listed. So Q holds over an incomplete word.
- In words: the present assumption asks the list to hold the opened word completely only on proofs that are otherwise doomed. The new one asks, on every accepted proof, that the list hold at least $A_i$ columns of every committed word $W_i$ on which it agrees with the codeword that the later rounds determine. An adversary that builds its proofs honestly and lists its Merkle trees meets both.

**Does a different split avoid it.** Three alternatives.

- *Asking completeness of fewer words.* "Supported" at level $i$ depends on $W_i$, $W_{i+1}$ and the scalars only. So the hypothesis side can take Q whenever $W_i$ and $W_{i+1}$ are complete, and the awareness side only Q with one of these two incomplete; the argument of 4.4 that the bad set is fixed before the challenges needs no other word. This makes the awareness event smaller. It does not remove the honest transcript above.
- *A hybrid extractor.* Run the extractor of section 2; if it returns nothing and some committed word is incomplete on the list, run leanVM's present extractor. For this extractor the theorem holds with the present awareness event: a failure with all words complete is Unlisted, Collision, R or Q over complete words by theorem E, and a failure with an incomplete word is a failure of the present extractor, so one of the present four events by `singleProofCore`, of which the escapes over complete words and without openings are among R and Q. The price is the running time: the budget of a node is a bound over all outputs, and an output with an incomplete word costs the list decoder. So the hybrid keeps the present assumption and the present number.
- *The fast path as a fallback.* leanVM's extractor first tries the stacks obtained by plain interpolation of $W_0$ (`fastStacks`), which succeeds when $W_0$ is a codeword. Adding this fallback costs about as much as level 0 of the backward pass and covers the honest transcript above. It does not cover a prover that commits a $W_0$ with errors close to a valid stack and under-lists a later word.

So the stronger assumption is the price of the lower running time, and no split of the events removes it. The choice between the extractor of section 2 with the stronger awareness and the hybrid with the present one is a decision about the statement. Sections 4 to 6 are written for the extractor of section 2.

### 3.3 Lemmas

**Lemma U (uniqueness; proved, refereed).** Two interleaved codewords of $C_{\kappa,R}$ that agree on $2^\kappa$ columns are equal. *Proof.* Lane by lane, two polynomials of degree below $2^\kappa$ that agree at $2^\kappa$ points are equal. $\square$ (leanVM: `eq_of_isInterleavedCodeword_of_agreeOn`.)

**Lemma A (a reading is reachable; proved here, not refereed).** Let $h$ be a reachable history and $h_0$ a reading of $h$ that keeps, for every opening in $h$, the columns it opens. Then $h_0$ is reachable. *Proof.* By induction along $h$. The program's position after a prefix is the same on both (`after_eq_of_readsFewer`). A read, a challenge and a proof of work are the same events. A commitment's word in $h_0$ is partly shaped: every column is empty or holds the leaf of the word of $h$, which is partly shaped. An opening's rows are the leaves of the committed word at the opened positions, provided they have the commitment's width (`answer`); $h_0$ holds the same leaves there. $\square$ A prefix of a reading is a reading of the prefix.

**Lemma P (from a reading to R; proved, refereed).** Let the run accept. Let $a$ be a boundary of the listed history and $b$ a later boundary, a later group end, or the end of the run, with no opening between $a$ and $b$. Let $h_0$ be a reachable reading of the prefix up to $b$. If $h_0$ is doomed at $a$ and not at $b$, then R holds. *Proof.* Between $a$ and $b$ the run alternates groups and prover moves. By (D2) a prover move keeps doom on $h_0$. So there is a boundary $h_1$ between $a$ and $b$ at which $h_0$ is doomed, such that $h_0$ is not doomed at the end $h_2$ of the group of $h_1$. The group opens no column, the prefix of $h_0$ at $h_1$ is a reachable reading of $h_1$, and the events of the group are challenges, the same on $h_0$ and on the listed history. This is `BadChallenges` at $(h_1, h_2)$. $\square$

**Lemma O (the reading of the opened columns stays doomed; proved here, not refereed).** Let the run accept through the listed answers, and let $\rho^\circ$ be the reading of the listed history that keeps, of every committed word, exactly the columns opened in the run. Assume $t_i < A_i$ at every level. Then R holds, or $\rho^\circ$ is doomed at every boundary and every group end from $a_0$ to $g_{r-1}$.

*Proof.* $\rho^\circ$ is reachable by lemma A. It lists at most $t_i < A_i$ columns of $W_i$. So on $\rho^\circ$ the word $W_0$ has no candidate and every list is empty. By (D1) $\rho^\circ$ is doomed at $a_0$: the announced value is good and the root has its shape on every accepted run (`good_of_readSizes`, and the shape as in `doomed_of_not_extracted`), and there is no candidate. Now go along the run. A prover move keeps doom by (D2). At a group without an opening, if $\rho^\circ$ is doomed at its start and not at its end, R holds, with $\rho^\circ$ as the reading. At the query group of a level $j < r - 1$, (D4) says that $\rho^\circ$ is doomed at $e_j$ exactly when it is doomed at $g_j$ and every member of the list of $W_{j+1}$ violates the glued claim; the list is empty. These are all the groups before $g_{r-1}$. $\square$

Lemma O delivers, on $\rho^\circ$, every conjunct of the doom at these boundaries: the frozen condition $\Gamma$, the conditions $\mathrm{Val}$ and the bookkeeping $\mathrm{Book}_i$. None of them has to be proved separately. This replaces the referee report's lemma G, which supplied $\Gamma$ only.

**Lemma C (two readings that differ in one word; proved here from (D5), not refereed).** Let $i \ge 1$ and let $h_1$, $h_2$ be reachable readings of the prefix of the listed history up to $a_i$ that keep the same columns of $W_0, \dots, W_{i-1}$. If $h_1$ is doomed at $m_{i-1}$, so is $h_2$. If $h_1$ is doomed at $a_i$, then $h_2$ is doomed at $a_i$ exactly when the list of $W_i$ on the columns $h_2$ keeps is separated at $z$ and every member of it violates the glued claim. *Proof.* By (D5) the dooms of $h_1$ and $h_2$ at $m_{i-1}$ have the same conjuncts except the shape of the commitment of $W_i$, which both have. At $a_i$ they have the same conjuncts except the three that read $W_i$: the shape, the separation and the violation. For the direction from $h_1$: its doom gives all the common conjuncts. $\square$ The glued claim is the same on both readings: its weight and target are computed from the challenges, the scalars and the opened rows, which a reachable reading keeps.

**Lemma S (the next list is separated; proved here, not refereed).** Let the run accept through the listed answers, $t_j < A_j$ at every level, and $1 \le i \le r - 1$. Then R holds, or the members of $\mathrm{List}_{\Lambda_i}(W_i)$ have distinct values at the out-of-domain point $z$ of level $i - 1$. *Proof.* Let $\sigma$ be the reading of the prefix up to $o_{i-1}$ that keeps all listed columns of $W_i$ and, of every earlier word, the opened columns. It is reachable by lemma A, since $W_i$ is not opened before $o_{i-1}$. By lemma O, R holds or $\rho^\circ$ is doomed at $m_{i-1}$, and then $\sigma$ is doomed at $m_{i-1}$ by lemma C. The group from $m_{i-1}$ to $o_{i-1}$ opens no column. If $\sigma$ is not doomed at $o_{i-1}$, R holds by lemma P. If it is, (D3) gives the separation of the list of $W_i$ on the columns $\sigma$ keeps, which are $\Lambda_i$. $\square$

**Lemma L (a level backwards; proved here, the version of the referee report with lemmas O and C in place of its lemma G, not refereed).** Let the run accept through the listed answers, and assume $A_j \ge 2^{\kappa_j} + 1$ and $t_j < A_j$ at every level. Let $0 \le i \le r-1$. Let $U$ be a codeword of $C_i$ with one lane that satisfies the running claim $(\Phi_i, \sigma_i)$ at $b_i$, and let $S$ be the set of columns of $\Lambda_i$ where $U$ and $c_i$ agree, with $|S| \ge A_i$. Then R holds, or there is an interleaved codeword $V$ of $C_i$ with $2^{\ell_i}$ lanes that agrees with $W_i$, on every lane, at every column of $S$, and such that:

- for $i \ge 1$, $V$ satisfies the glued claim at $e_{i-1}$;
- for $i = 0$, $V$ is the encoding of a stack $q$ that satisfies the leanISA relation at the announced sizes for the public input.

*Proof.* Assume R does not hold. For a set $\rho \subseteq S$ with exactly $A_i$ elements, let $\rho^*$ be the reading of the prefix up to $b_i$ that keeps the columns $\rho$ of $W_i$ and, of every earlier word, the opened columns. It is reachable by lemma A: $W_i$ is not opened before $b_i$. No group between $a_i$ and $b_i$ opens a column: for $i \ge 1$ these are the fold rounds of level $i$, and for $i = 0$ everything from the root to the end of level 0's fold rounds.

*Not doomed at $b_i$.* On $\rho^*$ the folded word is $c_i$ on the listed columns $\rho$. $U$ agrees with it on all $A_i$ columns of $\rho$, so $U$ is in its list, and $U$ satisfies the claim. By (D3), $\rho^*$ is not doomed at $b_i$.

*Not doomed at $a_i$.* Otherwise lemma P gives R.

*A member for every $\rho$, when $i \ge 1$.* By lemma O, $\rho^\circ$ is doomed at $a_i$. The readings $\rho^\circ$ and $\rho^*$ keep the same columns of the words before $W_i$. A member of the list of $W_i$ on $\rho$ agrees with $W_i$ on at least $A_i$ columns of $\rho$, so on all of $\rho$; by lemma U there is at most one, since $A_i \ge 2^{\kappa_i}$, and a list of at most one member is separated. By lemma C, $\rho^*$ is doomed at $a_i$ unless the list of $W_i$ on $\rho$ has a member that satisfies the glued claim. So it has one. Call it $V_\rho$; it equals $W_i$ on $\rho$.

*A member for every $\rho$, when $i = 0$.* By (D1), $\rho^*$ is doomed at $a_0$ unless some candidate $q_\rho$ of $W_0$ on $\rho$ satisfies the relation. So there is one. Its encoding $V_\rho$ agrees with $W_0$ on at least $A_0$ columns of $\rho$, so on all of $\rho$.

*One member for all $\rho$.* Let $\rho, \rho' \subseteq S$ have $A_i$ elements and share $A_i - 1$ of them. $V_\rho$ and $V_{\rho'}$ both equal $W_i$ on the shared columns, and $A_i - 1 \ge 2^{\kappa_i}$, so they are equal by lemma U. Any two subsets of $S$ with $A_i$ elements are joined by a chain of such exchanges. So all $V_\rho$ are one codeword $V$, and $V$ equals $W_i$ on the union of the $\rho$, which is $S$. For $i = 0$ the stack is one $q$, because the encoding of stacks is injective (`encStack_injective`). $\square$

The lemma does not look inside the fold rounds and does not use leanVM's fold rule or the count of exceptional fold challenges. A column where the fold of $W_i$ agrees with $U$ and a lane of $W_i$ is not a codeword lane needs no event of its own: a set $\rho$ that contains it has an empty list at $a_i$ and a member at $b_i$, which is R.

### 3.4 The theorem

**Theorem E.** Let the answers `hash` and `perm`, the program, the public input, the list $L$ and the proof $\pi$ be such that the verifier accepts (`Accepted`), and let the extractor of section 2 on the listed answers return no valid execution. Assume $A_i \ge 2^{\kappa_i} + 1$ and $t_i < A_i$ at every level of the announced shape. Then Unlisted, Collision, R or Q holds.

*Proof.* Assume none of the four.

**Step 0, the listed run.** Without Unlisted the verifier accepts through the listed answers. So E1 does not stop, and its layout, roots, fold challenges and residual are those of the listed history. Without Collision the listed answers are injective (`collision_of_not_answersInj`), the listed history is reachable (`reachable_listedHistory`), and by lemma M the words of E2, with their sets $\Lambda_i$, are the listed history's. So the $c(v)$ of E3b are the values of $c_i$.

**Step 1, the residual is supported.** By lemma O, $\rho^\circ$ is doomed at $g_{r-1}$. Suppose $G_r$ violates the glued claim at $e_{r-1}$. Then $\rho^\circ$ is doomed at $e_{r-1}$ by (D4). It is not doomed at acceptance by (D2), and no opening follows $e_{r-1}$. Lemma P gives R. So $G_r$ satisfies the glued claim, and without $Q_{r-1}$ it is supported: $\langle \Phi_{r-1}, G_r\rangle = \sigma_{r-1}$, and $\mathrm{Enc}_{\kappa_{r-1},R_{r-1}}(G_r)$ agrees with $c_{r-1}$ on at least $A_{r-1}$ columns of $\Lambda_{r-1}$.

**Step 2, a level.** Suppose that at level $i$ the message $G$ the extractor holds satisfies $(\Phi_i, \sigma_i)$ and that $U = \mathrm{Enc}_{\kappa_i,R_i}(G)$ agrees with $c_i$ on at least $A_i$ columns of $\Lambda_i$. Call this $H_i$. Step 1 is $H_{r-1}$. The set $S_i$ of E3c is the set of columns of $\Lambda_i$ where $U$ and $c_i$ agree, and $|S_i| \ge A_i \ge 2^{\kappa_i}$, so the extractor does not stop. Lemma L gives $V_i$ equal to $W_i$ on $S_i$. Every lane of $V_i$ is a codeword, so on $T \subseteq S_i$ the lane of $W_i$ has the values of a polynomial of degree below $2^{\kappa_i}$, and E3d returns its coefficients, the message of the lane of $V_i$. So after E3e the extractor holds the joined message $G_{V_i}$ for $i \ge 1$, and for $i = 0$ the stack $q$ of lemma L.

**Step 3, a query group.** Let $i \ge 1$. $V_i$ agrees with $W_i$ on $S_i$, so it is a member of $\mathrm{List}_{\Lambda_i}(W_i)$, and it satisfies the glued claim at $e_{i-1}$. By lemma S the list is separated at $z$. Without $Q_{i-1}$, $V_i$ is supported: $G_{V_i}$ satisfies $(\Phi_{i-1}, \sigma_{i-1})$ and $\mathrm{Enc}_{\kappa_{i-1},R_{i-1}}(G_{V_i})$ agrees with $c_{i-1}$ on at least $A_{i-1}$ columns of $\Lambda_{i-1}$. This is $H_{i-1}$.

**Step 4, the stack.** Steps 2 and 3 run from $i = r-1$ down to $0$. At level 0 the extractor holds a stack $q$ that satisfies the leanISA relation at the announced sizes, and the sizes are admissible (`good_of_readSizes`). leanVM's `candidateExecution_of_extracted` gives a valid execution as the value of the candidate run of $q$ at the verifier's layout for those sizes, which is the announced layout. That is what E4 returns. This contradicts the hypothesis. $\square$

**What the proof uses.** The facts (D1) to (D5); the Lean theorems `leanVmSpec_D_commit`, `good_of_readSizes`, `candidateExecution_of_extracted`, `encStack_injective`, `reachable_listedHistory`, `after_eq_of_readsFewer`, read as statements; the two shape facts of 1.6; and lemmas M, U, A, P, O, C, S and L. It does not use leanVM's analysis of the bus, the sumchecks, the Keccak reduction, ring switching, the batching or the fold rounds, the list bounds, or the Johnson bound beyond the two shape facts.

### 3.5 Attempts to break it

I looked for an accepted transcript on which the extractor of section 2 fails and none of the four events holds. The first eight are the referee report's; I checked each against the proof as it now stands. I found none.

- *A valid stack, a wrong round polynomial in level 0, a later challenge that restores the claim.* No event. Every word is an honest codeword, so every $S_i$ is all of $\Lambda_i$ and the extractor succeeds. This transcript refutes the proposal's lemma about one fold round and does not touch lemma L, which compares only $a_0$ and $b_0$.
- *$W_0$ close to two codewords, the front run for the first and the opening for the second.* The reading that keeps $W_0$ where it agrees with the second has that stack as its only candidate. Either it satisfies the relation and the extractor returns it, or the reading is doomed at $a_0$ and not at $b_0$: R.
- *A column where the fold of $W_i$ agrees with the codeword and a lane of $W_i$ does not.* R, by the remark after lemma L.
- *A word $W_{i+1}$ that is not the fold of the codeword near $W_i$.* $Q_i$, or the member is supported and the extractor follows it. The proposal's example is of this kind: an honest proof up to level $i$, then a codeword $W_{i+1}$ whose message satisfies the running claim and is not the folded message, with positions that fall where the two encodings agree. No present event holds, the present extractor succeeds, the extractor of section 2 stops at level $i$, and $Q_i$ holds. So Q is needed.
- *Two members of the list of $W_i$ with one value at $z$.* R, by lemma S.
- *A residual that violates the glued claim.* R, by step 1.
- *A prover that lists only the columns it opens.* $Q_{r-1}$ over incomplete words: the residual is unsupported.
- *An honest prover that leaves one unopened column of $W_0$ out of the list.* No event, and the extractor succeeds, because the column is absent and not selected. With zeros in place of the mark, and fold challenges at which the encoding is zero at that column, the proposal's extractor returned a wrong stack with no event.
- *Two listed columns with the same leaf.* Both are listed, and nothing in the proof separates columns by their leaves.
- *A level with $2^{\kappa_i} \le |S_i| < A_i$.* The extractor goes on with an interpolant. Under the hypotheses of step 2 this does not happen; when it happens an event holds or a later step returns nothing, and the theorem covers both. The extractor needs no threshold table for this reason.
- *A stack that satisfies the relation and whose run exceeds the step cap.* Excluded by leanVM's `haltingRunC_eq_of_extracted`: the steps are at most the rows of the witness, which are at most the cap.
- *Acceptance through the full answers with other challenges than the listed run's.* Excluded: both runs read the same stream with the same permutation, and the sponge absorbs no opening.

Two places where the argument is thin. First, (D4) and (D5) rest on my reading of how the specifications nest; an error there would break lemmas O and C. Second, lemma A is used for readings that drop columns of a word before that word is opened; I checked that no reading in the proof drops a column that its prefix opens.

## 4. The densities

### 4.1 R

The repository proves that at every reachable boundary the share of the group's challenges that are bad on it, discounted by the proof of work before the group, is at most $2^{-128}$ (`badChallengesDensity`, the statement `BadChallengesDensity`):

```math
2^{-\min(g, 64)} \cdot \Pr_{\text{challenges}}\big[\texttt{BadChallenges}\ h\ h_e\big] \le 2^{-128},
```

with $g$ the bits of the proof of work that ends $h$. The predicate quantifies over all reachable readings of $h$, so the bound covers every reading the proof of theorem E uses. It is used as it is.

### 4.2 Q

**Lemma Q (the query group for one member; proved in the proposal, refereed).** Fix a reachable history up to $g_i$, $i < r - 1$, in which the members of $\mathrm{List}_{\Lambda_{i+1}}(W_{i+1})$ have distinct values at $z$. Over the group's uniform positions and $\lambda$, the probability that the group's opening is answered and some unsupported member satisfies the glued claim is at most

```math
\Big(\frac{A_i - 1}{n_i}\Big)^{t_i} + \frac{(t_i + 1)\, L_{i+1}}{|E|}.
```

At the last level the probability that an unsupported $G_r$ satisfies the glued claim is at most $((A_{r-1} - 1)/n_{r-1})^{t_{r-1}} + t_{r-1}/|E|$.

*Proof.* Fix the positions. By 1.1 the glued claim of a member $V$ is the vanishing at $\lambda$ of a polynomial of degree at most $t_i + 1$ with the coefficients $d_\Phi = \langle\Phi_i, G_V\rangle - \sigma_i$, $d_z = G_V(z) - y$ and $d_k = \mathrm{Enc}(G_V)(p_k) - c_i(p_k)$; the opened positions are listed, since the opening is answered. A member with a nonzero coefficient satisfies the claim for at most $t_i + 1$ values of $\lambda$, at most $(t_i + 1) L_{i+1}$ values over the list. A member with all coefficients zero has $d_z = 0$, and at most one member $V^*$ has, because $y$ is fixed before the group and the values at $z$ are distinct. If $V^*$ is unsupported and $d_\Phi = 0$, the set $T^*$ of columns of $\Lambda_i$ where $\mathrm{Enc}(G_{V^*})$ and $c_i$ agree has fewer than $A_i$ elements, and all coefficients $d_k$ vanish only if every position is in $T^*$. The positions are independent and uniform among the $n_i$ columns (`retExp_sampleQueries_le`), so this has probability at most $((A_i - 1)/n_i)^{t_i}$. At the last level there is one message, no out-of-domain coefficient and degree $t$. $\square$

This is leanVM's proof of its query rule (`exists_agreeSet`, `card_lambda_bad_le`, `escRet_queryFrag_le` and the three for the last level) with the hypothesis "every member of the list of $c_i$ violates $(\Phi_i,\sigma_i)$" replaced by "the member is unsupported". leanVM's proof uses its hypothesis only to conclude that the one member with the right value at $z$, if it satisfies $(\Phi_i, \sigma_i)$, agrees with $c_i$ on fewer than $A_i$ listed columns.

**With the proof of work.** The two bounds are leanVM's `eQuery` and `eQueryFinal`. Every query group follows a proof of work of 17 bits, and the discounted bounds are terms of leanVM's `whirEps`, which is at most $2^{-128}$ at every admissible shape (`levelEps`, `deployed_spec_hyps`). So the discounted density of Q at a boundary $g_i$ is at most $2^{-128}$.

### 4.3 Each bad set is fixed before its group's challenges

Let $L \subseteq L'$ be lists such that no two inputs of $L'$, the IV input included, have one digest. The hypothesis on Keccak needs: an event on the history read on $L$ is an event with the same challenges at a boundary of the history read on $L'$.

**Lemma T (readings compose; proved here, not refereed).** If $h_0$ is a reading of $h_1$ and $h_1$ a reading of $h_2$, then $h_0$ is a reading of $h_2$. *Proof.* Event by event. For two commitments: a column of the first word is empty or holds the second's leaf, and a column of the second is empty or holds the third's. So a column of the first is empty or holds the third's leaf. $\square$ The repository has reflexivity and the closure under prefixes and suffixes (`readsFewer_refl`, `ReadsFewer.take`, `ReadsFewer.drop`) and no transitivity.

**Corollary (R on a larger list; proved here, not refereed).** If R holds on $L$ at a boundary $h_1$ with group end $h_2$, then the history read on $L'$ has a boundary $h_1'$ and its group end $h_2'$, of the same lengths and with the same events up to the words, such that $h_2'$ is reachable and `BadChallenges` holds at $(h_1', h_2')$. *Proof.* The run through $L$ accepts, so the run through $L'$ makes the same moves and its history, cut at the length of $h_2$, is read by $h_2$ with fewer columns (`xrun_readsFewer`, `listedHistory_readsFewer`). Let $h_0$ be the reading of $h_1$ that witnesses `BadChallenges`. By lemma T it is a reading of $h_1'$. The group has no commitment and no opening, so its events are the same on both histories (`eq_of_readsFewer_noCommit`), and "doomed at $h_0$, not doomed after the group" is the same statement. Boundaries and group ends do not depend on the words. $\square$ The repository's `escapeInBadChallenges` is this statement for the case that the witness is the history read on $L$ itself; the proposal used it "as it is", which does not cover a reading. Lemma T is the missing step.

**Q over complete words.** A complete word has a leaf at every position, and on $L'$ the same leaf, since $L'$ has no collision. So at a boundary $g_i$ whose committed words are complete on $L$, the history read on $L'$ has the same words $W_0, \dots, W_{i+1}$, hence the same lists, the same $c_i$, the same claims, the same supported members and the same separation, and an opening accepted through $L$ is accepted through $L'$ with the same rows. So $Q_i$ on $L$ is $Q_i$ on $L'$ at the same boundary with the same challenges. Over an incomplete word this fails, as it does for the present events: a longer list can list more columns of $W_i$ and turn an unsupported member into a supported one.

## 5. The local game

This section restates, for the events R and Q, the game for a proof's challenge groups of [salted-spec.md](salted-spec.md), section 3, and its bounds, section 4. The other three games of that note are unchanged.

**ZT-P′.** The player receives the salt $\rho$ and the seed $\sigma$ and outputs a list $L$ of byte strings and pairs of a public input of eight lanes and a proof of the guest. It wins if $L$ with the IV input has no collision under the keyed hash and for some pair the verifier with IV $\sigma$ accepts and, on the history read through $L$, R holds or Q holds over complete words.

**The density $\delta_P'$.** The supremum, over public inputs and reachable boundaries $h$ of the verifier's program, of $2^{-\min(g,64)}$ times the probability, over the uniform challenges of the group after $h$, that the group's end is bad. The end is bad when the group opens no column and the challenges are bad on $h$ (`BadChallenges`), or when $h$ is a boundary $g_i$, the next list is separated at $z$, and at the group's end an unsupported member, or at the last level the unsupported residual, satisfies the glued claim. By 4.1 the first kind has discounted probability at most $2^{-128}$, and by 4.2 the second. A boundary's group either always or never opens a column (1.1), so $\delta_P' \le 2^{-128}$. Without that fact, which has no Lean statement, $\delta_P' \le 2^{-127}$.

**The bound in the two-oracle model** (the hash a random function, the duplex's permutation call an independent random function): a player that with the challenger makes at most $e$ oracle queries wins with probability at most

```math
e\,\delta_P' + 7\,e^2 \cdot 2^{-256}.
```

*Proof.* It is the proof of the bound for ZT-P in salted-spec.md, section 4.6, with two changes. Let $L'$ be the set of hash payloads queried in the game. Off the collision event of that proof, $L'$ has no collision and contains $L$. *Case A, R on $L$:* by the corollary of 4.3 the history read on $L'$ has a reachable boundary with the same challenges that are bad on it. *Case B, Q over complete words on $L$:* by 4.3 it is Q at the same boundary on $L'$. The anchor call of the group, the reconstruction of the boundary from the log before that call, and the reader are as there. The reader outputs 1 when the group's end is bad in the sense above; its measure is at most $\delta_P'$. The reader decides R, which ranges over all readings; the charging lemma does not ask it for a running time. $\square$

**The bound in the ideal model with advice** (a uniform permutation, $S$ bits of advice written before the salt, at most $e$ permutation calls of the player and the check): by theorem I of salted-spec.md, whose three steps do not look inside the game,

```math
U_P'(S, e) = 2e\,\delta_P' + 14\,e^2 \cdot 2^{-256} + 2\,e^2 \cdot 2^{-508} + \alpha_S(S, e), \qquad \alpha_S(S,e) = \big(24(S+512)\,e + 6\big) \cdot 2^{-256} + \big(24(S+512) + 16\big)\,e^2 \cdot 2^{-512}.
```

The constants are those of the present game. The Keccak-f inside leanVM's doom stays the fixed function in this model, as there.

**The reduction.** Theorem R of salted-spec.md, section 5.3, takes theorem E in place of the present statement about one proof. Unlisted and Q with an incomplete word are the break of awareness, which the bounded event excludes. A collision among the listed inputs is a win of the collision game. R and Q over complete words, with no collision, are a win of ZT-P′. The records for ZT-P′ are those for ZT-P: the list and each node's public input and proof. So under the hypothesis of that note in its form on the local games, at $\tau$ steps per evaluation,

```math
\Pr_\rho[\,\text{root accepted} \wedge \text{a claim not held} \wedge \text{no awareness break}\,] \le 2e\,\big(2^{-128} + 2^{-177}\big) + 43\,e^2 \cdot 2^{-256} + 8\,e^2 \cdot 2^{-508} + 4\,\alpha_S(S, e), \qquad e = \Big\lfloor \frac{t + t_E + t_W}{\tau} \Big\rfloor + w,
```

with $t$ the adversary's budget, $t_E$ the tree extractor's (section 6), $t_W$ the writer's and $w$ the check cost. The check cost is unchanged: the check of ZT-P′ runs the verifier once for every pair, as the check of ZT-P does. For $e$ below $2^{100}$ the bound is $2^{-127} e$ to the precision used below.

**Awareness in the ideal model.** That the awareness event is rare when the list is the adversary's query log is a sketch in salted-spec.md for the present event. For the new event it needs Q over a partly listed word to be rare. Lemma Q gives the bound $((A_i-1)/n_i)^{t_i}$ for a history fixed before the positions. The step from the log at that time to the final log is open, as it is for the present event.

## 6. The cost

All prices are word operations of leanVM's cost machine, at the largest size $\mu = 30$, $R = 4$, for a list of $N$ inputs with $D = \lfloor \log_2 (N+2) \rfloor$. Each line says whether its formula is a theorem of leanVM or the repository, or has to be proved. No program of the new parts is written.

### 6.1 The parts of a node

**The replay.** At most 12674 permutation calls (the repository's count in `extractorRunningTime`) at 335259 a call (`keccakF_cost`, proved): $2^{32.0}$. The verifier's arithmetic between the calls and the hash lookups of the opening checks are not priced; to be proved. leanVM's verifier cost statement counts hash and permutation queries and not machine steps.

**The index and the leaves.** leanVM's budget term for the transcript's index and the committed leaves is $(N + 2^{30})\,(D+3)^2\,(2^{15} + 2D + 2)$, the second summand of `leanVmKnowledgeExtractorBudget`, proved for one tree of at most $2^{30}$ leaves of 64 words: $2^{54.05}$ at $N = 2^{20}$. The six trees here have fewer than $2^{29}$ leaves in all, of 64 and 48 words. That the same term covers them, with the marks, has to be proved. leanVM's price of the leaves of one tree is `committedLeavesPrice`, $2^{h}\,(2\,(D\,(20 + (162 + 9W)(D+2)) + 42) + 60712 + 5h)$ for height $h$ and $W$ limbs.

**The algebra of the backward pass.** Estimates from three proved constants: 345 per entry and stage of a transform on words of $K$ (the coefficient in `fastPathPrice`), 27 for a product in $K$ (`kMulCall`), 2823 for an inverse (`invK_cost`). A transform on entries of $E$ is three on words of $K$. With $\lambda_0 = 64$ and $\lambda_i = 48$ words of $K$ per column:

```math
\begin{aligned}
\text{encode}_i &= 3 \cdot 345 \cdot \kappa_i\, n_i, \\
\text{fold}_i &= 27\, m_i\, 2^{\ell_i}\, n_i, \qquad m_0 = 3,\ m_i = 9, \\
\text{lanes}_i &= \lambda_i \big(345\,(2(\kappa_i + R_i)\, n_i + \kappa_i 2^{\kappa_i}) + 2 \cdot 27 \cdot 2^{\kappa_i}\big), \\
\text{locator}_i &= 2 \cdot 27 \cdot 4^{\kappa_i} + 2 \cdot 2823 \cdot 2^{\kappa_i} \quad \text{directly}, \\
\text{locator}_i &\approx 3 \cdot 345 \cdot \tfrac{\kappa_i(\kappa_i+1)}{2}\, 2^{\kappa_i} + 345\, \kappa_i\,(n_i + 2^{\kappa_i}) + 2 \cdot 2823 \cdot 2^{\kappa_i} \quad \text{by the product tree}.
\end{aligned}
```

As $\log_2$:

| Level | Encode | Fold | Lanes | Locator, directly | Locator, tree |
|---|---|---|---|---|---|
| 0 | 42.6 | 40.3 | 48.3 | 53.8 | 42.8 |
| 1 | 41.3 | 38.9 | 46.8 | 45.8 | 40.1 |
| 2 | 40.0 | 37.9 | 45.7 | 37.8 | 38.5 |
| 3 to 5 | below 39 | below 37 | below 45 | below 30 | below 38 |

In all $2^{53.8}$ with the direct locator and $2^{49.1}$ with the tree. The proposal's figure for the tree was $2^{50.4}$, from a tree over the complement of $T$. All of this is to be proved, and the tree is not designed in detail.

**The candidate's run.** leanVM's `stackRunPrice` and `runnerTablesPrice` (proved): $(366041 + 36\ell + 936\kappa)\, s + 45 \cdot 2^{\kappa} + 1738$ for the run of at most $s$ steps and $(74\kappa + 121)\, 2^\kappa + (74\ell + 121)\, 2^\ell + 73\ell + 357$ for the address tables, at $\kappa = \ell = 30$. One candidate is run, where the present budget runs up to $2^{12} + 1$.

**The guest witness decoder.** leanVM's `guestWitnessDecoderBudget` for an execution of $s$ steps and a memory of $2^{m}$ words, with $\lambda_s = \lfloor\log_2(s+1)\rfloor$: $(s+1)(2^{21} + 2^{13} \lambda_s) + (70m + 374 + 2^{23} + 2^{14}\lambda_s)\, 2^m + 2^{37}(\lambda_s + 16)$. It is part of leanVM's statement of guest soundness; the repository bounds it at $s = 2^{35}$, $m = 30$ (`decoderBudget_le`).

**The statement digest and the memory copy:** $2^{48.5}$, the repository's terms, unchanged.

### 6.2 The step cap

The run and the decoder are priced at a bound $s$ on the steps of an extracted execution. The extractor's run stops at the layout's step cap, the sum of the heights of the six opcode tables, the memory and the bytecode (`stepCap`).

- **$2^{35}$: proved.** `stepCapLite_le`, for at most six tables of height at most $2^{30}$ and a memory and a bytecode of at most $2^{30}$. The repository's budgets use it.
- **$2^{33}$: to be proved, by arithmetic.** Under the same hypotheses the sum is at most $6 \cdot 2^{30} + 2^{30} + 2^{30} = 2^{33}$. The proof of `stepCapLite_le` gives this with its constant changed.
- **$2^{30}$: to be proved, by a lemma that is not in the sources.** The proposal cited a theorem `stepCap_le_maxMu`. The names `stepCap_le_stack` and `stepCap_le_maxMu` occur only in a module docstring of leanVM's formalization. What is proved there is that each of the eight tables owns a committed column, that these columns are in distinct tables, and that their heights sum to the step cap (`not_isVirtual_capCol`, `capCol_injective`, `sum_kappa_capCol`). Missing is the step that distinct committed columns occupy disjoint blocks of the stack, so that the sum is at most $2^{\mu} \le 2^{30}$.

So the provable budget today is the one at $2^{35}$. As $\log_2$:

| Step bound $s$ | Decoder's budget | Run and tables | Status |
|---|---|---|---|
| $2^{35}$ | 56.35 | 53.59 | proved |
| $2^{33}$ | 54.73 | 51.59 | arithmetic to be proved |
| $2^{30}$ | 53.42 | 48.61 | a lemma to be proved |

### 6.3 A node and the tree

For $N = 2^{20}$, the tree locator, as $\log_2$:

| Part | $s = 2^{35}$ | $s = 2^{33}$ | $s = 2^{30}$ |
|---|---|---|---|
| Replay, hashing only | 32.0 | 32.0 | 32.0 |
| Index and leaves, leanVM's budget term | 54.05 | 54.05 | 54.05 |
| Algebra | 49.1 | 49.1 | 49.1 |
| Run and tables | 53.59 | 51.59 | 48.61 |
| Decoder's budget | 56.35 | 54.73 | 53.42 |
| Digest and memory copy | 48.5 | 48.5 | 48.5 |
| **Node** | **56.8** | **55.6** | **54.8** |

With the direct locator the three totals are $2^{57.0}$, $2^{55.9}$ and $2^{55.4}$. The present node is $2^{82.0}$, the list decoder's worst-case price.

A tree of depth $d$ has at most $(16^{d+1} - 1)/15$ nodes (`length_extractTree_le`). The tree extractor's budget $t_E$ is the nodes times the node, plus the seed and the listed evaluations, $2^{38.5}$ and $2^{41.6}$. The bound of section 5 at $\tau = 1$ is $2^{-127}(t + t_E)$, as $\log_2$:

| Depth | Nodes | $t_E$, $s = 2^{35}$ | Bound, $t \ll t_E$ | Bound, $t = 2^{64}$ | Bound at $s = 2^{33}$, $t \ll t_E$ | Bound at $s = 2^{30}$, $t \ll t_E$ |
|---|---|---|---|---|---|---|
| 0 | 1 | 56.8 | −70.2 | −63.0 | −71.4 | −72.2 |
| 1 | 17 | 60.9 | −66.1 | −62.8 | −67.4 | −68.1 |
| 2 | 273 | 64.9 | −62.1 | −61.5 | −63.4 | −64.1 |
| 3 | 4369 | 68.9 | −58.1 | −58.1 | −59.4 | −60.1 |

The present bound at depth 2 is $2^{-36.9}$. At $t = 2^{64}$ and depth 2 the bounds at $s = 2^{33}$ and $2^{30}$ are $2^{-62.2}$ and $2^{-62.4}$. The form of the hypothesis that does not charge the extractor's steps gives $2^{-63.0}$ at $t = 2^{64}$ at every depth.

**What dominates.** With the budgets as proved, the decoder's budget. After that, leanVM's budget term for the index and the leaves, which grows with the list: $2^{56.1}$ a node at $N = 2^{30}$ and $2^{63.7}$ at $N = 2^{38}$. The index is rebuilt at every node; building it once for the tree would remove the node count from this term.

**The numbers of the proposal** for the node and the tree at $s = 2^{35}$ and $s = 2^{30}$ reproduce, and its referee recomputed them. The column at $2^{33}$ and the algebra with the tree for $Z_T$ are new and not refereed.

## 7. Status

| Statement | Where | Status |
|---|---|---|
| The ladder, the order of a level's moves, the folds, the lists, the thresholds | 0, 1.1 | Read in leanVM's sources; confirmed by the referee report |
| $A_i \ge 2^{\kappa_i} + 1$ and $t_i < A_i$ at all 60 shapes | 1.6 | Computed by the referee report; not recomputed here; no Lean statement |
| The rules (C1) to (C5) of the calculus | 1.2 | Read off the definitions `Spec.bindD`, `exPre`, `frame` and the leaves; confirmed by the referee report |
| The doom in the levels of the opening and the frozen condition $\Gamma$ | 1.3 | Read off leanVM's specifications; confirmed by the referee report |
| The conditions $\mathrm{Val}$, the bookkeeping conjuncts, the forms of the dooms in front of the opening | 1.3 | Read here; not refereed; the bus and the table sumcheck not unfolded leaf by leaf |
| (D1), (D2) | 1.4 | Lean theorems `leanVmSpec_D_commit` and the fields of `Spec.toCert`, for reachable histories |
| (D3), (D4), (D5) | 1.4 | Read off 1.3; (D3) confirmed by the referee report; (D4) and (D5) not refereed |
| The computed doom equals the certificate's on reachable histories | 1.3 | Lean theorem `leanVmDoomDecides`; the route to (D3) to (D5) in Lean |
| The extractor | 2 | Defined here as an algorithm; no program written |
| Lemma M, the marked inversion | 2.3 | Proved here; not refereed; the zero-filled form is the Lean theorem `committedWordC_eq` |
| The erasure decoder's fast form | 2.5 | Proved in the proposal; refereed |
| The locator by a product tree for $Z_T$ | 2.5 | A design; not proved |
| Lemma U | 3.3 | Proved; refereed; Lean: `eq_of_isInterleavedCodeword_of_agreeOn` |
| Lemma P | 3.3 | Proved; refereed |
| Lemma A (a reading is reachable) | 3.3 | Proved here; not refereed |
| Lemmas O, C, S | 3.3 | Proved here from (D1) to (D5); not refereed |
| Lemma L | 3.3 | Proved in the referee report with its lemma G; here with lemmas O and C; this version not refereed |
| Theorem E | 3.4 | Proved here from the above; the proof as it stands is not refereed |
| That every present event is among R and Q | 3.1 | Proved here from (D4); confirmed by the referee report |
| The comparison of the awareness assumptions and the hybrid extractor | 3.2 | Proved here; not refereed |
| The density of R | 4.1 | Lean theorem `badChallengesDensity` |
| Lemma Q and its bound after the proof of work | 4.2 | Proved in the proposal; refereed against leanVM's five lemmas |
| Lemma T and R on a larger list | 4.3 | Proved here; the referee report pointed to the missing step; not refereed |
| Q over complete words on a larger list | 4.3 | Proved in the referee report; restated |
| A group either always or never opens a column | 1.1, 5 | Read off the program; half is the Lean lemma `mustOpen_queryFrag`; no Lean statement of the rest |
| The bounds for ZT-P′ in the two-oracle model and with advice | 5 | By the proofs of salted-spec.md with the two cases of section 5; the referee report found that they follow; not written out again |
| The reduction with theorem E | 5 | As theorem R of salted-spec.md, which is conditional on that note's givens |
| Awareness as a theorem of the ideal model | 5 | Open; a sketch for the present event |
| The prices of the replay's arithmetic, the six trees with marks, the algebra | 6.1 | Estimates; to be proved; no program |
| The prices of the run, the decoder and the index | 6.1 | leanVM's and the repository's formulas, evaluated |
| The step cap $2^{35}$ | 6.2 | Lean theorem `stepCapLite_le` |
| The step cap $2^{33}$ | 6.2 | Arithmetic; to be proved |
| The step cap $2^{30}$ | 6.2 | Open; a docstring in leanVM's sources, with three of its ingredients proved |
| The numbers of 6.3 | 6.3 | Computed from the formulas; those at $2^{35}$ and $2^{30}$ agree with the referee report's |
| A referee program that decides a win of ZT-P′ | 8 | Open |

## 8. A plan for the formalization

Each step stands by itself and can be merged without the later ones.

**Step 1, the extractor as a definition.** In leanVM's formalization beside the present extractor, or in the fork the repository pins.

- New: the marked inversion (`subtreeLeaves` and `leafOf` with the empty leaf where a preimage is missing) and lemma M. A replay that records the events other than the words; the repository's `listedRoots` already reads the roots off the same run. The ladder from the announced shape. The fold of a leaf, which is the kernel of the verifier's `enforcedSum`. The loop E3 with interpolation as its reference definition.
- Reused unchanged: `novelFwd` for the encoding, `candidateExecutionIn` with its theorems `candidateExecutionIn_valid` and `candidateExecution_of_extracted`, the layout and the step cap.
- First theorem: whatever the extractor returns is a valid execution. It needs nothing of sections 1 and 3.

**Step 2, the erasure decoder.** Its specification is interpolation, which CompPoly has. Its fast form needs the additive transform with a shift and its inverse, which CompPoly has for values in a module over the field, so for $E$ over $K$ (`AdditiveNTT/Coset.lean`: `ntt` with a shift, `inetwork`). leanVM's own `novelFwd` and `novelInv` are proved on the first $2^\kappa$ points only. CompPoly has a unique decoder with errors and no erasure decoder, no erasure locator and no product tree in the novel basis. New: the identities for $Z$ of 2.5, the equality of the fast form with interpolation, and the direct locator. The product tree is an optimisation for after the cost statement exists. The decoder is of use outside this project, so CompPoly is the place for it.

**Step 3, the statement about one proof.** In the repository.

- The events: R as a definition over `BadChallenges`, Q beside it in `RecursionStatement/Events.lean`, with "supported" and the split by `CompleteAt`.
- The doom at the boundaries, (D3) to (D5). Two routes. Directly from leanVM's specifications by the rules of the calculus. Or through the repository's executable doom, which is the same unfolding and equals the certificate's doom on every reachable history, readings included (`leanVmDoomDecides`); the repository's density proof already reasons about readings in this way (`Recursion/Density/`). I did not check that the executable doom gives (D4) and (D5) in the forms stated.
- Lemma A, lemma P, lemmas O, C, S and L, and theorem E, against leanVM's `LevelCode`, `iListOn`, `foldsN`, `decode`, `joinMsg`. The two shape facts of 1.6 as decidable statements over the parameter tables.
- Lemma Q: leanVM's `exists_agreeSet`, `escRet_queryFrag_le` and the pair for the last level with the weaker hypothesis, and a density statement for Q beside `BadChallengesDensity`.
- Lemma T and the corollary of 4.3 beside `escapeInBadChallenges`.
- Replaced: `Recursion/Core.lean`, the present statement about one proof. No longer needed for the theorem: `Recursion/ListExtraction.lean`, which relates the present extractor's zero-filled word to the listed history's, and `Recursion/Escape.lean` as far as it serves the step from a doomed run to an escape.

**Step 4, the extractor as a program of the cost machine, with its price.**

- Reused: the prices of the transforms, the runner, the index and the field's functions (leanVM's `Cost/Bounds/`), and the repository's compiled Keccak with its price (`Recursion/TreeProgram/Keccak.lean`, `KeccakCost.lean`).
- New: the verifier's run compiled to the machine and priced. leanVM's compiled extractor replays the verifier's first two steps only. This is the largest new item on the cost side. Then the six inversions, the loop and the erasure decoder with their prices.
- The step cap: restate `stepCapLite_le` at $2^{33}$, then prove the block lemma for $2^{30}$, and restate the repository's `decoderBudget_le` with the result.
- No longer needed for this extractor: leanVM's list decoder, its fast form and their prices (`Protocol/Extraction/Fast/`, `Cost/Bounds/PM*`, `RothRuckenstein`).

**Step 5, the tree and the reduction.**

- `Recursion/Tree.lean`, `Aggregation.lean` and the salted tree (`Recursion/Salted/`) use the statement about one proof through its conclusion and the extractor through `nodeExecution` and `nodeExecutionAt`. They change in the name of the extractor, in the awareness event (Q with an incomplete word in place of `IncompleteQueryEscape`) and in the witness event (R or Q over complete words in place of `WitnessEscape`).
- `Recursion/TreeProgram/`: `ExtractorCost.lean` enters leanVM's compiled extractor at the listed evaluations and changes to the new program and budget; `DecoderCost.lean` takes the new step bound. The other files call the extractor program as a part and keep their shape.
- The salted game for a proof's challenge groups (`WinsProof` in `RecursionStatement/Salted/Games.lean`) becomes ZT-P′.
- The witness game's referee program (`RecursionStatement/Check.lean`, `Doom.lean`, `Doom/`, with `witnessCIReferee_iff`) decides the present witness event by evaluating the computed doom on the listed history. A referee for ZT-P′ has to decide R, a statement over all readings, and Q. It is open. Its executable doom stays of use as the route to (D3) to (D5), and it lists candidates with leanVM's list decoder, so that decoder stays in the build as long as the referee does.
- The bounds against an ideal hash for the present events (`Recursion/Rom/`, `Recursion/Rpm/`, the theorem `coreEvents_rom`) are about awareness and the witness game together. They have to be proved again for the new events: at groups without openings through `badChallengesDensity`, which they do not use today, and at query groups through lemma Q. They are evidence and not part of the theorem, so this step can come last.

**Order.** Steps 1 and 2 are independent of each other and of the rest. Step 3 needs the definition of step 1 and the specification of step 2, not the fast form. Step 4 needs steps 1 and 2. Step 5 needs steps 3 and 4.

## Sources

- [LCH14] *Novel Polynomial Basis and Its Application to Reed–Solomon Erasure Codes.* FOCS 2014; read in the version [arXiv 1404.3458v2](https://arxiv.org/abs/1404.3458), 10 pages. Checked here: Algorithm 2 on p. 6; the product of the message polynomial with the locator of the erasures and equations (37) and (38) on pp. 6–7; the appendix, equations (44) to (49) on p. 9, where the locator's values are computed from a table of discrete logarithms.

**Read in leanVM's formalization,** as definitions and statements: the calculus of specifications with its rules and leaves; the assembly of the verifier's specification; the specifications of the fold rounds, of a level with and without a next level, of the tail, of the levels and of the stacked opening; the level code, the lists, the folds, the out-of-domain separation, the query lemmas; the candidates and the doom at the root; the statements of the front phases' pre- and postconditions; the extractor, its reference definitions, the Merkle inversion, the candidate run and the step cap; the prices and budgets cited in section 6. **In the repository:** the events, the statement about one proof and its proof, the bad challenges and the lemmas on readings, the executable doom's rules and its top level, the salted tree's use of the extractor, the cost statements. **In CompPoly:** the declarations of the coset transform.

**Not checked.** The proofs of the Lean theorems cited. The bus and the table sumcheck leaf by leaf. The two shape facts of 1.6, which are the referee report's computation. The operation counts behind the estimates of 6.1. That the executable doom yields (D4) and (D5) as stated.

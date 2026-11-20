# An extractor that locates errors and decodes from erasures

Research note, 2026-11-20. It works out, for leanVM's WHIR as its formalization defines it, an extractor for one proof that does not list-decode: it follows the later rounds of the proof backwards from the final polynomial, finds at each level the columns where the committed word agrees with the codeword the later rounds determine, and decodes from those columns. It reads this repository at revision `7ce6ec4`, leanVM's formalization at `8d96fc4`, ArkLib at `31ff7dd` and CompPoly at `e28da34`. Nothing here is checked by Lean, and no Lean was run. Section 8 says for every result whether it is proved here, a sketch, an estimate, taken from a Lean theorem, or taken from a paper.

## Answers in short

1. **The extractor.** Replay the verifier to get the roots, the fold challenges and the final polynomial. Rebuild every committed word from the list. From the last level to the first: encode the message obtained so far, fold the level's word with the level's challenges, take the listed columns where the two agree, and interpolate each lane of the word on $2^{\kappa}$ of those columns. The lanes of the first level are the stack, which is run as now. It is deterministic and has no search.
2. **Correctness.** If the verifier accepts and this extractor returns no valid execution, then there is an unlisted input, a list collision, a group of challenges without an opening that is bad in the sense the repository already defines (`BadChallenges`: some reading of the history with fewer listed columns leaves leanVM's doom), or a query group at which a member of the next list passes although its encoding is not close to the folded word. The first three kinds exist in the repository, and the density of the third is proved there. The fourth is new: it is leanVM's query rule asked of one list member in place of the whole list, with the same bound $((A-1)/n)^t + (t+1)L'/|E|$, proved here on paper. The fold challenge needs no new event: a fold that agrees on a column where the word does not is an escape of leanVM's doom on a reading with fewer columns. The extractor works on listed columns, for every level and not only the first.
3. **Cost.** At the largest proof size the algebra costs about $2^{50.4}$ word operations with a product-tree locator, or $2^{54.3}$ with a quadratic one (my estimates, built from leanVM's proved constants), against $2^{82}$ for the list decoder. One candidate is run in place of up to $2^{12}+1$. A node then costs about $2^{56.8}$ with leanVM's budgets as they are, of which the guest witness decoder's budget is $2^{56.35}$. That budget is loose by $2^{2.9}$: it is taken at $2^{35}$ steps, and leanVM proves at most $2^{30}$. With that, a node is about $2^{54.9}$.
4. **The number.** In the reduction of salted-spec.md section 5.3, at depth 2, a list of $2^{20}$ inputs and $\tau = 1$: the extractor's part of the budget falls from $2^{90.1}$ to $2^{64.9}$, and the bound from $2^{-36.9}$ to $2^{-62.1}$ for an adversary of fewer than $2^{60}$ steps and $2^{-61.5}$ for one of $2^{64}$ steps. With the step cap at $2^{30}$ these are $2^{-64.0}$ and $2^{-62.4}$. The form of the hypothesis that does not charge the extractor gives $2^{-63.0}$ at $2^{64}$ steps.
5. **The regime.** The extractor uses the Johnson bound nowhere. It needs agreement on $2^{\kappa}$ listed columns, which is the information-theoretic minimum. The correctness proof needs a bound on the list size and a count of the exceptional fold challenges at the threshold, as numbers; within the Johnson bound both are theorems, and beyond it they are the conjectures that soundness rests on anyway. In the tree theory the Johnson bound enters outside leanVM's certificate in two places: the present extractor, and the referee, which lists candidates with the same decoder.
6. **Formalization.** New: the extractor, an erasure decoder with its correctness, the replay of the verifier in the cost machine, the per-member query lemma, and the proof of the theorem (the backward induction over readings). Reused: the Merkle inversion, the novel-basis transforms and their prices, the candidate run, the `BadChallenges` set with its density proof, and leanVM's certificate unchanged. No longer needed: leanVM's list decoder with its fast form and prices, about 23,000 lines. CompPoly has the additive transform on shifted cosets with its inverse, plain interpolation, and a unique decoder with errors; it has no erasure decoder.
7. **Literature.** I did not find this extractor written out. The WHIR and STIR papers extract by list decoding and count the list decoder's time in the extraction time; their round-by-round knowledge soundness gives the extractor the transcript only up to the current round, so an extractor that reads later rounds is outside that definition. The book on proofs from hash functions gives its straightline extractor every prover string and every verifier message, which is what this extractor reads. The common agreement set it relies on is the correlated agreement theorem of the proximity gaps paper and the mutual correlated agreement of the WHIR paper.

## 0. leanVM's WHIR, as formalized

**Fields and codes.** $K$ is the field of $2^{64}$ elements and $E$ its cubic extension. The domain points are $x_v$, the element of $K$ whose bits are those of $v$, so $x_v + x_{v'} = x_{v \oplus v'}$. The code $C_{\kappa,R}$ has the words $v \mapsto \sum_{j<2^\kappa} g_j X_j(x_v)$ for $v < 2^{\kappa+R}$, with $X_j$ the novel polynomial basis; $X_j$ has degree $j$, so this is the Reed–Solomon code of dimension $2^\kappa$ on $n = 2^{\kappa+R}$ points.

**The ladder.** A stack of $2^\mu$ words of $K$, $16 \le \mu \le 30$, is opened at a rate exponent $R \in \{1,\dots,4\}$ by levels $i = 0, \dots, r-1$. Level 0 folds $\ell_0 = 6$ variables and every later level 4, until at most 5 remain. The rate exponents are $R_0 = R$, $R_1 = R + 3$ and $R_{i+1} = R_i + 3$. With $\kappa_i = \mu - \sum_{j \le i} \ell_j$, commitment $i$ is a Merkle tree over $n_i = 2^{\kappa_i + R_i}$ columns, and a column's leaf holds $2^{\ell_i}$ lanes: words of $K$ at level 0, elements of $E$ as three words at later levels. An honest lane $u$ is the encoding in $C_{\kappa_i,R_i}$ of block $u$ of a message of $2^{\kappa_i + \ell_i}$ entries; at level 0 the message is the stack. Each level has a number $t_i$ of query positions from a table.

**At the largest size**, $\mu = 30$ and $R = 4$:

| Level | $\ell_i$ | $R_i$ | $\kappa_i$ | $\log_2 n_i$ | $t_i$ |
|---|---|---|---|---|---|
| 0 | 6 | 4 | 24 | 28 | 57 |
| 1 | 4 | 7 | 20 | 27 | 33 |
| 2 | 4 | 10 | 16 | 26 | 23 |
| 3 | 4 | 13 | 12 | 25 | 18 |
| 4 | 4 | 16 | 8 | 24 | 15 |
| 5 | 4 | 19 | 4 | 23 | 12 |

The residual has 16 entries.

**A level.** Level $i$ runs $\ell_i$ fold rounds; each is a challenge $s$ and then a round polynomial of the prover. A fold maps a word with lanes $O(0), O(1), \dots$ to the word with lanes $(1-s)\,O(2u) + s\,O(2u+1)$. After the rounds the level's word $W_i$ is folded to one lane, $c_i$. At a level with a next one the prover then commits $W_{i+1}$, the verifier draws an out-of-domain point $z$ and reads the answer $y$, a proof of work of 17 bits follows, and the query group: $t_i$ positions, a challenge $\lambda$, and the opening of $W_i$ at the positions. The verifier computes $c_i$ at the positions from the opened leaves and glues into its running sumcheck claim the claim on $y$ with $\lambda$ and the $t_i$ claims "the encoding of the message of $W_{i+1}$ equals $c_i$ at the position" with $\lambda^2, \lambda^3, \dots$. At the last level the prover sends the residual $G_r$ in the clear in place of a commitment, and the glued claims are about its encoding. Tail rounds, a plain sumcheck on $G_r$, and a terminal check end the opening. In front of the opening are the bus, the table sumcheck, the Keccak reduction and ring switching, which end in a list of claims on the stack that one challenge batches. The only commitment in front is the stack's.

**Listed columns and lists.** With a fixed hash a committed word is read through the adversary's list: a column is listed when an opening of it climbs to the root through listed inputs, and an unlisted column's leaf is empty. For a word $O$ with listed columns $\Lambda$, the list $\mathrm{List}_\Lambda(O)$ is the set of interleaved codewords that agree with $O$, on all lanes, on at least $A$ columns of $\Lambda$. Here $A = A_i = \lceil(\sqrt{\rho_-} + \eta_i)\,n_i\rceil$ is the level's threshold (`thr`), at the Johnson radius with a slack $\eta_i$ from a table, and the list has at most $L_i$ members (`listMax`). The candidates of the stack's word are the stacks whose encoding is in the list of $W_0$.

**leanVM's doom** is a predicate on prefixes of the history. I use it only at the following places, as I read it off the pre- and postconditions of leanVM's specifications (`leanVmSpec_D_commit`, `StackedPre`, `LevelPre`, `FoldInv`, `FoldMid`, `MidC`, `OodC`, `GlueC`, `GlueFinC`, `TailInv`). The other conjuncts of these predicates are facts about the verifier's state that hold on every run at an admissible shape (the ladder's arithmetic, round polynomials built to sum to the target), and I leave them out.

- (D1) After the stack's root: doomed if no candidate satisfies the leanISA relation.
- (D2) At the start of level 0 and in the fold rounds: doomed exactly when every member of the list of the current word violates the running claim.
- (D3) After the commitment of $W_{i+1}$: doomed as at the end of the fold rounds of level $i$. After the out-of-domain point: the same, and the members of the list of $W_{i+1}$ have distinct values at $z$ (`OodSep`).
- (D4) After the query group: doomed exactly when every member of the list of $W_{i+1}$ violates the glued claim; this is the doom at the start of level $i+1$. At the last level: when $G_r$ violates the glued claim.
- (D5) A prover move keeps doom, and an accepted history is not doomed at its end (`Cert.read`, `grind`, `commit`, `final`).

The certificate's doom is the composition of these predicates by the calculus's `bind`, and a leaf's doom is its precondition at the start and its postcondition after its event (`sampleD`, `bindD`). Unfolding it at each boundary is a step of the formalization that I did not do.

## 1. The extractor

**Input.** The program, the public input, the proof $\pi$, and the list $L$ with Keccak-256 at its inputs.

**E1, replay.** Run the verifier on $\pi$ as the deployed verifier runs, computing the sponge with Keccak-f. Keep the announced layout and rate, the ladder, the root and shape of every commitment, the fold challenges $s_i \in E^{\ell_i}$ of every level, and the residual $G_r$. If the verifier rejects, return nothing.

**E2, the words.** For every level $i$ rebuild $W_i$ from the list by leanVM's Merkle inversion (`committedLeaves`) under the level's root. $\Lambda_i$ is the set of columns whose leaf has the level's width.

**E3, backwards.** Set $G := G_r$. For $i = r-1$ down to $0$:

- a. $e := \mathrm{Enc}_{\kappa_i,R_i}(G)$, one forward transform.
- b. $c(v) := \sum_u \mathrm{eq}(s_i, u)\, W_i(v)[u]$ for $v \in \Lambda_i$, the verifier's own fold of a leaf.
- c. $S_i := \{v \in \Lambda_i : c(v) = e(v)\}$. If $|S_i| < 2^{\kappa_i}$, return nothing. Let $T$ be the first $2^{\kappa_i}$ elements of $S_i$.
- d. For every lane $u < 2^{\ell_i}$, let $g_u$ be the novel-basis coefficients of the polynomial of degree below $2^{\kappa_i}$ that takes the value $W_i(v)[u]$ at $x_v$ for $v \in T$.
- e. $G :=$ the message whose blocks are the $g_u$, in leanVM's layout of a level's message (`joinMsg`).

At $i = 0$ the lanes are words of $K$, the interpolation is over $K$, and $G$ is a stack $q$: its cell $j + 2^{\kappa_0} u$ is $g_u[j]$.

**E4, the run.** Return leanVM's `candidateExecutionIn` of $q$: the halting run of its memory image within the step cap, if it has the public boundary.

**What it reads.** The roots, the challenges and the residual from the replay, and the words from the list. It does not use the out-of-domain answers or the opened leaves. It reads every commitment, where the present extractor reads the first.

**Step d as an algorithm.** Interpolation on $T$ is erasure decoding with the columns outside $T$ erased. Let $Z(x) = \prod_{v \in D \setminus T}(x + x_v)$ with $D$ the domain, of degree $n - 2^\kappa$, the same for all lanes of a level. For a lane with values $y_v$ and interpolant $f$, the product $h = fZ$ has degree below $n$ and takes the value $y_v Z(x_v)$ on $T$ and $0$ on the rest of $D$. So one inverse transform on $D$ gives $h$, one forward transform evaluates $h$ on the shifted domain $x_n + D$, where $Z$ has no root, a pointwise division gives $f$ on the $2^\kappa$ points of a sub-coset, and one inverse transform on that sub-coset gives the coefficients of $f$. The product $fZ$ is the first step of the erasure decoder of [LCH14, Algorithm 2, pp. 6–7], which then recovers the erased symbols through the formal derivative of $h$; here the coefficients of $f$ are wanted, and the division on a shifted coset gives them.

**The locator $Z$** is needed on $T$ and on the sub-coset. Two ways. *Quadratic:* the vanishing polynomial of $D$ is constant on the shifted domain and has a constant derivative on $D$, so $Z$ is that constant divided by $Z_T(x) = \prod_{v \in T}(x + x_v)$ on the coset, and divided by $\prod_{v' \in T, v' \ne v}(x_v + x_{v'})$ at $x_v \in T$: $2 \cdot 4^{\kappa}$ products. *Product tree:* multiply the linear factors of $Z$ along a binary tree of the index bits, each product by transforms. [LCH14, Appendix, p. 9] computes the locator's values with discrete logarithms and two fast transforms over the index bits, which I did not price.

## 2. Correctness

### 2.1 Events

All events are about the listed history: the extracted history of the verifier's run with the hash answering the listed inputs and the IV input, as in `RecursionStatement/Events.lean`. A *reading* of a history with fewer columns is the repository's `ReadsFewer`: the same events, with some columns of some committed words left empty.

- **Unlisted** and **Collision**, as now.
- **R, a bad group without an opening.** A boundary $h$ and a group end $h_e$ of the listed history with `BadChallenges prog input h h_e`: the group opens no column, and some reachable reading of $h$ with fewer columns is doomed at $h$ and not doomed after the same challenges. This is the repository's predicate, unchanged.
- **Q, an unsupported member passes a query group.** Call a member $V$ of $\mathrm{List}_{\Lambda_{i+1}}(W_{i+1})$ *supported* when its message $G_V$ satisfies the running claim $(\Phi, \sigma)$ of the end of level $i$'s fold rounds and $\mathrm{Enc}_{\kappa_i,R_i}(G_V)$ agrees with $c_i$ on at least $A_i$ columns of $\Lambda_i$. Q holds at level $i < r-1$ when the members of the list of $W_{i+1}$ have distinct values at $z$ and some unsupported member satisfies the glued claim after the query group. At the last level, with $G_r$ in place of the member: $G_r$ is unsupported and satisfies the glued claim.

Q is split as the present escape at a column query is: over committed words that the list holds completely it is an event for the hypothesis on Keccak, and over an incomplete word it is a break of awareness.

**The present events are among these.** An escape of leanVM's doom at a group without an opening is R, with the history as its own reading. An escape at a query group is Q: before the group every member of the list of $c_i$ violates $(\Phi,\sigma)$ and the out-of-domain values separate, by (D3); after it some member $V$ of the next list satisfies the glued claim, by (D4); and $V$ is unsupported, because the encoding of a supported member is a member of the list of $c_i$ that satisfies $(\Phi,\sigma)$.

### 2.2 The theorem

**Theorem E.** Let the verifier accept $\pi$ at Keccak, and let the extractor of section 1 on the list $L$ return no valid execution. Assume $A_i \ge 2^{\kappa_i} + 1$ at every level. Then Unlisted, Collision, R or Q holds.

leanVM proves $A_i \ge 2^{\kappa_i}$ (`two_pow_le_thr`). The assumption holds at the deployed parameters: $A_i \ge \sqrt{(2^{\kappa_i}-1)\,n_i}$, with $\kappa_0 \ge 10$ and $n_0 \ge 2^{\kappa_0+1}$ at level 0 and $n_i \ge 16 \cdot 2^{\kappa_i}$ at later levels.

### 2.3 Four lemmas

**Lemma U (uniqueness; proved).** Two interleaved codewords of $C_{\kappa,R}$ that agree on $2^\kappa$ columns are equal. Two polynomials of degree below $2^\kappa$ that agree at $2^\kappa$ points are equal, lane by lane. $\square$

**Lemma S (a reading with one member; proved).** Let $V \in \mathrm{List}_\Lambda(O)$ and let $\Lambda' \subseteq \Lambda$ be a set of columns on which $V$ and $O$ agree. If $|\Lambda'| \ge A$ then $\mathrm{List}_{\Lambda'}(O) = \{V\}$. *Proof.* A member agrees with $O$, so with $V$, on $A \ge 2^\kappa$ columns of $\Lambda'$, and is $V$ by lemma U. $\square$

**Lemma P (from a reading to R; proved from (D5) and the definition of `BadChallenges`).** Let $a$ and $b$ be boundaries of the listed history, $a$ before $b$, with no opening between them. Let $\rho$ be a reading with fewer columns of the history up to $b$ that keeps listed every column opened before $a$. If leanVM's doom holds on $\rho$ at $a$ and not at $b$, then R holds. *Proof.* The prefixes of $\rho$ are reachable: an opening before $a$ reads columns that $\rho$ lists, and no later event up to $b$ is an opening. By (D5) a prover move keeps doom on $\rho$. So there is a group between $a$ and $b$ at whose start $\rho$ is doomed and at whose end it is not. That group, with the corresponding prefix of $\rho$, is an instance of `BadChallenges`. $\square$

**Lemma B (one fold round, backwards; proved from (D2), lemmas U, S, P).** Let $O$ be the word of level $i$ after some of its fold challenges, on the listed columns $\Lambda$, let $s$ be the next challenge and $O' = \mathrm{fold}_s(O)$. Let $U' \in \mathrm{List}_\Lambda(O')$ satisfy the running claim after the round, and let $S'$ be the set of columns of $\Lambda$ where $U'$ and $O'$ agree. Then R holds at this round, or there is $U \in \mathrm{List}_\Lambda(O)$ with $\mathrm{fold}_s(U) = U'$ that satisfies the running claim before the round and agrees with $O$ exactly on $S'$ within $\Lambda$.

*Proof.* (a) Take the reading that lists $W_i$ only on $S'$. Level $i$'s word is not opened before its fold rounds end, so lemma P applies. After the round, $U'$ agrees with $O'$ on $S'$, $|S'| \ge A$, so $U'$ is in the list on this reading and satisfies the claim: not doomed, by (D2). If the reading is doomed before the round, R holds. (b) Otherwise some $U \in \mathrm{List}_{S'}(O)$ satisfies the claim before the round. It agrees with $O$ on a set $T \subseteq S'$ with $|T| \ge A$. A fold of rows that agree agrees, so $\mathrm{fold}_s(U)$ agrees with $O'$, and so with $U'$, on $T$; both are interleaved codewords, so $\mathrm{fold}_s(U) = U'$ by lemma U. For the same reason every column of $\Lambda$ where $U$ and $O$ agree is in $S'$. (c) Suppose $U$ and $O$ differ at some $v \in S'$. Take $T_0 \subseteq T$ with $A - 1$ elements and the reading that lists $W_i$ only on $T_0 \cup \{v\}$. Before the round a member of the list on this reading agrees with $O$ on all $A$ columns; on $T_0$, where $O = U$, it agrees with $U$, so it is $U$ by lemma U and $A - 1 \ge 2^\kappa$; but $U$ differs from $O$ at $v$. So the list is empty and the reading is doomed. After the round $U'$ agrees with $O'$ on $T_0 \cup \{v\}$, is in the list and satisfies the claim: not doomed. R holds by lemma P. $\square$

Part (c) is the answer to the question about the fold challenge. A column where the fold agrees and the word does not is what mutual correlated agreement excludes. It needs no event of its own, because on the reading $T_0 \cup \{v\}$ it creates a list member out of nothing. leanVM's certificate counts such challenges in its fold rule, in the term $2^{\ell-1} E_{mca}$: ArkLib's exact line agreement, on which the count rests, says that outside its exceptional challenges the agreement set of a codeword with the fold is the common agreement set of the two rows (`LineExactAgreementBound`). But the certificate charges a challenge only on a history that is doomed before it, and the repository's set charges it on every reading; the second is what the proof uses.

### 2.4 Proof of theorem E

Assume none of the four events.

**Step 0, the listed run.** Without Unlisted the verifier accepts with the hash answering the list. Without Collision those answers are injective, so each root commits to one word on its listed columns, and the word the extractor rebuilds in E2 is the word of the listed history. For the first commitment this is the repository's `extract_listed` with leanVM's `committedWordC_eq`; the same lemma applies under any root. All columns opened in the listed run are listed.

**Step 1, the residual is supported.** If $G_r$ violated the glued claim after the last query group, the listed history would be doomed there by (D4) and not at its end by (D5), with no opening after; lemma P with the history as its own reading gives R. So $G_r$ satisfies the glued claim, and without Q it is supported: it satisfies the running claim of the end of the last level's fold rounds, and $U := \mathrm{Enc}(G_r)$ agrees with $c_{r-1}$ on at least $A_{r-1}$ listed columns. So $U$ is a member of the list of $c_{r-1}$ that satisfies the claim.

**Step 2, a level backwards.** Suppose that at level $i$ the encoding $U$ of the message $G$ the extractor holds is in $\mathrm{List}_{\Lambda_i}(c_i)$ and satisfies the running claim after the level's last fold round. The set $S_i$ of E3c is the set of listed columns where $U$ and $c_i$ agree, and $|S_i| \ge A_i$. Apply lemma B to the level's $\ell_i$ rounds from the last to the first. Without R it gives $V_i \in \mathrm{List}_{\Lambda_i}(W_i)$ that folds to $U$ under $s_i$, satisfies the running claim at the start of the level, and agrees with $W_i$ exactly on $S_i$ within $\Lambda_i$. So every lane of $W_i$ agrees on $T \subseteq S_i$ with the lane of $V_i$, the interpolation of E3d returns the message of that lane, and the message of E3e is the message $G_{V_i}$ of $V_i$.

**Step 3, a query group backwards.** For $i \ge 1$, $V_i$ satisfies the claim at the start of level $i$, which by (D4) is the glued claim after the query group of level $i-1$. If the members of the list of $W_i$ did not have distinct values at $z$: take the reading that lists no column of $W_{i-1}$. Before the out-of-domain point the list of $c_{i-1}$ on it is empty, so it is doomed by (D3); after the point it is not, by (D3); $W_{i-1}$ is not opened before; lemma P gives R. So the values are distinct, and without Q the member $V_i$ is supported: $\mathrm{Enc}_{\kappa_{i-1},R_{i-1}}(G_{V_i})$ is in the list of $c_{i-1}$ and satisfies the running claim after level $i-1$'s last fold round. This is the hypothesis of step 2 at level $i-1$.

**Step 4, the stack.** Steps 1 to 3 run down to level 0. The extractor does not stop in E3c, and its stack $q$ has the encoding $V_0 \in \mathrm{List}_{\Lambda_0}(W_0)$, which satisfies the running claim at the start of level 0. By leanVM's bridge between the list of level 0 and the candidates (`exists_candidate_of_mem_iList`, `claimSum_encStack`), $q$ is a candidate.

**Step 5, the front.** Take the reading that lists $W_0$ only on $S_0$. By lemma S its only list member is $V_0$ and its only candidate is $q$. At the start of level 0 it is not doomed, by (D2). If $q$ does not satisfy the leanISA relation, it is doomed after the stack's root, by (D1). No group in front of the opening opens a column, so lemma P gives R. So $q$ satisfies the relation, and leanVM's `candidateExecution_of_extracted` gives a valid execution from $q$, which the extractor returns in E4. This contradicts the hypothesis. $\square$

**What the proof does not redo.** It never opens leanVM's analysis of the bus, the sumchecks, the Keccak reduction, ring switching or the batching. They enter through one reading, in step 5.

### 2.5 The densities

**R.** The repository proves that at every reachable boundary the share of bad challenges, discounted by the proof of work, is at most $2^{-128}$ (`badChallenges_rare`), and that the set is fixed by the history read on any larger list without a collision (`escapeInBadChallenges`). Both are used as they are.

**Lemma Q (the query group for one member; proved here).** Fix the history before a query group of level $i < r-1$, with the members of $\mathrm{List}_{\Lambda_{i+1}}(W_{i+1})$ having distinct values at $z$. Over uniform positions and $\lambda$, the probability that some unsupported member satisfies the glued claim is at most $((A_i - 1)/n_i)^{t_i} + (t_i + 1)\,L_{i+1}/|E|$. At the last level the probability that an unsupported $G_r$ satisfies it is at most $((A_i - 1)/n_i)^{t_i} + t_i/|E|$.

*Proof.* For a member $V$ the glued claim is $d_\Phi + \lambda\, d_z + \lambda^2 \sum_k \lambda^k d_k = 0$, where $d_\Phi$ is the discrepancy of $V$ on the running claim, $d_z$ on the out-of-domain claim, and $d_k = \mathrm{Enc}(G_V)(p_k) - c_i(p_k)$ at the $k$-th position. This is leanVM's `glueMid_runW`, `glueMid_target` and `enfOf_eq`, which needs the positions listed; an unlisted position is not opened. If one of the discrepancies is not zero, at most $t_i + 1$ values of $\lambda$ satisfy the claim, at most $(t_i+1)L_{i+1}$ over the list. Otherwise $d_\Phi = d_z = 0$ and every position is in the set $T_V$ of listed columns where $\mathrm{Enc}(G_V)$ and $c_i$ agree. At most one member has $d_z = 0$, since the values at $z$ are distinct. If it is unsupported with $d_\Phi = 0$ then $|T_V| < A_i$, and all $t_i$ positions, which are independent and uniform by leanVM's `retExp_sampleQueries_le`, fall in $T_V$ with probability at most $((A_i-1)/n_i)^{t_i}$. The last level is the same with one member and no out-of-domain claim. $\square$

This is leanVM's `exists_agreeSet` and `escRet_queryFrag_le` with the hypothesis "every member of the list of $c_i$ violates $(\Phi,\sigma)$" replaced by "the member is unsupported". Their proofs use the hypothesis only through the one member with the right out-of-domain value.

**The bound.** The two expressions are leanVM's `eQuery` and `eQueryFinal`. After the discount $2^{-17}$ for the proof of work they are at most leanVM's `whirEps`, which is at most $2^{-128}$ at the deployed parameters (`Params/Deployed.lean`). So every group has the bound it has now.

**Fixed before the challenges (argued).** For lists $L \subseteq L'$ with no collision in $L'$ and a query group over words that $L$ holds completely: the opened word and $c_i$ are the same on $L'$, a member of the next list on $L$ is a member on $L'$, and "unsupported" depends on the member and the opened word only. So Q on $L$ is Q on $L'$, unless the out-of-domain values do not separate the larger list, which is R on $L'$ by step 3. Over an incomplete opened word this fails, as it does now: a prover that lists only the columns it opens has an empty list and passes.

### 2.6 Why a new event is needed

**A transcript the present events do not catch.** Let the prover commit the encoding of a valid stack and run the protocol honestly up to level $i$. As $W_{i+1}$ it commits a codeword $V'$ whose message satisfies the running claim and is not the folded message, and it answers the out-of-domain point with the value of $V'$. The encoding of the message of $V'$ and $c_i$ are two codewords, so they agree on fewer than $2^{\kappa_i}$ columns; with probability below $2^{-R_i t_i}$ all positions fall there. The prover then continues honestly for $V'$. leanVM's doom never holds on this transcript: the valid stack keeps it off before the group, and $V'$ after it. The present extractor succeeds, since $W_0$ is the encoding of a valid stack. The extractor of section 1 follows $V'$ down to level $i+1$, finds fewer than $2^{\kappa_i}$ columns of agreement at level $i$, and stops in E3c. So its theorem needs an event that holds here, and Q is that event. A prover that also corrupts $W_i$ can raise the agreement up to $A_i - 1$ columns, which is the case the bound of lemma Q is for.

**The general point.** leanVM's doom is "every member of the list violates", and its escape is "all violated before, one satisfies after". An extractor that follows the transcript picks one member, and its proof needs the statement for that member: a member that violated before does not satisfy after. For groups without openings the repository's `BadChallenges` already is this statement, through lemma S: a reading that lists a word only where one member agrees has that member alone in its list. For query groups readings do not serve, because a reading must list the opened positions, and every transcript has a reading that is doomed before its query group and not after. So the per-member statement for query groups has to be made directly, and it is Q.

### 2.7 Listed columns

The extractor works on listed columns and needs no word to be complete. It needs, at every level, $2^{\kappa_i}$ listed columns in $S_i$, and under the theorem's hypotheses it has $A_i$. A list that holds $W_0$ well and a later word badly lets the present extractor succeed and this one stop; by steps 1 and 3 such an output has Q over an incomplete word, which is a break of awareness. So awareness is asked of every committed word, as the present definition of an incomplete query escape already does.

## 3. Cost

All prices are in word operations of leanVM's cost machine. The prices of the present parts are leanVM's and the repository's proved formulas. The prices of the new parts are my estimates from leanVM's proved constants: 345 per entry and stage of a transform on words of $K$ (the coefficient of `fastPathPrice`), 27 for a product in $K$ (`kMulC`), 2823 for an inverse (`invK_cost`). A transform on elements of $E$ with twiddles in $K$ is three transforms on words of $K$. No program was written.

**The new algebra at $\mu = 30$, $R = 4$**, the worst rate, as $\log_2$:

| Level | Encode | Fold the columns | Locator, quadratic | Locator, product tree | Lanes |
|---|---|---|---|---|---|
| 0 | 42.6 | 41.1 | 54.2 | 48.8 | 48.3 |
| 1 | 41.3 | 39.5 | 46.2 | 47.7 | 46.8 |
| 2 | 40.0 | 38.5 | 38.2 | 46.6 | 45.7 |
| 3 to 5 | below 39 | below 38 | below 31 | below 46 | below 45 |

The lanes are 64 words of $K$ at level 0 and 48 at later levels, each two transforms on $n_i$ entries and one on $2^{\kappa_i}$. In all: $2^{54.3}$ with the quadratic locator and $2^{50.4}$ with the product tree. Using the product tree at levels 0 and 1 and the quadratic locator below is a little cheaper still.

**The hashing.** The replay E1 is one run of the verifier, at most 12674 permutation calls, $2^{32.0}$ at leanVM's 335259 a call. The words are read from Keccak-256 at the listed inputs, which the tree extractor computes once for the tree, $2^{41.6}$ for $2^{20}$ inputs. The Merkle inversion of all six trees has fewer than $2^{29}$ leaves; leanVM's budget term for the index and the leaves, $(N + 2^{30})(D+3)^2(2^{15} + 2D + 2)$ with $D = \log_2(N+2)$, covers it: $2^{54.05}$ at $N = 2^{20}$. That term is itself loose: leanVM's price of the leaves (`committedLeavesPrice`) is $2^{46.8}$ for the six trees.

**One candidate.** The present budget runs up to $2^{12} + 1$ candidates, $2^{65.6}$; this extractor runs one, $2^{53.6}$ at leanVM's step cap of $2^{35}$.

**A node**, for a list of $2^{20}$ inputs, as $\log_2$:

| Part | Budgets as they are | Step cap $2^{30}$ |
|---|---|---|
| Algebra, product-tree locator | 50.4 | 50.4 |
| The candidate's run and tables | 53.6 | 48.6 |
| Index and leaves, leanVM's budget term | 54.05 | 54.05 |
| Guest witness decoder's budget | 56.35 | 53.4 |
| Statement digest and memory copy | 48.5 | 48.5 |
| **Node** | **56.8** | **54.9** |

With the quadratic locator the two totals are $2^{57.0}$ and $2^{55.6}$. The present node is $2^{82.0}$.

**Is the decoder's budget loose.** Yes, in two ways. First, the node's budget is taken at $2^{35}$ steps, the bound the cost side proves of the step cap (`stepCapLite_le`), while leanVM proves that the step cap is at most the stack's size, $2^{30}$ at admissible sizes (`stepCap_le_maxMu`), and an extracted execution has at most that many steps. At $2^{30}$ steps the budget is $2^{53.4}$, most of it the term for the address tables and the witness at a memory of $2^{30}$ words. Second, leanVM's own description says that on an execution with few children and claims the budget is several times what the compiled decoder spends. I did not measure the second.

**What dominates.** With budgets as they are, the decoder's budget. With the step cap at $2^{30}$, leanVM's budget term for the index and the leaves, then the decoder. With that term replaced by the price of the leaves, the decoder again, and a node is about $2^{53.7}$.

**A budget in the list's length (estimate).** A list of $N$ inputs lists at most $N$ leaves, and the first level's threshold is about $2^{\mu - 5.5}$ columns at rate exponent 1 and more at the others. So at $N = 2^{20}$ a proof with $\mu \ge 26$ has no candidate, and the extractor can stop after counting the listed leaves under the stack's root. With every size bounded through $\mu \le 25$ a node is about $2^{49.1}$. The present budget cannot use this, because the list decoder's term has a floor of $2^{81}$ whatever the size.

**Long lists.** The index is built at every node over the whole list, about $2^{25} N$ at leanVM's budget term: $2^{56.1}$ a node at $N = 2^{30}$, one complete proof of the largest size, and $2^{63.7}$ at $N = 2^{38}$, a complete tree of depth 2. With the list decoder gone this is the largest term for long lists. Building the index once for the tree would remove the factor of the node count.

## 4. The number

**The reduction** is theorem R of salted-spec.md with this extractor in the composed program and with the game for a proof's challenge groups changed to the events R and Q over complete words. The bound is $2e\,(2^{-128} + 2^{-177}) + 43\,e^2 \cdot 2^{-256} + 8\,e^2 \cdot 2^{-508} + 4\,\alpha_S(S,e)$ with $e = \lfloor (t + t_E + t_W)/\tau \rfloor + w$, and for $e$ below $2^{100}$ it is $2^{-127} e$ to the precision stated. The check cost $w$ is unchanged, below $2^{31}$ at depth 2. The density $2^{-128}$ is section 2.5. The ideal-model bound for the changed game is not derived again here; it needs the three facts of section 2.5 for Q, in the place where the present derivation uses leanVM's certificate for an escape at a query group.

**At $\tau = 1$ and a list of $2^{20}$ inputs**, with the product-tree locator, as $\log_2$:

| Depth | Nodes | $t_E$ now | $t_E$ new | Bound now | Bound new, $t \ll t_E$ | Bound new, $t = 2^{64}$ | New, step cap $2^{30}$, $t \ll t_E$ | The same, $t = 2^{64}$ |
|---|---|---|---|---|---|---|---|---|
| 0 | 1 | 82.0 | 56.8 | −45.0 | −70.2 | −63.0 | −72.1 | −63.0 |
| 1 | 17 | 86.1 | 60.9 | −40.9 | −66.1 | −62.8 | −68.0 | −63.0 |
| 2 | 273 | 90.1 | 64.9 | −36.9 | −62.1 | −61.5 | −64.0 | −62.4 |
| 3 | 4369 | 94.1 | 68.9 | −32.9 | −58.1 | −58.1 | −60.0 | −59.9 |

**Read against the other form.** The form of the hypothesis that does not charge the extractor's steps gives $2^{-63.0}$ at $t = 2^{64}$ at every depth. At depth 2 the extraction now costs about as much as that adversary, and the two forms differ by 1.5 bits, or 0.6 with the step cap at $2^{30}$. With the budget in the list's length of section 3 the extraction at depth 2 is $2^{57.2}$ and the two forms agree to the precision stated, up to depth 2.

**Other list sizes.** At $N = 2^{30}$ and budgets as they are a node is $2^{57.4}$ and the bound at depth 2 is $2^{-61.6}$, or $2^{-61.1}$ at $t = 2^{64}$. At $N = 2^{38}$ a node is $2^{63.7}$, all of it the index, and the bound at depth 2 is $2^{-55.2}$. The present bound is $2^{-36.9}$ at all three sizes.

## 5. The regime

**What the extractor needs.** At each level, $2^{\kappa_i}$ listed columns where the word agrees with the codeword the later rounds give. Its running time does not depend on how close the word is to the code. It has no threshold, no multiplicity and no list.

**What the proof needs** of the threshold $A_i$:

- $A_i \ge 2^{\kappa_i} + 1$, for lemmas U, S and B. This holds at any radius below $1 - \rho$.
- A bound $L_i$ on the list at agreement $A_i$. It enters the numbers of R and Q: the sumcheck count $2L$, the out-of-domain count $\binom{L}{2}\kappa$, the $\lambda$ count $(t+1)L$, the batching count, and the front's count over candidates.
- A count of the challenges at which the list of a fold is not the fold of the list, per pair of rows. It enters the number of R.

The second and third are combinatorial facts about the code. Up to the Johnson bound they are theorems, the list bound and ArkLib's exact line agreement, which leanVM uses. Beyond it they are conjectures: correlated agreement up to capacity, with a list bound, is [STIR, Conjecture 5.6, p. 28], and mutual correlated agreement beyond unique decoding is [WHIR, Conjecture 4.12, p. 25]. Neither is about an algorithm.

**So:** with this extractor, moving the parameters beyond the Johnson bound would change the certificate's numbers and their status from theorem to conjecture, and nothing else. With the present extractor it would also remove the extractor, since no efficient list decoder for Reed–Solomon codes beyond the Johnson bound is known. leanVM's parameters are inside the bound, so today the gain is the running time, not the regime.

**The tree theory outside the certificate** depends on the Johnson bound in two places, by a search of the sources.

- The present extractor: `Extraction.extract` decodes at `johnsonThreshold`, and `Recursion/ListExtraction.lean` and `Recursion/Core.lean` use that its list contains every candidate (`candidates_subset_decodeStacks`). Theorem E replaces this.
- The referee: its executable doom lists the candidates with `decodeStacks` and the lists of the later levels with the same lane decoder (`RecursionStatement/Doom/Commit.lean`, `Doom.lean`). It is a decision procedure with no running time claimed; beyond the Johnson bound it would need another way to enumerate a list, and a brute-force one exists.

The density proofs use the list bounds and the exceptional counts, which are the certificate's numbers.

## 6. Formalization

**The extractor as a definition.** New, and short: the replay, the loop over the levels, the fold of a leaf (the verifier's `enforcedSum` kernel), the comparison, the interpolation. It reuses leanVM's `committedLeaves` and `leafAt`, its `novelFwd` for the encoding, and `candidateExecutionIn` unchanged.

**The erasure decoder.** Its specification is plain interpolation, which CompPoly has with its correctness (`CLagrange.interpolate`, `CoefficientInterpolation.lean`). The fast form of section 1 needs transforms on a shifted coset and their inverse. CompPoly has them for values in a module over the field, so for $E$ over $K$ (`Fields/Binary/AdditiveNTT/Coset.lean`: `ntt` with a shift, `inetwork_ntt`). leanVM's own `novelFwd` and `novelInv` are proved on the first $2^\kappa$ points only (`Extraction/Novel.lean`). New: the locator, the identity $fZ = h$ in the novel basis, and the equality of the fast form with interpolation.

**Does CompPoly have what is needed.** The additive transform, on cosets, with its inverse: yes. Plain interpolation at arbitrary points: yes. A decoder: a unique decoder with errors, by the extended Euclidean algorithm, on a general domain and on a multiplicative transform domain (`Univariate/ReedSolomon/`), which is not needed here. An erasure decoder, an erasure locator, or a product tree in the novel basis: no, at the pinned revision.

**The correctness theorem** replaces `Recursion/Core.lean`, 158 lines, and its use of `Recursion/ListExtraction.lean`. New:

- The event Q in `RecursionStatement/Events.lean`, and the statement with R and Q in place of the two escape events.
- The doom at the boundaries of the opening on readings, (D1) to (D4). The repository's density proof already unfolds leanVM's specifications on readings with fewer columns (`Recursion/Density/Whir.lean`, `Form.lean`, `Lists.lean`), so the form exists; I did not check that it gives exactly these statements.
- Lemmas U, S, P and B and the induction of section 2.4, against leanVM's `LevelCode`, `iListOn`, `foldN`, `decode`.
- Lemma Q: `exists_agreeSet`, `escRet_queryFrag_le` and the final-level pair with the weaker hypothesis, and a density statement for Q beside `BadChallengesDensity`.
- That the extractor's stack is the stack of $V_0$: the erasure decoder's correctness with leanVM's `enc` and `encStack`.

**Reused unchanged:** leanVM's certificate and its bound; `leanVmSpec_D_commit`; `candidateExecution_of_extracted` and `extract_valid`'s content; the repository's `BadChallenges`, `escapeInBadChallenges` and `badChallenges_rare`; the tree (`Recursion/Tree.lean`, `Aggregation.lean`), which uses the statement about one proof through its conclusion only, with the witness event read as R or Q.

**To be redone because the event changes:** the bounds against an ideal hash for the witness game (`Recursion/Rom/`, `Rpm/`), at query groups; and the referee, which decides leanVM's doom on the listed history and would have to decide R, a statement over readings, and Q. By lemma S a reading with one member is a list member, so the referee would evaluate claims member by member; its list is still computed by list decoding. I did not work the referee out.

**The cost statements.** The extractor as a program of the cost machine with a proved price:

- Reused: the prices of the transforms (`Cost/Bounds/FastPath.lean`), the runner (`Runner.lean`), the index and the leaves (`Transcript.lean`, `TranscriptReplay.lean`, `Replay.lean`), the field's functions.
- New: the price of the erasure decoder and the loop; and the replay of the whole verifier with the sponge. leanVM's compiled extractor replays the verifier's first two steps only, and its verifier cost statement counts hash and permutation queries, not machine steps (`Protocol/Verifier/Cost.lean`). The repository's tree program has Keccak compiled with its price (`Recursion/TreeProgram/Keccak.lean`, `KeccakCost.lean`). Compiling the verifier's run to the machine and pricing it is, I guess, the largest new item on the cost side.
- No longer needed: the list decoder's fast form and its correctness (`Protocol/Extraction/Fast/`, 12,959 lines), and its prices (`Cost/Bounds/PMBasis`, `PMCore`, `PMFFT`, `PMLane`, `PMSolve` and `RothRuckenstein.lean`, about 9,700 lines).
- In this repository: `Recursion/Cost.lean` and `Recursion/TreeProgram/ExtractorCost.lean` change their budget and the node's decoder budget can be taken at $2^{30}$ steps; the rest of `Recursion/TreeProgram/` (2,087 lines) calls the extractor program as a part and keeps its shape.

**Where it lives.** The extractor and its price belong in leanVM's formalization, beside the present one, or in the fork. The theorem belongs here. leanVM's own end statement, knowledge soundness in the random-permutation model for its compiled extractor, is a separate matter: there the extractor is given the query transcript and does not query the permutation, so the challenges would have to be read off the transcript or given as input.

**Sizes.** I do not give line counts for the new parts. The per-level induction and the readings are the part whose size I cannot judge from the sources read.

## 7. Literature

Page numbers are printed pages. I read each statement at the cited place.

**Where the idea comes from.** The correlated agreement theorem says that if many points of a line through two words are close to a Reed–Solomon code, the two words agree with codewords on one common set of that density [PG20, Theorem 1.4, p. 4; affine spaces, Theorem 1.6, p. 5]. The WHIR paper's mutual correlated agreement asks more: except with small probability over the combination, every set on which the combination agrees with a codeword is a set on which every word does [WHIR, Definition 4.9, p. 23]. It is proved within unique decoding [WHIR, Lemma 4.10 and Corollary 4.11, p. 23] and conjectured beyond [WHIR, Conjecture 4.12, p. 25]. Given the codeword of the combination, this locates the errors of every row, and what remains is erasure decoding. Lemma B is this step, for leanVM's fold and with ArkLib's count in place of the conjecture.

**The WHIR and STIR papers do not use it for extraction.** Both define round-by-round knowledge soundness with an extractor that receives the transcript up to the prover's current message [WHIR, p. 19; STIR, p. 14], so it cannot read later rounds. Both build the extractor from a list decoder and count the decoder's time: extraction time $O(et_{poly} + et_{RS} + \ell \cdot 2^m)$ with $et_{RS}$ the list-decoding time [WHIR, Theorem 7.5, p. 59], by an extractor that list-decodes each oracle and keeps the codewords with the right out-of-domain value [WHIR, Lemma 7.6, p. 60, and the extractor on p. 61]; and extraction time $O(et_{poly} + m_{poly} \cdot et_{RS})$ [STIR, Theorem 7.1, p. 35, and Lemma 7.3, p. 38]. The proximity test alone is proved round-by-round sound, with no extractor [WHIR, Theorem 5.2, p. 34]. Two lemmas of the WHIR paper are the list form of what section 2 uses member by member: the list of a combination is the combination of the list [WHIR, Lemma 4.13, p. 25], and folding preserves list decoding [WHIR, Theorem 4.20, p. 28].

**Analyses of FRI.** [FSFRI] proves round-by-round knowledge soundness of FRI, where the witness is the close word itself and the extractor outputs the first oracle [FSFRI, p. 37]. For protocols over correlated agreement its extractor computes every tuple of codewords in correlated agreement with the transcript by a list decoder and tries each [FSFRI, Lemma 3.3, p. 21; Theorem 4.6, p. 29; the extractor on pp. 15 and 45]. Its definition gives the extractor the partial transcript and the prover's next message [FSFRI, Definition 3.13, p. 24].

**What the general compilers allow the extractor to read.**

- [BCS16] defines proof of knowledge under state restoration with an extractor that has oracle access to the prover [BCS16, Definition 5.1, p. 21], and its compiler preserves it [BCS16, Theorem 7.1, p. 27, and Section 7.3, p. 31]. Every round is available to such an extractor.
- The book gives its straightline extractor for an interactive oracle proof the instance, all prover strings and all verifier messages [Book, Definition 23.1.6, p. 260], and under state restoration also the whole trace [Book, Definition 23.2.3, p. 262]; the compiler's knowledge soundness is stated from the second [Book, Theorem 26.1.1, p. 288]. The extractor of section 1 fits both.
- The book's round-by-round knowledge soundness gives the extractor the prover's strings of the whole transcript, including those after the round in question, and not the verifier's messages [Book, Definition 31.1.6, p. 386]; it implies the state-restoration notion [Book, Theorem 31.3.1, p. 391]. The extractor of section 1 folds with the verifier's challenges, so it does not fit this definition as stated. [ARC] has a definition of the same shape and remarks that the extractor cannot use the later witness [ARC, Definition 5.5 and Remark 5.6, p. 22]; the extractor of one of its reductions decodes the first message to its list and picks the member that satisfies the constraint [ARC, Lemma 7.3, p. 29].

**Extractors that avoid decoding the committed word.** [BD21] gives two extractors for its commitment: one decodes each row, when the code has an efficient decoder for a constant fraction of errors, and the other rewinds the prover to collect enough combined rows and solves a linear system [BD21, pp. 14–15, Lemma 2, p. 15]. [BF23] also extracts by rewinding, collecting evaluations [BF23, p. 6 and pp. 27–30]. [FB24] works within unique decoding and runs a unique decoder on the committed word right after the commitment [FB24, pp. 20–21 with Definition 2.9; Theorem 4.17, p. 39; Remark 4.27, p. 44]. None of these reads the agreement set off the later rounds of one transcript.

**So,** as far as I checked, the extractor of section 1 is a use of mutual correlated agreement that the analyses of WHIR and STIR do not make, because their notion of knowledge soundness is round by round with a prefix extractor. It is admissible under the straightline notions of [BCS16] and the book. I did not search beyond the sources listed.

## 8. Status

| Result | Where | Status |
|---|---|---|
| The ladder, the level's steps, the lists | 0 | Read in leanVM's sources |
| The doom at the boundaries, (D1) to (D5) | 0 | Read off the pre- and postconditions of leanVM's specifications; the unfolding of the certificate's doom at each boundary not done |
| The extractor | 1 | Defined here as an algorithm; no program written |
| The erasure decoder by the locator | 1 | The product with the locator is [LCH14, Algorithm 2]; the division on a shifted coset is described here and not proved beyond the degree count; the coset transforms are CompPoly's |
| Lemmas U, S | 2.3 | Proved here |
| Lemma P | 2.3 | Proved here from (D5) and the definition of `BadChallenges` |
| Lemma B | 2.3 | Proved here from (D2) and lemmas U, S, P |
| Theorem E | 2.4 | Proved here from (D1) to (D5), lemma B, leanVM's bridge lemmas and `candidateExecution_of_extracted`, whose statements I read and whose proofs I did not |
| That the rebuilt words are the listed history's, for every commitment | 2.4 | Lean theorem for the first commitment; argued for the others |
| The density of R and that it is fixed before the challenges | 2.5 | Lean theorems of the repository |
| Lemma Q | 2.5 | Proved here, following leanVM's proof of its query rule |
| Q fixed before the challenges over complete words | 2.5 | Argued |
| The transcript of 2.6 | 2.6 | Described; that it has no present event is argued for the honest continuation, not proved |
| The prices of the new parts | 3 | Estimates from leanVM's proved constants and my operation counts |
| The prices of the present parts | 3 | leanVM's and the repository's formulas, evaluated |
| The decoder's budget at $2^{30}$ steps | 3 | From leanVM's `stepCap_le_maxMu`; that the node's budget can be stated so is not checked |
| The budget in the list's length | 3 | Estimate |
| The numbers | 4 | Computed from the formulas of salted-spec.md section 5 with the prices of section 3 |
| The ideal-model bound for the game with R and Q | 4 | Not derived |
| The dependence on the Johnson bound | 5 | By a search of the sources for the threshold and the decoder |
| The formalization plan | 6 | A plan; sizes not estimated |
| The literature | 7 | Each statement read at the cited page; no claim beyond the sources listed |

## Sources

- [WHIR] *WHIR: Reed–Solomon Proximity Testing with Super-Fast Verification.* [ePrint 2024/1586](https://eprint.iacr.org/2024/1586), version of November 21, 2024.
- [STIR] *STIR: Reed–Solomon Proximity Testing with Fewer Queries.* [ePrint 2024/390](https://eprint.iacr.org/2024/390).
- [PG20] *Proximity Gaps for Reed–Solomon Codes.* [ePrint 2020/654](https://eprint.iacr.org/2020/654).
- [FSFRI] *Fiat–Shamir Security of FRI and Related SNARKs.* [ePrint 2023/1071](https://eprint.iacr.org/2023/1071).
- [BCS16] *Interactive Oracle Proofs.* [ePrint 2016/116](https://eprint.iacr.org/2016/116).
- [Book] *Building Cryptographic Proofs from Hash Functions*, version of March 25, 2026, from [its repository](https://github.com/hash-based-snargs-book/hash-based-snargs-book); printed page numbers.
- [ARC] *Arc: Accumulation for Reed–Solomon Codes.* [ePrint 2024/1731](https://eprint.iacr.org/2024/1731).
- [BD21] *Brakedown: Linear-time and field-agnostic SNARKs for R1CS.* [ePrint 2021/1043](https://eprint.iacr.org/2021/1043).
- [BF23] *BaseFold: Efficient Field-Agnostic Polynomial Commitment Schemes from Foldable Codes.* [ePrint 2023/1705](https://eprint.iacr.org/2023/1705).
- [FB24] *Polylogarithmic Proofs for Multilinears over Binary Towers.* [ePrint 2024/504](https://eprint.iacr.org/2024/504).
- [LCH14] *Novel Polynomial Basis and Its Application to Reed–Solomon Erasure Codes.* FOCS 2014; read in the version [arXiv 1404.3458v2](https://arxiv.org/abs/1404.3458), at Algorithm 2 (pp. 6–7) and the Appendix (p. 9).

**Read in the sources of leanVM's formalization,** as definitions and statements: the WHIR parameters and the ladder; the extractor and its reference definitions; the candidates; the level code, lists, folds, the fold step, the fold rounds, the query positions, the query group and its escape, the out-of-domain separation, the glued claim, the levels with and without a next commitment, the tail, the opening's and the stacked opening's specifications; the calculus of specifications and its leaves; `doomed_of_not_extracted`; the halting run's step cap; the prices and budgets of the extractor and the guest decoder; the product in $K$ and the field's functions. **In ArkLib:** the exact line agreement bound. **In CompPoly:** the file lists and the definitions named in section 6. **In this repository:** the events, the statement about one proof and its proof, the bad challenges, the head of the density proof, the cost statements.

**Not checked.** The proofs of the Lean theorems named. That leanVM's certificate's doom, unfolded, is (D1) to (D4) on every reading; the repository's density proof suggests it and I did not trace it. The operation counts behind the estimates of section 3 beyond the table. Whether the node's decoder budget can be restated at $2^{30}$ steps without other changes.

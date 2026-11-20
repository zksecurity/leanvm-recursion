# Referee report on the erasure-decoding extractor

Research note, 2026-11-20. It is a referee report on [erasure-extractor.md](erasure-extractor.md): the model of leanVM's WHIR in its section 0, the extractor of section 1, theorem E with lemmas U, S, P and B, the event Q with lemma Q, the local game that the reduction of [salted-spec.md](salted-spec.md) would use, and the cost of section 3. It reads this repository at revision `d23f2d9` and leanVM's formalization at the pinned revision `8d96fc4`. Nothing here is checked by Lean, and no Lean was run. Section 8 says what was checked and what was not.

## Verdicts

1. **The model (section 0).** The ladder, the folds, the lists, the out-of-domain step and the query groups: correct, with four omissions that matter to a formalization (1.1). (D1), (D3) and (D5): correct, (D3) with one more conjunct. (D2) and (D4): wrong as stated. The certificate's doom after the table sumcheck is the conjunction of a condition on the stack's candidates that is frozen at the end of the table sumcheck and the local statement, and at the end of a query group it also contains the previous level's statement and the out-of-domain separation. So "doomed exactly when every member of the list violates the claim" fails in the direction from the list to doom. Section 1.2 gives the doom at every boundary and a transcript on which (D2) fails.
2. **The extractor (section 1).** Wrong at E2, with a repair. leanVM's Merkle inversion returns a leaf of zeros of full width at a column the list does not hold, so "the columns whose leaf has the level's width" are all columns, and the word of E2 is not the word of the listed history. With E2 as written there are transcripts, for suitable fold challenges, on which the extractor fails and none of the four events holds (2.1). The repair is an inversion that marks absent leaves. The rest is correct: the extractor is defined on every accepted transcript and every list, stopping in E3c is the right behaviour at a level with too few columns, running one candidate is right, and the erasure decoder is correct.
3. **Theorem E and the lemmas.** Lemmas U, S and P: correct. Lemma B: wrong. Its proof uses the false direction of (D2) at every level, and at level 0 its statement is false; section 3.2 has the transcript. Steps 1 and 3 of the proof use the false direction of (D4) and of (D3) on the wrong readings. Theorem E itself: I could not break it once E2 is repaired, and section 3.3 gives a proof that replaces lemma B by one lemma per level and uses the doom only in the forms that section 1.2 confirms. The hypothesis $A_i \ge 2^{\kappa_i} + 1$ holds at every level of all 60 admissible shapes (computed). The claim that the rebuilt words are the listed history's is false at unlisted columns, by item 2.
4. **The event Q and lemma Q.** Q is well defined. Lemma Q is correct and its bound is leanVM's `eQuery` and `eQueryFinal`, so at most $2^{-128}$ after the proof-of-work discount. The bad set is fixed before the group's challenges over complete words, by a shorter argument than the note's. The split between awareness and the hypothesis is consistent, and it makes the awareness assumption stronger than the present one (4.4). The transcript of section 2.6 has none of the present events and has Q, so Q is needed. One event is enough as far as I could test: section 4.6 lists the transcripts tried.
5. **The local game.** Stated in section 5. Its bound in the two-oracle model and in the ideal model with advice follows by the charging argument of salted-spec.md with the same constants, given lemma Q, one small lemma about readings on a larger list, and fact (Q) of that note.
6. **The cost.** The numbers of section 3 and the table of section 4 reproduce from leanVM's formulas. Two statements about sources are wrong or unsupported: the theorem `stepCap_le_maxMu`, on which the column "step cap $2^{30}$" rests, is named in a docstring of leanVM's formalization and is not a theorem there; and the replay of the verifier is priced by its hashing only. Neither changes a headline number by more than the note already allows.

## Errors found

- **(E-a) (D2) and (D4) are not what the certificate gives.** Sections 1.2 and 1.3.
- **(E-b) E2 computes zero leaves, not empty ones, at unlisted columns.** Section 2.1.
- **(E-c) Lemma B is false at level 0 and its proof is wrong at every level.** Section 3.2.
- **(E-d) Step 1 and step 3 of the proof of theorem E use readings on which the doom they need does not hold.** Section 3.2.
- **(E-e) Step 0 cites `extract_listed` for a statement it does not make.** Section 3.4.
- **(E-f) `stepCap_le_maxMu` is not a Lean theorem.** Section 6.2.
- **(E-g) Section 2.5 says the two Lean theorems on bad challenges "are used as they are".** For R on a larger list one more lemma is needed. Section 5.2.

None of these, after the repairs given, changes the statement of theorem E, the density of R or Q, or the numbers of section 4.

## 1. The model of leanVM's WHIR

### 1.1 The protocol

**Checked against the sources and found correct.** The stack sizes $16 \le \mu \le 30$ and rate exponents 1 to 4; the folds, 6 at level 0 and 4 after, until at most 5 variables remain; the rates $R_{i+1} = R_i + 3$; the table at $\mu = 30$, $R = 4$, with the query counts 57, 33, 23, 18, 15, 12; the fold $(1-s)\,O(2u) + s\,O(2u+1)$ on the low lane bit; the threshold $A_i = \lceil (\sqrt{\rho_-} + \eta_i)\,n_i \rceil$ with $\rho_- = (2^{\kappa_i}-1)/n_i$ and the list bound; the list on listed columns; the order commitment, out-of-domain point, answer, proof of work of 17 bits, positions, $\lambda$, opening; the glue with $\lambda^0$, $\lambda$ and $\lambda^{2+k}$, and $\lambda^{1+k}$ at the last level; the tail and the terminal check.

**Omissions.**

- The public-input phase is missing from the list of what is in front of the opening. It is one challenge between the table sumcheck and the Keccak reduction, and the frozen condition of 1.2 is its precondition.
- After the out-of-domain answer $y$ and after the query group the prover sends an intro polynomial of two scalars each. These are prover moves, so the query group ends before the second one and the next level starts after it. Section 1.2 needs both boundaries.
- At level 0 the lanes of a leaf are its words in reversed order. E3 has to index them so.
- In the listed history an unlisted column holds an empty leaf. In leanVM's computed committed word it holds a leaf of zeros. The note's section 0 says the first and its E2 uses the second (item 2).

### 1.2 The certificate's doom, unfolded

**How the calculus composes doom.** I read `Spec.bindD`, the leaves' dooms, `Spec.exPre`, `Spec.frame`, `Spec.dead` and `Spec.toCert`. Three facts follow from the definitions.

- For a sequence $p$ then $f$: strictly inside $p$ the doom is $p$'s; at a return of $p$ it is $p$'s there and the start doom of $f$; after the return it is $f$'s alone.
- The doom of a leaf after its event is its postcondition, whatever held before. So doom can begin to hold on a history on which it did not hold: a prover that sends a wrong round polynomial in the table sumcheck becomes doomed.
- The doom of `Spec.exPre` over a family of specifications is: some member's precondition holds at the start history, and that member's doom holds. The first conjunct is evaluated once, at the start history, and stays in the doom of every later history in its scope.

**The frozen condition.** leanVM's `restSpec` puts everything after the table sumcheck under one `Spec.exPre`: the public input, the Keccak reduction, ring switching, the batching challenge and the whole opening. Call $h_T$ the history at which the table sumcheck returns. Then for every boundary $h$ after $h_T$,

```math
D(h) \iff G(h_T) \wedge D_{\mathrm{loc}}(h),
```

where $G(h_T)$ says: there is a point of the table sumcheck at whose low coordinates the program's claims hold claims on the 25 Keccak output lanes; no candidate of the stack's word satisfies the program's claims so far, the public lines and the Keccak predicate at that point (`PubPre`); and the stack's commitment has its shape. $D_{\mathrm{loc}}$ is the doom of the phase the boundary is in. The repository's computed doom has this form (`restPubB` is `pubGuardB` at the start history and `pubPartB` after it), and `leanVmDoomDecides` is the Lean theorem that the computed doom is the certificate's on reachable histories. $G$ quantifies over all candidates and is true when there is none.

**The doom at the boundaries of the opening.** Below, $\mathrm{Viol}_i(O, c)$ is "every member of the list of $O$ on the listed columns of $W_i$ violates the claim $c$", and I leave out the conjuncts that are arithmetic of the verifier's state (lengths, the shape of the commitments, round polynomials that sum to the target). I did not prove for each of those that it holds on every reachable run; they are of the kind the note describes, and the formalization has to discharge them once.

| Boundary | Doom |
|---|---|
| After the stack's root | No candidate of $W_0$ satisfies the leanISA relation (`CommitDoom`), for the sizes of the announced layout. Both directions. |
| Start of level 0, after the first round polynomial | $G \wedge \mathrm{Viol}_0(W_0, \text{running claim})$, which is also "every candidate violates the batched claim" |
| In level $i$, after the round polynomial of round $j$ | $G \wedge \mathrm{Viol}_i(\mathrm{fold}_j(W_i), \text{running claim})$ |
| End of level $i$'s fold rounds, and after the commitment of $W_{i+1}$ | $G \wedge \mathrm{Viol}_i(c_i, (\Phi,\sigma))$ |
| After the out-of-domain point, the answer, its intro polynomial and the proof of work | $G \wedge \mathrm{Viol}_i(c_i, (\Phi,\sigma)) \wedge \mathrm{OodSep}(W_{i+1}, z)$ |
| End of the query group, and after its intro polynomial, which is the start of level $i+1$ | $G \wedge \mathrm{Viol}_i(c_i, (\Phi,\sigma)) \wedge \mathrm{OodSep}(W_{i+1}, z) \wedge \mathrm{Viol}_{i+1}(W_{i+1}, \text{glued claim})$ |
| After the first fold challenge of level $i+1$ | $G$ and the statement of level $i+1$ alone |
| Last level, end of the query group | $G \wedge \mathrm{Viol}_{r-1}(c_{r-1}, (\Phi,\sigma)) \wedge (G_r \text{ violates the glued claim})$ |
| In the tail | $G$ and "the folded residual violates the running claim" |
| At acceptance | Not doomed |

### 1.3 (D1) to (D5) against this

- **(D1): correct**, in both directions, with the candidates on listed columns at the level-0 threshold.
- **(D2): wrong as stated.** The direction "doomed, so every member violates" holds. The converse needs $G$. *A transcript on which it fails:* the prover commits the encoding of a valid stack, lists all of it, and is honest up to the start of level 0. Then $G$ is false, because the valid stack satisfies every claim of the front. In round 1 of level 0 it sends a round polynomial that is not the true one. After the next challenge the one list member violates the running claim, and the history is not doomed, at this boundary or at any later one.
- **(D3): correct with $G$ added.** After the commitment the doom is that of the end of the fold rounds, and after the point it has the separation as well.
- **(D4): wrong as stated.** At the end of the query group and at the start of the next level the doom also contains $\mathrm{Viol}_i(c_i, (\Phi,\sigma))$ and the separation. "Doomed, so every member of the next list violates the glued claim" holds; the converse needs the three other conjuncts. At the last level the same with $G_r$.
- **(D5): correct.** It is `Cert.read`, `grind`, `commit` and `final`, for reachable histories.

**What the proofs may use.** Doom implies the local statement, always. The local statement implies doom on a reading only if $G$ holds on that reading and, at the start of a level, the previous level's statement and the separation hold on it. The following lemma supplies $G$.

**Lemma G (proved here from (D1), (D5) and 1.2).** Let $\rho$ be a reachable reading of a prefix of the listed history that lists fewer than $A_0$ columns of $W_0$ and reaches a boundary after $h_T$. Then R holds or $G$ holds on $\rho$. *Proof.* $\rho$ has no candidate, so it is doomed after the root by (D1). No group before level 0's query group opens a column. Take the last boundary $b$ of $\rho$ that is after $h_T$ and before that query group, or the last boundary of $\rho$ if it ends earlier. If $\rho$ is not doomed at $b$, lemma P gives R. If it is doomed at $b$, then $G$ holds, because $b$ is in the scope of the frozen condition. $G$ depends on the prefix up to $h_T$ only. $\square$

A reading that keeps the columns of $W_0$ that level 0 opened lists $t_0 \le 226$ columns of it, and $A_0 \ge 2^{10} + 1$, so lemma G applies to it.

## 2. The extractor

### 2.1 E2: the words

**The failing step.** E2 rebuilds $W_i$ with `committedLeaves` and defines $\Lambda_i$ as the columns whose leaf has the level's width. leanVM's `leafOf` returns the leaf's words when the list holds a preimage of the right length, and `List.replicate w 0` otherwise; a missing inner node gives a subtree of such leaves. So every leaf has the width, $\Lambda_i$ is all columns, and an unlisted column reads as a column of zeros. The repository states the difference itself: the extractor's word and the history's word "differ only at the unlisted columns, zeros in the one and empty in the other" (`committedWord_getD_extract`).

**Why it matters here and not for the present extractor.** The present extractor list-decodes the zero-filled word and tries every stack it finds, so extra agreement at unlisted columns can only add candidates. The extractor of section 1 selects columns. At an unlisted column $v$ its fold is $c(v) = 0$, so $v \in S_i$ exactly when $e(v) = 0$. If $v$ is among the first $2^{\kappa_i}$ elements of $S_i$, step d interpolates the lanes through the value 0 at $x_v$, which is not the lanes' value there unless the true leaf is zero.

**A transcript with no event.** The prover is honest with a valid stack and lists every word completely, except that it leaves out of the list the leaf of column 0 of $W_0$, which is not opened. Suppose the fold challenges of level 0 are such that the fold of that leaf is zero, which a fraction of at most $6/|E|$ of them are when the leaf is not zero. There is no unlisted input in the run, no collision, no bad challenge on any reading (every reading sees honest codewords), and no unsupported member (the next level's message agrees with $c_0$ on all listed columns, at least $A_0$). The extractor of section 1 puts column 0 into $T$ with the value 0 and returns a wrong stack. So theorem E, for E2 as written, has no proof, and it is false if Keccak produces such challenges for some proof. The event is rare for uniform challenges, about $6\,n_i/|E|$ per level, and it is in none of the four sets.

**Repair.** E2 needs an inversion that returns an empty leaf where the preimage chain breaks: `subtreeLeaves` and `leafOf` with `[]` in place of the zeros, or a second array of flags. Then $\Lambda_i$ is the set of columns with a leaf of the level's width, and the rebuilt word is the history's by `committedWordC_eq` and the argument of `committedWord_getD_extract`. The price is that of `committedLeaves`. The theorem and the cost are otherwise unchanged. Everything below assumes this repair.

### 2.2 Well defined, and what it does with too few columns

With the repair the extractor is a total deterministic function of the program, the public input, the proof and the list. E1 either rejects or fixes the layout, the ladder, the roots, the fold challenges and the residual. E3c stops when $|S_i| < 2^{\kappa_i}$, and the interpolation of E3d is defined for any values on $2^{\kappa_i}$ distinct points. A level with fewer than $2^{\kappa_i}$ listed columns stops the extractor; by theorem E this is an event (Q over an incomplete word, unless another event holds), which is the intended reading of section 2.7.

**E1 need not check the openings.** The sponge does not absorb the Merkle openings, so the challenges are a function of the scalar stream. The replay can skip the opening checks; the theorem assumes acceptance.

### 2.3 "One candidate is run"

Correct. Under the hypotheses of theorem E and with no event, section 3.3 shows that $W_0$ agrees on all of $S_0$ with the encoding of one stack $q$ that satisfies the leanISA relation, so the interpolation on $T \subseteq S_0$ returns $q$, and leanVM's `candidateExecution_of_extracted` gives a valid execution from it at admissible sizes. I read that statement: it needs the sizes admissible and the relation at the instance of those sizes, and it concludes for the layout the verifier builds from them, which is the announced one on an accepted run.

### 2.4 The erasure decoder

**Correct.** With $Z(x) = \prod_{v \in D \setminus T}(x + x_v)$ of degree $n - 2^\kappa$ and $f$ of degree below $2^\kappa$, the product $h = fZ$ has degree below $n$, equals $y_v Z(x_v)$ on $T$ and 0 on $D \setminus T$, so it is the polynomial the inverse transform on $D$ returns. $Z$ has its roots in $D$, so the division on $x_n + D$ is defined; $x_n$ exists because $\kappa + R \le 28 < 64$. The values of $f$ on $2^\kappa$ points of a coset of the span of the first $\kappa$ basis elements determine its novel-basis coefficients by the inverse transform with that shift. For the quadratic locator: the vanishing polynomial of $D$ is linearized, so it is constant on a coset of $D$ and its formal derivative is a constant, and $Z(x_v) = V_D'(x_v) / \prod_{w \in T, w \ne v}(x_v + x_w)$ on $T$ and $Z = V_D / Z_T$ on the coset. Both formulas are right.

**The citation.** [LCH14, Algorithm 2] is on p. 6 of the arXiv version with its derivation on pp. 6–7: it forms $\hat F = F\,\Pi$ with $\Pi$ the locator of the erasures, transforms, takes the formal derivative and divides by $\Pi'$ at the erased positions, equations (37) and (38). So "the product is the first step, and the paper then recovers the erased symbols through the derivative" is accurate. The appendix, pp. 8–9, computes the values $\Pi'(j)$ and $\Pi(j)$ through discrete logarithms and two fast Walsh–Hadamard transforms, equations (44) to (49); the note cites p. 9 only. In that method the logarithm table is over the field of the code. Here the points lie in a field of $2^{64}$ elements, so it would need $2 n_i$ discrete logarithms there. The note does not price it and does not use it; I would drop the reference to it as an option.

## 3. Theorem E

### 3.1 Lemmas U, S and P

**Lemma U: correct.** Lane by lane, two polynomials of degree below $2^\kappa$.

**Lemma S: correct.** A member of the list on $\Lambda'$ agrees with $O$, and so with $V$, on $A \ge 2^\kappa$ columns of $\Lambda'$.

**Lemma P: correct.** I checked it against the definitions. `BadChallenges h h_e` asks for a reachable history that reads fewer columns than $h$, doomed, and not doomed after the events of $h_e$ past $h$, with no opening among them. A reading has the same events up to the words, the program follows the same path on it (`after_eq_of_readsFewer`), its words are partly shaped, and an opening before $a$ is answered when its columns stay listed. Prover moves keep doom on reachable histories, so a reading doomed at $a$ and not at $b$ is doomed at the start of some group and not at its end. The lemma does not use any description of the doom between $a$ and $b$.

### 3.2 Lemma B and steps 1 and 3

**The proof of lemma B.** Part (a) says: if the reading that lists $W_i$ only on $S'$ is not doomed before the round, some member of its list satisfies the claim. This is the converse of (D2). By 1.2 the reading can fail to be doomed because $G$ is false on it, or, at the first round of a level $i \ge 1$, because the previous level's statement fails on it. The note's reading keeps every other word as the listed history has it, so $G$ on the reading is $G$ on the listed history, which is false whenever the prover's stack is good. Part (c) has the same defect at levels $i \ge 1$.

**The statement at levels $i \ge 1$ holds, by another reading.** List $W_i$ on $S'$ and every earlier word only on its opened columns. Then lemma G gives $G$ or R, the earlier levels' lists are empty because $t_j < A_j$ at every level of every shape (computed; the least ratio $A_j / t_j$ is $40/30$), and the separation holds for a list of one member. On this reading doom before the round is the local statement, and the note's parts (a) to (c) go through.

**The statement at level 0 is false.** Take the transcript of 1.3: a valid stack $q^*$, $W_0$ its encoding, all listed, honest up to the start of level 0. In round $j' \ge 1$ the prover sends a round polynomial $h \ne h^*$ with the forced sum. For most challenges the member $U^* = $ the fold of the encoding now violates the claim. The prover continues with round polynomials for the claim it is left with. Suppose that at a later round $j \le 6$ the challenge is a root of the difference between the prover's polynomial and the true one of $U^*$, of which there are at most two. After round $j$ the fold of $U^*$ satisfies the claim, and the prover is honest from there. Apply lemma B at round $j$ with $U' = \mathrm{fold}(U^*)$ and $S' = \Lambda$. The only codeword that folds to $U'$ and is in the list before the round is $U^*$, and it violates the claim before the round, so the second alternative fails. For R at this round a reading must be doomed before and not after. A reading with at least $A_0$ columns of $W_0$ has the candidate $q^*$, so $G$ is false on it and it is never doomed. A reading with fewer has empty lists before and after. So R does not hold at this round, and lemma B fails. On this transcript the extractor succeeds, since every word is an honest codeword, so theorem E is not contradicted.

**The same defect in the commentary.** Section 2.6 says that for groups without openings `BadChallenges` is the per-member statement "a member that violated before does not satisfy after". At level 0 it is not, for a member whose stack satisfies the front's claims. The extractor does not need the statement there.

**Step 1.** "If $G_r$ violated the glued claim, the listed history would be doomed there by (D4)." By 1.2 that also needs $G$ and $\mathrm{Viol}_{r-1}(c_{r-1}, (\Phi,\sigma))$ on the listed history, and neither is given. *Repair:* use the reading that lists every word only on its opened columns. It is reachable, lemma G gives $G$ or R, and the list of $c_{r-1}$ is empty. So it is doomed at the end of the last query group if $G_r$ violates the glued claim, it is not doomed at acceptance, and lemma P gives R in the tail.

**Step 3.** The reading "that lists no column of $W_{i-1}$" is doomed before the out-of-domain point only if $G$ holds on it. *Repair:* also list $W_0$ only on its opened columns, or on none when $i - 1 = 0$, and every word between only on its opened columns. $W_i$ stays as the listed history has it. Then lemma G applies, the reading is doomed after the commitment of $W_i$, and not after the point when two members of the list of $W_i$ have one value at $z$.

**Steps 4 and 5: correct.** They use "a member satisfies the claim, so not doomed" at the start of level 0 and (D1) after the root, both of which hold.

### 3.3 A proof of theorem E

It replaces lemma B and step 2 by one lemma per level. Assume E2 repaired, $A_i \ge 2^{\kappa_i} + 1$ and $t_i < A_i$ at every level, and none of Unlisted, Collision, R, Q.

**Lemma L (a level backwards; proved here from 1.2, lemmas U, P and G).** Let $U$ be a codeword of level $i$ with one lane that satisfies the running claim at the end of level $i$'s fold rounds, and let $S$ be the set of listed columns where $U$ and $c_i$ agree, with $|S| \ge A_i$. Then R holds, or there is an interleaved codeword $V$ that agrees with $W_i$ on every lane at every column of $S$ and such that: for $i \ge 1$, $V$ satisfies the running claim at the start of level $i$; for $i = 0$, $V$ is the encoding of a stack that satisfies the leanISA relation.

*Proof.* Let $b$ be the boundary at the end of level $i$'s fold rounds, and $a$ the boundary at the start of level $i$ for $i \ge 1$, and after the stack's root for $i = 0$. No group between $a$ and $b$ opens a column. For a set $\rho \subseteq S$ with exactly $A_i$ columns let $\rho^*$ be the reading that lists $W_i$ on $\rho$ and every earlier word only on its opened columns. It is reachable. At $b$ it is not doomed: $U$ agrees with $c_i$ on $\rho$, so it is in the list on $\rho$, and it satisfies the claim. A member of the list of $W_i$ on $\rho$ agrees with $W_i$ on all of $\rho$, so by lemma U there is at most one.

For $i \ge 1$: by lemma G, R holds or $G$ holds on $\rho^*$. The list of $c_{i-1}$ on $\rho^*$ is empty, and the separation holds for a list of at most one member. So by 1.2, $\rho^*$ is doomed at $a$ unless the list of $W_i$ on $\rho$ has a member $V_\rho$ that satisfies the claim at the start of level $i$. If it is doomed at $a$, lemma P gives R.

For $i = 0$: by (D1), $\rho^*$ is doomed at $a$ unless a candidate $q_\rho$ of $W_0$ on $\rho$ satisfies the relation. If it is doomed, lemma P gives R. Put $V_\rho = \mathrm{Enc}(q_\rho)$.

So without R every such $\rho$ has its $V_\rho$, equal to $W_i$ on $\rho$. Two sets $\rho, \rho'$ that share $A_i - 1 \ge 2^{\kappa_i}$ columns have $V_\rho = V_{\rho'}$ by lemma U, since both equal $W_i$ on the shared columns. Any two subsets of $S$ of size $A_i$ are joined by a chain of such exchanges. So all $V_\rho$ are one $V$, and $V = W_i$ on the union of the $\rho$, which is $S$. $\square$

**Proof of theorem E.**

- *The residual.* By step 1 as repaired in 3.2, $G_r$ satisfies the glued claim. Without Q it is supported: it satisfies the running claim at the end of the last level's fold rounds and $\mathrm{Enc}(G_r)$ agrees with $c_{r-1}$ on at least $A_{r-1}$ listed columns.
- *A level.* Suppose the message $G$ the extractor holds at level $i$ satisfies the running claim at the end of level $i$'s fold rounds and $U = \mathrm{Enc}(G)$ agrees with $c_i$ on at least $A_i$ listed columns. The set $S_i$ of E3c is that set of columns. Lemma L gives $V_i$ equal to $W_i$ on $S_i$. So the interpolation of E3d on $T \subseteq S_i$ returns the messages of the lanes of $V_i$, and the extractor's next message is the message of $V_i$.
- *A query group.* For $i \ge 1$, $V_i$ is in the list of $W_i$ and satisfies the claim at the start of level $i$, which is the glued claim after the query group of level $i-1$ (`levelPre_next`). By step 3 as repaired, the list of $W_i$ is separated at $z$. Without Q, $V_i$ is supported, which is the hypothesis of the previous bullet at level $i-1$.
- *The stack.* At level 0 lemma L gives $V_0 = \mathrm{Enc}(q)$ with $q$ satisfying the relation, so the extractor's stack is $q$ and E4 returns a valid execution. $\square$

**What this proof needs of leanVM's doom.** Only: (D1) in both directions; "doomed implies the local statement" at the end of a level's fold rounds, after the out-of-domain point, and at acceptance; "the local statements imply doom" at the start of a level, after the commitment of the next word, and at the end of the last query group, each on readings where lemma G applies. It does not look inside the fold rounds, it does not use the fold rule or the count of exceptional fold challenges, and it has no separate argument for a column where the fold agrees and the word does not: such a column is in some $\rho$, whose reading has an empty list at the start of the level.

**What I checked of it.** The doom at $a$ and $b$ against 1.2 for levels with and without a next one; that the readings keep every opened column and so are reachable; that the glued claim on a reading is the listed history's, because the opened rows are kept; the chain argument, including the case $|S| = A_i$ of a single $\rho$; and the transcripts of 4.6. I did not check the arithmetic conjuncts of 1.2 one by one.

### 3.4 The hypothesis on the thresholds, and step 0

**$A_i \ge 2^{\kappa_i} + 1$.** The note's argument is right: $A_i > \sqrt{(2^{\kappa_i}-1)\,n_i}$, with $n_0 \ge 2 \cdot 2^{\kappa_0}$ and $\kappa_0 \ge 10$, and $n_i \ge 16 \cdot 2^{\kappa_i}$ later. I also computed $A_i$ from leanVM's table of slacks for every level of the 60 admissible shapes: the least value of $A_i - 2^{\kappa_i} - 1$ is 35, at $\mu = 16$, $R = 1$, level 2. The repaired proof also needs $t_i < A_i$, which holds at every level by the same computation.

**Step 0.** `extract_listed` says that a root whose accepted openings all climb through listed inputs commits to the same word under the full answers and under the listed ones. It is not the statement that the extractor's computed word is the listed history's. That statement is `committedWordC_eq`, which holds under any root, height and width, together with the zero-or-empty relation of 2.1; with E2 repaired it is what step 0 needs.

## 4. The event Q and lemma Q

### 4.1 Q is well defined

The running claim at the end of level $i$'s fold rounds, the folded word $c_i$ on the listed columns of $W_i$, the list of $W_{i+1}$ on its listed columns, the point $z$ and the glued claim after the group are all functions of the listed history up to the end of the group. "Supported" is a property of a member and that history. At the last level the residual takes the member's place. So Q is a property of the listed history, like the present events.

### 4.2 Lemma Q

**Correct.** I checked it against leanVM's `card_glue_bad_le`, `exists_agreeSet`, `card_lambda_bad_le`, `retExp_queryFrag_le` and `escRet_queryFrag_le`. For fixed positions the glued claim of a member is a polynomial identity in $\lambda$ of degree $t_i + 1$ whose coefficients are the discrepancies. At most one member has the out-of-domain value $y$, and $y$ is fixed before the group. If that member is unsupported and satisfies the running claim, its agreement set $T$ with $c_i$ on listed columns has fewer than $A_i$ elements; if not all positions fall in $T$, every unsupported member has a nonzero coefficient, because a listed position outside $T$ gives one and an unlisted position is not opened. That gives $((A_i - 1)/n_i)^{t_i} + (t_i + 1)\,L_{i+1}/|E|$, and the last level's bound in the same way. The positions are independent and uniform by `retExp_sampleQueries_le`.

**The bound.** The two expressions are `eQuery` and `eQueryFinal`. The proof of work of 17 bits precedes the query group at every level, and `deployed_spec_hyps` bounds the discounted expressions by $2^{-128}$ at every admissible shape. So the density of Q is that of leanVM's query rule.

**The remark after the lemma** is right: leanVM's `exists_agreeSet` uses "every member of the list of $c_i$ violates the claim" only to conclude that the one member with the right out-of-domain value, if it satisfies the running claim, agrees with $c_i$ on fewer than $A_i$ listed columns, which is "unsupported".

### 4.3 Fixed before the challenges

**Correct, and simpler than argued.** The repository's `CompleteAt` asks that every word committed before the boundary is complete, and at the boundary of level $i$'s query group these are $W_0, \dots, W_{i+1}$. On a larger list without a collision a complete word is the same word. So the lists, $c_i$, the claims and "supported" are the same, and Q on the smaller list is Q on the larger with nothing left over. The note's exception, "unless the out-of-domain values do not separate the larger list", arises only if completeness is asked of the opened word alone; then its argument through step 3, with the reading of 3.2, covers it.

### 4.4 The split between awareness and the hypothesis

**Consistent, with one consequence to state.** Q over complete words goes to the hypothesis, and Q with some committed word incomplete goes to awareness, as the present escape at a column query does. A present escape at a query group is Q: by 1.2 the doom before the group gives $\mathrm{Viol}_i(c_i,(\Phi,\sigma))$ and the separation, and leaving doom gives a member that satisfies the glued claim, which is then unsupported. A present escape at a group without openings is R with the history as its own reading. So the present events are among the new ones, as section 2.1 says. The converse fails: the transcript of section 2.6 over a word that the list holds in part breaks the new awareness and not the present one. So the awareness assumption becomes stronger. What it now asks is that the list hold at least $A_i$ columns of every committed word that agree with what the later rounds determine, which is the content of the note's section 2.7.

### 4.5 The transcript of section 2.6

**Correct.** The stack is valid and the front is honest, so $G$ is false and the listed history is not doomed at any boundary after the table sumcheck; before it the dooms are statements that no candidate satisfies a claim, which the valid stack contradicts on an honest prefix (I did not unfold the dooms of the bus and the table sumcheck for this). So there is no present escape. R does not hold either: on every reading the committed words are codewords and the prover's sumcheck messages are those of the one member, so a reading whose list holds the member is never doomed in the fold rounds, and a reading whose list is empty leaves doom only at a query group. The extractor follows $V'$, finds fewer than $2^{\kappa_i}$ columns of agreement at level $i$ and stops. $V'$ is unsupported and satisfies the glued claim, so Q holds.

### 4.6 Is one event enough

I tried to construct an accepted transcript on which the repaired extractor fails and none of Unlisted, Collision, R, Q holds, and found none. The candidates:

- *A valid stack, a wrong round polynomial in level 0, and a later challenge that restores the claim.* No event. The extractor succeeds, because every word is an honest codeword. This is the transcript that refutes lemma B.
- *$W_0$ close to two codewords, the front run for the first, the opening switched to the second in the fold rounds.* The reading that lists $W_0$ where it agrees with the second has that stack as its only candidate. Either the stack satisfies the relation, and the extractor returns it, or the reading is doomed after the root and not at the end of the fold rounds: R.
- *A column where the fold of $W_i$ agrees with the codeword and a lane of $W_i$ does not.* A set $\rho$ with that column has an empty list at the start of the level and a member at the end: R, by lemma L.
- *A word $W_{i+1}$ that is not the fold of $W_i$'s codeword.* Q at level $i$, or the member is supported and the extractor follows it.
- *Two members of the list of $W_i$ with one value at $z$.* R at the out-of-domain point.
- *A residual that violates the glued claim.* R in the tail.
- *A prover that lists only the columns it opens.* Q at the last level over an incomplete word.
- *An honest prover that lists at least $A_i$ honest columns of every word.* No event, and the repaired extractor succeeds. With E2 as written this is the transcript of 2.1.

## 5. The local game with R and Q

### 5.1 The game

**ZT-P′.** Output a list $L$ of byte strings and pairs of a public input of eight lanes and a proof of the guest. Win if $L$ with the IV input has no collision under $H^*$ and for some pair the verifier with IV $\sigma$ accepts and, on the history read through $L$, one of the following holds.

- **R.** There are a boundary $h$ and a group end $h_e$ with `BadChallenges` at $(h, h_e)$: the group opens no column, and a reachable history that reads fewer columns than $h$ is doomed and is not doomed after the same challenges.
- **Q over complete words.** $h$ is the boundary of a query group, every word committed before $h$ is complete on $L$, the list of the next word is separated at $z$, and at the group's end an unsupported member of it satisfies the glued claim; at the last level, the residual is unsupported and satisfies the glued claim.

**The density $\delta_P'$.** The supremum, over public inputs and reachable boundaries $h$, of $2^{-\min(g,64)}$ times the probability over the group's uniform challenges that its end is bad: the group opens no column and the challenges are bad on $h$, or it opens columns and the condition of Q holds from $h$ to the end. The first kind has probability at most $2^{-128}$ after the discount by `badChallengesDensity`, a Lean theorem. The second has at most $2^{-128}$ by lemma Q and `deployed_spec_hyps`. With fact (Q) of salted-spec.md, that a boundary's group either always or never opens a column, $\delta_P' \le 2^{-128}$; without it, $2^{-127}$.

### 5.2 The bounds

**In the two-oracle model: at most $e\,\delta_P' + 7e^2 \cdot 2^{-256}$, by the argument of salted-spec.md section 4.6 for ZT-P.** Let $L'$ be the set of hash payloads queried in the game; off the event $\mathsf{Col}$ it has no collision and contains $L$.

- *Case A, R on $L$.* The history read on $L$ reads fewer columns than the history read on $L'$ (`listedHistory_readsFewer`, a Lean lemma). The reading that witnesses `BadChallenges` on $L$ then reads fewer columns than the boundary of the larger history, by transitivity of the relation, and it is the same reading with the same challenges. So `BadChallenges` holds at the corresponding boundary on $L'$, which is a reachable boundary. The repository's `escapeInBadChallenges` is this statement for an escape of the listed history itself; for a reading it has to be stated again, with transitivity as the one new step. This is the lemma that the note's "used as they are" leaves out.
- *Case B, Q over complete words.* By 4.3 it is Q at the same boundary on $L'$.
- *The anchor call, the boundary fixed at it, the reader.* Unchanged. The reader reconstructs the boundary on $L'$ from the log before the anchor call and outputs 1 when the group's end is bad in the sense of 5.1; its measure is at most $\delta_P'$. The reader is a mathematical procedure, and deciding R ranges over all readings; lemma 4 of that note does not ask for a running time.

**In the ideal model with advice.** Theorem I of salted-spec.md applies with the same steps: $U_P(S, e) = 2e\,\delta_P' + 14\,e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508} + \alpha_S(S, e)$. The constants are those of the present game.

**What else changes in the reduction.**

- Theorem R of that note takes theorem E in place of the present statement about one proof: Unlisted and Q with an incomplete word are the awareness break; R and Q over complete words win ZT-P′.
- Awareness as a theorem of the ideal model was a sketch there for the present events. For the new awareness it needs Q over a partly listed word to be rare when the list is the query log; lemma Q gives that for a history fixed before the positions, and the step from the log at that time to the final log is as open as before. Neither note derives it.
- The composed player's permutation calls grow by the replay at every node, at most 12674 calls each, $2^{21.7}$ at depth 2. This does not move the ideal numbers.

## 6. The cost

### 6.1 What reproduces

I evaluated leanVM's and the repository's formulas.

| Quantity | The note | Computed |
|---|---|---|
| Decoder budget at $2^{35}$ steps and at $2^{30}$ | 56.35, 53.4 | 56.35, 53.42 |
| Budget term for the index and the leaves at $N = 2^{20}$, $2^{30}$, $2^{38}$ | 54.05, 56.1, 63.7 | 54.05, 56.09, 63.72 |
| One candidate's run with the tables, at $2^{35}$ and $2^{30}$ steps | 53.6, 48.6 | 53.59, 48.61 |
| Statement digest and memory copy | 48.5 | 48.49 |
| Listed evaluations for $2^{20}$ inputs; one replay's hashing | 41.6, 32.0 | 41.57, 31.98 |
| `committedLeavesPrice` for six trees | 46.8 | 46.77 |
| Encode at level 0; lanes at levels 0 and 1 | 42.6, 48.3, 46.8 | 42.60, 48.28, 46.77 |
| A node, product-tree locator, budgets as they are and step cap $2^{30}$ | 56.8, 54.9 | 56.80, 54.87 |
| A node, quadratic locator | 57.0, 55.6 | 57.02, 55.58 |
| The table of section 4, all four depths and all columns | | agree to the precision printed |

All values are $\log_2$. The constants 345, 27 and 2823 are leanVM's (`fastPathPrice`, `Rule.kMulCall`, `invK_cost`), and the budget term is the second summand of `leanVmKnowledgeExtractorBudget` as the note writes it. The quadratic locator at level 0 is $2 \cdot 4^{24}$ products, $2^{53.75}$ at 27 each; the note's $2^{54.2}$ allows about 37 a product. For the product tree at level 0 I get about $2^{47.7}$ from $3\,n\log^2 n$ transform steps at 345 each, within a factor of about two of the note's $2^{48.8}$. These are estimates of programs that are not written, as the note says.

### 6.2 What does not hold as stated

- **`stepCap_le_maxMu` (E-f).** The note says leanVM proves that the step cap is at most the stack's size, $2^{30}$ at admissible sizes, by this theorem. In leanVM's formalization the names `stepCap_le_stack` and `stepCap_le_maxMu` occur only in the module docstring of `Protocol/Extraction/Halting.lean`. The file proves the ingredients (`capCol`, eight committed columns in distinct tables, and `sum_kappa_capCol`, that their heights sum to the step cap) and no inequality between the step cap and the stack. The bound is plausible, since each of the eight tables owns a column of the stack, but the column "step cap $2^{30}$" of both tables rests on a statement that is not proved in the sources. What is proved is `stepCapLite_le`, $2^{35}$, which the repository's `decoderBudget_le` uses.
- **The replay.** $2^{32.0}$ is the price of 12674 permutation calls. The verifier's own arithmetic is not priced: the sumchecks, the weights, and the evaluation of the bytecode's extension over $2^{23}$ words. It is below the node's total by many bits under any reasonable estimate, and the note names the replay as the largest new item of the cost side, but the line "The replay E1 is one run of the verifier, $2^{32.0}$" reads as a price and is a lower estimate.
- **The index and the leaves.** The $2^{54.05}$ is leanVM's budget term, proved for its extractor's index and one tree of at most $2^{30}$ leaves. Using it for six trees with fewer than $2^{29}$ leaves in all is an estimate, which the note says; the six trees have leaves of 64 and of 48 words.

### 6.3 The decoder's budget

The ratio between the budget at $2^{35}$ and at $2^{30}$ steps is $2^{2.92}$, as stated. With (E-f) the status is: the budget can be lowered to $2^{53.4}$ once the bound on the step cap is a theorem and the repository's `decoderBudget_le` is restated with it. The second looseness, the budget against what the compiled decoder spends, I did not check either.

### 6.4 The per-node total

With budgets as they are a node is $2^{56.8}$, of which the decoder's budget is $2^{56.35}$; this stands. So the extractor's part of the reduction's budget at depth 2 is $2^{64.9}$, and the bounds $2^{-62.1}$ and $2^{-61.5}$ of the note's answer 4 stand. The figures at step cap $2^{30}$, $2^{-64.0}$ and $2^{-62.4}$, are conditional on (E-f). I did not reproduce the estimate $2^{49.1}$ for the budget in the list's length.

## 7. For the formalization

- **E2** needs the inversion that marks absent leaves, with its price.
- **Theorem E** is better proved by lemma L than by lemma B: one application of lemma P per level, no induction over fold rounds, and no use of the fold rule.
- **The doom on readings** is needed at four kinds of boundary, in the forms of 1.2, with lemma G for the frozen condition. The repository's computed doom and `leanVmDoomDecides` already give the certificate's doom on every reachable history, readings included, so the statements of 1.2 can be read off the computed doom.
- **R on a larger list** needs transitivity of the reading relation and `listedHistory_readsFewer`.
- **The bound on the step cap** has to be proved before the decoder's budget is lowered.

## 8. What was checked

| Item | How |
|---|---|
| The ladder, the query table, the thresholds | Read in leanVM's statement and parameter files; $A_i$ and $t_i$ computed for all 60 shapes |
| The calculus of dooms | Read: `Spec`, `bindD`, the leaves, `exPre`, `frame`, `dead`, `toCert` |
| The doom of the opening | Read: `FoldInv`, `FoldMid`, `AfterFold`, `MidC`, `OodC`, `GlueC`, `GlueFinC`, `TailInv`, the level, tail and opening specifications, and their composition |
| The frozen condition | Read in `restSpec`, `pubPartAt`, `PubPre`, `tablePost_pubPre`, and in the repository's `restPubB` |
| The dooms of the bus, the table sumcheck, the Keccak reduction and ring switching | Not unfolded; used only through (D1), (D5) and lemma P |
| The arithmetic conjuncts of the dooms | Not traced one by one |
| `committedLeaves`, `leafOf`, `committedWordC_eq`, the history's `extract` | Read |
| Lemma Q | Checked against leanVM's five lemmas named in 4.2 |
| The repaired proof of theorem E | Proved here on paper from 1.2 |
| The charging argument for ZT-P′ | Followed against salted-spec.md sections 4.4 to 4.6; the Lean theorems it rests on were read as statements |
| The cost | Formulas evaluated; operation counts of the new parts estimated independently for the encode, the lanes and both locators |
| [LCH14] | Read at Algorithm 2 and the appendix |
| [WHIR], [STIR] | Read at the statements the note's sections 5 and 7 cite for mutual correlated agreement and the conjectures: [WHIR, Definition 4.9, Lemma 4.10 and Corollary 4.11, p. 23; Conjecture 4.12 and Lemma 4.13, p. 25; Theorem 4.20, p. 28; Theorem 5.2, p. 34; Theorem 7.5, p. 59; Lemma 7.6, p. 60] and [STIR, Conjecture 5.6, p. 28; Theorem 7.1, p. 35; Lemma 7.3, p. 38]. The numbers and pages are as cited, and Definition 4.9, Lemma 4.10, Corollary 4.11, Conjecture 4.12 and Conjecture 5.6 say what the note says they say. I did not read the proofs or the extractors on the pages after. |
| The other sources of the note's section 7 | Not checked; they are outside the six items |

## Sources

- [LCH14] *Novel Polynomial Basis and Its Application to Reed–Solomon Erasure Codes.* [arXiv 1404.3458v2](https://arxiv.org/abs/1404.3458); pages of that version.
- [WHIR] *WHIR: Reed–Solomon Proximity Testing with Super-Fast Verification.* [ePrint 2024/1586](https://eprint.iacr.org/2024/1586); printed pages.
- [STIR] *STIR: Reed–Solomon Proximity Testing with Fewer Queries.* [ePrint 2024/390](https://eprint.iacr.org/2024/390); printed pages.

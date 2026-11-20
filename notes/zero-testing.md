# Which assumption on Keccak gives leanVM's recursion a number

Research note, 2026-11-18. The question, raised in an internal review: the main theorem of `leanvm-recursion` bounds the failure probability by game advantages, and the step "these are small for Keccak" is prose. Is there an assumption that (a) is believed for Keccak, (b) is not false in general, and (c) yields a number, with leanVM's error analysis used inside the proof?

## Result in short

1. The assumption the review asks for exists in the literature for group-based SNARKs, under the name *zero-testing* (ZT). It has the same feature the review objected to: it names the protocol's test. Nothing exists for Merkle commitments or for the list-decoding regime. Our witness game is that missing case, without the packaging.
2. Two limits hold for any answer. A fixed hash without a salt admits no true implication "assumption ⟹ every adversary succeeds with probability at most ε". And the assumption cannot be about Keccak alone: it has to name the test, or a class of tests.
3. My proposal of 2026-11-13, "bad sets are low-degree in the committed data", is false for leanVM. The property that does hold is locality: every test reads committed data, and reads Keccak only as twelve-round segments applied to committed rows.
4. A formulation that meets (a)–(c): *Keccak is κ-ideal for zero-testing at the opening, for leanVM's tests, with a salt*. It gives the ideal-model bound with running time in place of the query count, times κ. Section 4.
5. Open: whether the tests can be replaced by a class defined without leanVM ("local tests"). Section 5.

## 1. Two limits

**No number without a salt.** leanVM with Keccak is a fixed verifier. Unless it is perfectly sound, which nobody expects at error $2^{-128}$, some accepted proof of a false statement exists as a byte string. The adversary that has it written into its code succeeds with probability 1 in no time. So "for every adversary of running time $t$, the failure probability is at most ε" is false, and any hypothesis implying it is false too. The same holds for collision resistance of a fixed hash. There are three known ways out. (R) Rogaway's: state a reduction, and leave the advantage of the reduced adversary on the right; this is what the theorem does now. (S) A salt: a uniformly random public string that enters the transcript and is chosen after the adversary is fixed. Then "every program of size $s$ and cost $t$ wins with probability at most ε" can be true, as for a keyed hash. (D) Bound the adversary's description length; the bound loses a factor $2^{\text{length}}$ and is useless here. Fuchsbauer–Sefranek define ZT for an unkeyed hash and remark that Plonk's setup string "implicitly keys" it; leanVM is transparent and has no such string. A salt need not be a protocol change: the root statement is hashed into the transcript's seed, so a theorem about statements that contain a fresh random value (a message, a public key) is salted.

**The assumption names the test.** "Keccak avoids every sparse set" is false (the graph of Keccak). The known attacks (KRS25, Fen26) are instances in real protocols. Restricting to sets "that do not depend on the hash" is not a mathematical condition for a fixed hash. So every usable formulation fixes the function that maps the prover's data to the bad set, or a class of such functions given by structure or complexity.

## 2. Prior notion: zero-testing

Lee–Seo (ePrint 2024/232, Def. 10) and Fuchsbauer–Sefranek, "Plonk without random oracles" (ePrint 2026/200, Def. 11). Fix a commitment scheme $\mathsf{Com}$ and a function $D$ from messages to polynomials of degree at most $d$. The pair $(H, \mathsf{Com})$ has the ZT property for $D$ if it is hard to find $m$ with $f := D(m) \not\equiv 0$ and $f(H(\mathsf{Com}(m))) = 0$.

- It is correlation intractability for $R = \{(m, y) : D(m) \not\equiv 0 \wedge D(m)(y) = 0\}$ with the hash applied to the commitment. Lee–Seo: the relation "is determined by the pre-image of the input mapping, not merely the input itself", hence not efficiently searchable from the hash input, and "the instantiability of GZT in the standard model remains an open question".
- $D$ is protocol-specific: for Plonk it is built from the verification equations ($D_{\mathrm{ks}}$), and the authors prove that ZT for it is *necessary* for knowledge soundness. So "it sounds like assuming soundness" applies there too; they present it as minimality.
- Remark 5 of FS26: "the functions $D_\lambda$ should be independent of the hash functions $H_\lambda$ … if $D_\lambda$ can invoke $H_\lambda$, this can lead to trivial counterexamples". The condition is informal.
- Evidence they give: binding ⇒ ZT in the ROM for every $D$ (forking, Theorem 3); for KZG in the generic group model, a mild property of $H$ implied by collision resistance ⇒ ZT (Theorem 4). The second kind of evidence has no analogue for Merkle trees that I can see: it idealizes the commitment and keeps the hash concrete, and in leanVM both are Keccak and both are computed by the proved program.
- The definitions are asymptotic, for PPT adversaries, with no treatment of non-uniformity; Theorem 3 of FS26 (ROM) is quantitative.

Related, further away: CI for efficiently searchable relations (CCH+19, Peikert–Shiehian) needs the hash to be more complex than the relation, which fails here (bad sets need the whole word and list decoding). Holmgren–Lombardi–Rothblum (ePrint 2021/286) treat product relations $S_1 \times \dots \times S_t$, which is the shape of a query round. Arnon–Yogev (2025/329) change the transform and work in a relativized oracle model; they state that GKR is outside it. Nothing found: ZT or CI for Merkle openings; any non-ROM statement in the list-decoding regime; a keyless or advice-bounded CI definition.

## 3. leanVM's bad sets, from the formalization

Read from `formal/` at `zks/recursion` (agent report in the session; items marked there as read from docstrings only are not repeated here as facts).

Every challenge is an element of $E = \mathrm{GF}(2^{192})$. Doom at a boundary says: every candidate violates the accumulated claims. Candidates are the messages whose encoding agrees with the listed word on at least the Johnson threshold of columns; at WHIR levels, members of the list of the current folded word. A group's bad set is the set of challenge tuples after which some candidate survives. There are three kinds.

| Kind | Bad set for one candidate | Union over | Density from |
|---|---|---|---|
| Root | zeros of a nonzero polynomial in the challenge(s), fixed by the candidate, the prover's scalars and earlier challenges | candidates ($\le 2^{12}$ at level 0), pairs of them at the out-of-domain point | Schwartz–Zippel times the Johnson list bound |
| Fold | fold challenges $s$ for which the list of the folded word is not the fold of the list. For a fixed agreement set $S$ this is one linear equation in $s$ with coefficients linear in the word | agreement sets | mutual correlated agreement |
| Index | sampled positions that all fall in an agreement set of size below the threshold | (the one surviving list member) | counting, with 17 bits of proof of work credited |

Root covers the bus fingerprint, the product-tree and table sumchecks, the public-input check, the Keccak reduction, ring switching, opening batching, the first clause of a fold step, and the combiner after a query. The guest's batching (our bCI game) is also Root, with data hashed in the clear: plain ZT.

Facts that matter for the assumption:

- **Not low degree.** The coefficients of the Root polynomials, as functions of the candidate's cells, include products over all rows (degree about $2^{31}$), bit slices (linear over $\mathbb{F}_2$, degree $2^{63}$ over $K$), and twelve rounds of Keccak-f applied to committed cells. leanVM's proofs use only that the coefficients are fixed before the challenge.
- **Where Keccak occurs.** No doom or bad-set definition takes a hash or permutation parameter. Keccak enters only as `keccakSegment`, twelve rounds as a fixed function on a row's committed input state or committed middle state. No test evaluates a full permutation on uncommitted data, a Merkle node, or the sponge.
- **Order.** Each root is absorbed before every later challenge (`verifier_root_absorbed_before_challenge`), and the events read Keccak only where the verifier does (the `_congr` lemmas).

So a test that "knows" its own challenge would need the committed data to contain the sponge state that absorbs that data's own Merkle root: a hash cycle. For an ideal permutation that is a $2^{-256}$-type event per attempt, worse than grinding the challenge.

## 4. Proposed assumption

**Tests.** A test $T$ maps an *opened* transcript prefix (context, committed words in full, scalars, earlier challenges) to a set of challenge tuples, and comes with a proved density bound $\delta_T$: at every input, the bad set has measure at most $\delta_T$, after the credit for proof of work. leanVM's certificate is such an object and `leanVmCert_bound` is its density theorem ($2^{-128}$).

**Game** $\mathsf{ZT}_T$ (zero-testing at the opening). A salt $\rho$ is drawn uniformly from 256-bit strings. The adversary, a program of the cost machine of size at most $s$ and cost at most $t$, gets $\rho$ and outputs opened prefixes whose context contains $\rho$. The challenges are computed by the real sponge from the Merkle roots of the opened words. It wins if at some prefix the challenge group lies in $T$'s bad set.

**Assumption** $\mathsf{Ideal}(T; \kappa, s, t)$: every such program wins with probability at most $\kappa \cdot (t / t_K) \cdot \delta_T$, where $t_K$ is the cost of one Keccak-f. For a random permutation this holds with $\kappa = 1$ and the query count in place of $t/t_K$, up to the collision terms; that is leanVM's `romSound`, which is already generic in the certificate.

**Theorem shape.** For every program $A$ of size $s$ and cost $t$, with $B$ the reduced adversary (runs $A$, inverts the Merkle trees through the list, outputs the nodes' opened transcripts): $\Pr[\text{root accepted} \wedge \neg\mathsf{Held}_d] \le \mathsf{Adv}^{\mathrm{aware}}_A + \mathsf{Adv}^{\mathrm{coll}}_A + \kappa \cdot (t_B/t_K) \cdot (2^{-128} + \delta_{\mathrm{batch}})$. The proof needs the density theorems, so leanVM's error analysis is inside it. The collision term can be given a number the same way. Awareness stays a knowledge assumption.

**Why not false in general.** The general heuristic "replace the oracle by Keccak" is refuted by tests that compute the hash of their own prefix. The assumption is made only for tests with three properties, each a theorem about leanVM's test: sparse with a proved density; a function of committed data and of what was absorbed earlier; reading Keccak only on bounded windows of committed data. KRS25 violates the third (an uncommitted circuit deep enough to compute the commitment and the hash; their countermeasure is the same condition). Fen26 violates the second (the verdict depends on a statement generated by an uncommitted program run). I have not checked how the contrived protocol of BBHMR19 fails them.

**Why believed for Keccak.** Known ways to win are grinding, which the bound charges, and self-prediction, which needs a hash cycle. It is also what a single leanVM proof needs with Keccak, recursion or not. It is not implied by collision resistance or by any standard assumption, and no cryptanalysis of ZT for a concrete hash exists.

**Difference from the current statement.** Now: advantage in a game about leanVM's doom, density never used, smallness in prose. Proposed: a Lean hypothesis with a number, false-in-general excluded by proved structure, density used, and the result reads as "zero-testing for Merkle commitments in the list-decoding regime, and recursion from it", which places it next to FS26 and LS24.

## 5. A class instead of leanVM's test

Worked out 2026-11-18, first by me, then independently and much further by `gpt-6.2-astra` (report: [astra-diagonalization-boundary.md](astra-diagonalization-boundary.md)). Where the two differed, Astra's version is the one below; its report has the proofs. I followed the proofs of its Propositions 2, 2d and Lemma 3 line by line and the proof idea of Theorem 4; none is machine-checked.

**5.1 Ideal model with self-reference.** Random oracle, used for Merkle trees and challenges, and a sparse relation that may query the same oracle. At the first query of a challenge entry, with the opened prefix determined by the past, the probability of a hit *without the relation's evaluation reading that entry* is at most $\delta$ (Astra's Lemma 3; my "insensitive at the own challenge point" is the same condition). The condition is sufficient and not necessary: the exact hit probability is the diagonal average $2^{-b}\sum_v \mathbf{1}\{\pi(v)\in B_v\}$, and $B_v=\{\alpha v\}$ is sensitive everywhere with hit probability $1/|Y|$. The graph of the challenge map has diagonal average one.

A checkable sufficient discipline (Astra's Theorem 4, tagged forward oracle split into two callable pieces $F$, $G$ with digests $G(F(x))$, explicit root fields in challenge addresses): a procedure anchored at a tree node of level $a$ in a tree of height $h$ may make oracle calls in at most $2(h-a)+3$ adaptive batches. Then the hit probability is at most $Q\delta$ plus collision-type terms in $2^{-n}$. One more batch allows a probability-one predictor (repeated subtrees). leanVM's tests use one batch at the root, where three are allowed. The model does not cover the duplex (later squeeze inputs carry no root field; the 1600-bit input is not an injective encoding of the transcript), inverse queries, or untagged Merkle bytes.

Prediction needs no cycle in committed data when the test may call the hash on clear scalars or earlier challenges: the prover can send the root again as a scalar after committing, or a later challenge address can consist of an earlier challenge alone. So a safe test must read the hash on committed data only.

For a permutation my one-entry resampling was wrong: a permutation cannot differ at one point. The correct statement (Proposition 2b, Lemma 4b) fixes the edges of the second half seen by the prefix and the test, and shows that for squeeze calls whose middle values are fresh and distinct, every challenge tuple is realized by a second half that preserves the opening, the test's evaluations and the capacity sequence. It does not cover an adversary that outputs a prefix whose squeeze edges it has already seen; that adaptive step is open for the duplex with both halves visible.

**5.2 No condition on information alone works; and fixing the test before the hash does not help either.** If a class admits every sparse relation of some information $\iota(W)$ and a word can be computed from the information, it contains $\{H(\tau,\mathsf{Com}(\mathsf{canon}(\iota(W))))\}$. Astra's Proposition 2a: one fixed relation that interprets a program written in the word predicts the challenge for every hash implementation that fits in the word. A class has to restrict computation, not information.

**5.3 Nothing simpler implies the assumption.** Proposition 2: a hash whose first $k$ output bits propagate linearly through the tree and the challenge call, and whose other bits are any collision-resistant function, is collision resistant and free of cycles, and the degree-one test "first $k$ challenge bits equal the XOR of a field of the leaves" is hit on every word. Proposition 2d: the same on leanVM's actual layout. For any compression function $J$ on 64-byte inputs there is an invertible 1600-bit permutation under which Keccak-256 on every leaf and parent is exactly $J$, while the second and third of consecutive squeezes always satisfy $X_3 = X_2 + a$; with the real first twelve rounds as the first half and a test that evaluates them on a committed window. So zero-testing at the opening does not follow from collision resistance, from the absence of cycles, or from the test reading only half of the permutation. My claim that self-prediction "needs a hash cycle", with a price of $2^{-256}$, holds in the ideal model only.

My birthday argument (a test that predicts on a whole sketch class gives challenge collisions after $2^{32}$ members) is false as stated; it needs independent uniform sampling from a fibre much larger than $2^{64}$ and then gives probability about $1-e^{-1/2}$, and only a collision of a 192-bit projection.

A positive concrete reduction exists in a narrow case (Proposition 2c): if for every opening the test's bad set lies in a union of $M$ fixed address relations of mass $\eta$, a hit is an ordinary correlation-intractability witness for a relation of sparsity $M\eta$ on the hash input. No such envelope is known for leanVM's coefficients.

**5.4 Facts about leanVM to correct.** "Only a twelve-round function occurs in the tests" is too literal: the candidate code defines states at every partial depth of each segment and a specification predicate that evaluates all 24 rounds on the candidate's input; the equivalence with the two-segment form holds under validity of the committed middle state. The 25 lanes of a Keccak row are read from a candidate column at strided indices and need not lie in one Merkle leaf. The root-order theorem is about the operation history, not about the content of each permutation input.

## 6. Position of the result

- The paper-level statements are the fixed-implementation reduction (`aggregationSoundness`, five games with data availability) and the fresh-message corollary with its two hypotheses. Neither gives a security level for Keccak.
- Evidence: leanVM's random-permutation theorem for a certificate that does not read the oracle, our ideal bounds per game, and, on paper, Theorem 4 and Lemma 4b for tests that read the oracle.
- Separations: Propositions 2, 2a, 2d show what cannot be proved from simpler properties.
- Not to claim: "recursion at any depth with no loss" (the advantage ranges over all extracted nodes; a per-node bound loses the number of nodes); novelty for standard-model Fiat–Shamir of committed PCPs in general (Guan–Yogev, ePrint 2025/2328, do Micali's construction under LWE with function vector commitments); "no concrete bound in the zero-testing literature" (Theorem 3 of FS26 is quantitative).
- Open: the ideal lemma for the compressed duplex with both halves visible and the partial-list rules; any statement about unmodified Keccak on the Root, Fold and Index tests.

## 7. The ideal theorem on leanVM's real layout (Astra, rounds 2 and 3)

Reports: [astra-duplex-lemma.md](astra-duplex-lemma.md), [astra-uniform-sparsity.md](astra-uniform-sparsity.md). Paper proofs; an independent referee report on the two duplex theorems is [referee-duplex-lemma.md](referee-duplex-lemma.md).

- **Model.** $U,V$ independent uniform permutations of 1600 bits, forward and inverse access for everyone; transcript and Keccak-256 trees use $V\circ U$ on leanVM's real layout (untagged Merkle bytes, overwrite duplex, flush before the fifth scalar); words recovered from the prover's log with unlisted positions empty. The group evaluator is leanVM's doom with the two segment endpoints on candidate rows read from $U$, $V$ (at most $2^{37}$ addresses, fixed before any answer), interior rounds concrete.
- **Theorem.** For one adaptive proof with $Q$ half queries, $\Pr[\text{accepted and some listed group leaves doom}] \le (Q+12674)\,2^{-128}$ plus terms below $2^{-124}$ at $Q=2^{64}$: about $5.4\cdot 10^{-20}$ at $2^{64}$, $3.7\cdot 10^{-9}$ at $2^{100}$. Ingredients: prefix recovery at the issue of a fresh forward $U$ query (Theorem 1 of the second report); a coupling of the group's squeezes with independent draws (Theorem 2); every group's mass under arbitrary endpoint functions is within leanVM's phase budget (S1 of the third report).
- **Sharp.** One batch of reads is allowed; two serial reads on an unrestricted address give a probability-one predictor.
- **Group escape, not acceptance.** With substituted endpoints a prover's scalar read can leave doom (the first product read of the first Keccak layer; a reachable example with bijections is given), because leanVM's proof of that move uses a round identity that two unrelated endpoints do not satisfy. The theorem is evidence for the witness game with a predicate that reads the oracle, not a soundness theorem for a system proving statements about a random permutation, which cannot exist.
- **Per-call form of the assumption for a fixed permutation.** Root groups: the first squeeze that makes the remaining polynomial vanish, density (degree in that coordinate)·(list size)/$|E|$. Fold: one squeeze, both clauses, at leanVM's `eFold`. Index: no cover by predictable single-call tests at the group's budget: on a reachable history of the guest every such cover costs at least $7.3\cdot10^{-26}$ against a group budget below $2.1\cdot10^{-40}$. So a fixed-permutation assumption with leanVM's densities is a list of per-call zero-testing properties plus one linked work-and-positions test per query group.

## Sources

- Fuchsbauer, Sefranek. Plonk without random oracles. https://eprint.iacr.org/2026/200 (read: Sections 1, 2.3, 3, 4.3)
- Lee, Seo. On the security of Nova recursive proof system. https://eprint.iacr.org/2024/232 (read: abstract, Section 5 in part)
- Khovratovich, Rothblum, Soukhanov. https://eprint.iacr.org/2025/118; Fenzi. https://eprint.iacr.org/2026/1838; Arnon, Yogev. https://eprint.iacr.org/2025/329; Holmgren, Lombardi, Rothblum. https://eprint.iacr.org/2021/286; Peikert, Shiehian. https://eprint.iacr.org/2019/158 (through an agent's reading, with quotes; not re-read by me)
- Earlier analysis: `docs/games.md`, section "Attacks that make a statement compute its own challenge".

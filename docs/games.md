# The five games

The theorem of this project bounds the probability that an accepted aggregate proof cannot be explained by five advantages. Each advantage is the probability that an adversary wins a game against Keccak. This document says, for each game, what the adversary has to do to win, why we believe that is hard for a secure hash function, and what is proved and what is argued.

## The setting

The adversary $\mathcal{A}$ draws coins and outputs four things: a root statement, a root proof, the data-availability root it presents with them, and a list $L$ of byte strings, the inputs on which it computed Keccak-256. From that output a fixed, deterministic procedure, the tree extractor, computes a tree of proofs and witnesses. It reads only the statement, the proof, $L$ and Keccak's values on $L$.

A game is a property of the adversary's output, and all five are checked on the same extracted tree. Keccak is a fixed function throughout: nothing in the games is random except the adversary's coins.

Keccak has no key. For a fixed function, an adversary that wins any of these games exists as a mathematical object, just as a colliding pair exists for every hash function. As with collision resistance of any deployed hash, each assumption below says that nobody knows how to write such an adversary down [Rog06]. The theorem fits this reading: it bounds an adversary's success by the advantages of that same adversary, with no other adversary constructed along the way.

Two parts of Keccak appear. Merkle trees and statement digests use the hash function Keccak-256. Verifier challenges are computed by a duplex sponge over the permutation Keccak-f[1600], fed with the transcript so far, as in any Fiat–Shamir transform.

For each game we give evidence of two kinds. The first is an argument for the real Keccak, in prose. The second is a theorem in the *random-permutation model*, where Keccak-f[1600] is replaced by a uniformly random permutation that the adversary can query in both directions, and where the list is the adversary's own query log. The model is the standard idealization of a sponge hash [BDPV08]. In these bounds $Q_A$ is the number of permutation queries the adversary makes and $N$ the number of proofs, or other records, it outputs.

## Collision

**The game.** The adversary wins if its output exhibits two different byte strings with the same Keccak-256 digest, in one of two places.

- Among the listed inputs, together with one input the verifier hashes itself, its description of the program.
- At some node of the tree, between the statement the node was given and the statement decoded from its witness. A node's public input is the digest of its statement, computed with three hash calls, one for the statement and one for each of its two lists of signature claims. The game compares the three pairs of inputs.
- Between the data-availability claim a node's witness opens and the claim the outer verifier derives from the DA root: two different claims whose digests are the DA digest the root statement carries.

**Why it is in the theorem.** A Merkle root binds the committed data only if no two different inputs hash to the same node. A statement digest binds the statement only if no two statements share it, and a DA digest binds the claim the outer verifier derived only if no other claim shares it.

**Why we believe it is hard.** This is collision resistance of Keccak-256, with nothing added. A win hands over an explicit colliding pair, which anyone can check with two hash evaluations. The generic attack on a 256-bit digest costs about $2^{128}$ evaluations. Published collision attacks on hash functions built from Keccak-f reach 5 or 6 of the permutation's 24 rounds, 5 for a 256-bit digest [DDS13, ZHL24].

**In the random-permutation model.** For $N$ programs whose encodings have at most $b$ bytes, a collision among the listed inputs has probability at most

```math
5\,(Q_A + N)^2 \cdot 2^{-256} \;+\; \big(Q_A + N\,(\lfloor b/136 \rfloor + 1)\big)^2 \cdot 2^{-508},
```

for $N$ pairs of statements whose encodings have at most $b$ bytes, a collision between statement digests has the same bound with $6N$ in place of $N$, and for $N$ pairs of DA claims a collision between them has probability at most $5\,(Q_A + 2N)^2 \cdot 2^{-256} + (Q_A + 2N)^2 \cdot 2^{-508}$.

**Status.** The game is defined in Lean, a win can be checked efficiently, and the ideal-model bound is proved.

## Batching correlation intractability

**The game.** A node of the tree verifies up to 16 child proofs. Each child leaves behind two claims about the program being run, of the form "the program's encoding, read as a polynomial, takes this value at this point". The node does not check these claims one by one. It folds them into a single claim, in two steps: a random linear combination of all the claims, then a sumcheck protocol that reduces the combination to one evaluation. The coefficients are the powers of one challenge, and that challenge and the sumcheck's challenges are computed by the Keccak-f sponge from the children's claims and the prover's messages.

The adversary wins if, at some node, one of these challenges is *bad*:

- at least one child claim is false, yet the linear combination of the errors is zero; or
- in some round of the sumcheck the prover's polynomial is not the true one, yet the two agree at the challenge.

**Why it is in the theorem.** If no challenge is bad, a true folded claim implies that every child claim is true. This is how the truth of the root's claim reaches every node of the tree.

**Why we believe it is hard.** In both cases the set of bad challenges is determined by data that is absorbed into the sponge before the challenge is squeezed out: the children's claims in the first case, and the claims, the coefficients and the earlier messages in the second. The set is tiny. In both cases it is the set of roots of a nonzero polynomial of low degree in one challenge, out of a field of $2^{192}$ elements. It is also easy to compute from the transcript.

Asking that a hash function's output does not land in such a set is *correlation intractability* [CGH98], here for a sparse relation whose few bad challenges can be computed efficiently from the transcript. The assumption has to be about particular relations: the paper that introduced the notion also shows that no hash function family avoids every sparse relation. Relations of the kind in this game are the best understood. A random function avoids them trivially. For relations whose bad challenge can be computed efficiently there are specially built hash functions with a proof of correlation intractability from lattice assumptions [CCH+19, PS19], and the Fiat–Shamir transform of the sumcheck protocol has been proved sound with such a hash from sub-exponential LWE [JKKZ21]. For Keccak it is a conjecture, as it is wherever Fiat–Shamir is used with a concrete hash.

**Zero-testing.** This game is modelled on zero-testing [LS24, Def. 10; FS26, Def. 11], which those papers define for polynomial commitments, asymptotically; here the data is hashed in the clear: the gaps of the children's claims, or the difference between the prover's round polynomial and the true one, define a polynomial that is not zero, and the challenge computed from that data is one of its roots. For a node that passes a claim on a fresh random message to a child, the child's statement digest enters the batching before its challenge, and the hypothesis `FreshZeroTesting` bounds this game by the attempts times $17 \cdot 2^{-191}$; the README's bound for fresh messages uses it.

**In the random-permutation model.** With $Q_B$ the number of queries of one batching check and $Q = Q_A + N\,Q_B$, the probability of a bad batching challenge at any of $N$ nodes is at most

```math
Q \cdot 17 \cdot 2^{-191} \;+\; 5\,Q^2 \cdot 2^{-256} \;+\; \big(Q_A + N\,Q_B \cdot 2^{32}\big)^2 \cdot 2^{-508}.
```

The 17 is one more than the largest number of children, which leanVM's proof of its aggregation program gives for every node.

**Status.** The game is defined in Lean and the ideal-model bound is proved. A win can be checked by recomputing the batching, though this repository contains no program that does so.

## Membership correlation intractability

**The game.** The root statement carries a data-availability digest, and the outer verifier accepts it only for the DA root $R$ of the data it is shown: it computes a challenge $z$ from $R$ with a Keccak sponge, seeded with the hash of a label and with $R$ and squeezed once (leanDA's `membership_challenge`), and expects the digest of the claim $(R, z)$. A node of the tree that opens the claim holds a matrix of one to 1024 rows of $2^{15}$ symbols, whose Merkle tree has root $R$ and each of whose rows has inner product zero with the dual codeword of $z$, a vector computed from $z$. The adversary wins if, at some node, the matrix opens the claim the outer verifier derives from its root while some row is not a codeword of leanDA's Reed–Solomon code, the evaluations of a polynomial of degree below $2^{14}$ on $2^{15}$ points.

**Why it is in the theorem.** A codeword passes the test at every challenge. If no challenge is bad, a matrix that passes it consists of codewords, so the DA root commits to the encoding of one payload per row under leanDA's erasure code. This is what `DaHeld` gives.

**Why we believe it is hard.** For a row that is not a codeword, the inner product with the dual codeword of $z$ is a nonzero polynomial in $z$ of degree below $2^{14}$, so at most $2^{14} - 1$ of the $2^{192}$ challenges are bad (leanDA's `card_acceptSet_le`). Without a collision the root determines the matrix, and the root enters the sponge before $z$ comes out. Given the matrix, the bad challenges are the roots of a polynomial that can be computed. As for the batching, this is correlation intractability for a sparse relation whose bad challenges are efficiently computable, here from the committed data, and it is modelled on zero-testing at the opening [LS24, FS26], the test being the membership test. For a DA root that reaches a fresh random message through the listed inputs, the hypothesis `FreshZeroTesting` bounds this game by the attempts times $(2^{14} - 1) \cdot 2^{-192}$; the README's bound for fresh messages uses it.

**In the random-permutation model.** For $N$ matrices of at most 1024 rows, with $Q = Q_A + 263171\,N$ and $Q' = Q_A + 2229251\,N$, the queries and the permutation calls of committing to a matrix and deriving its challenge, the probability that a matrix commits to its root and passes the test at the root's challenge while a row is not a codeword is at most

```math
Q \cdot 2^{-178} \;+\; 65\,Q^2 \cdot 2^{-256} \;+\; Q'^2 \cdot 2^{-508}.
```

The first term is the test's error, $(2^{14} - 1) \cdot 2^{-192}$, per query. The argument is leanDA's for its code binding: without a collision a root determines its matrix, and a challenge is drawn only after the root is fixed.

**Status.** The game is defined in Lean and the ideal-model bound is proved, with every node of the tree whose membership challenge is bad a record of it at Keccak. A win can be checked from the matrix and the root.

## Witness correlation intractability

**The game.** This is the same idea for the proof system itself. leanVM's verifier draws many challenges: for its sumchecks, for folding the committed data, for checking it at points outside the evaluation domain, and for choosing which columns of a committed word to open. All are computed by the Keccak-f sponge from the transcript.

What makes a challenge bad is defined through leanVM's soundness proof. That proof follows a transcript round by round and calls a prefix *doomed* when no candidate witness satisfies all the claims made so far. A candidate is a valid codeword that agrees with a committed word on enough of its columns. When extraction fails, the transcript is doomed once the prover has committed. No prover message can undo that, and an accepted transcript is not doomed at the end. So in every accepted run from which nothing can be extracted, some group of challenges takes a doomed transcript out of doom. We call that an *escape*.

The adversary wins the witness game if, at some proof in the tree, there is an escape that is not of the one kind assigned to the awareness game below. So it wins by an escape at any challenge that is not a column query, whatever its list contains, or by an escape at a column query over committed words whose whole Merkle trees are in $L$.

**Why it is in the theorem.** It is "the Fiat–Shamir challenges were bad": the place where the interactive soundness argument, which assumes random challenges, meets the real hash.

**Why we believe it is hard.** The argument has three steps.

1. *The bad set is small.* leanVM proves that from a doomed prefix a uniformly random group of challenges escapes with small probability. Where a round's error is larger than $2^{-128}$, the protocol puts a proof of work in front of it, and leanVM proves that the error times the discount of the proof of work is at most $2^{-128}$ at every round.
2. *The bad set is fixed before the challenge is computed.* For a committed word whose whole Merkle tree is in $L$ this is immediate: without a collision the root determines the word, and the root is absorbed before the challenge. For a word that $L$ holds only in part, leanVM's doom on our branch of its formalization reads the word on its *listed* columns, those with an opening that $L$ explains, and a candidate has to agree with the word on enough of them. Take a list $L'$ that contains $L$ and has no collision among its inputs. Without a collision the run read on $L$, when it ends, is the run read on $L'$ with fewer listed columns, each listed column holding the same leaf. Call the challenges of a group *bad* on the boundary $h'$ before it when some history that reads fewer columns than $h'$, and is a run of the verifier, is doomed at $h'$ and not after the challenges. This set is a function of $h'$, that is of the roots and statements absorbed before the group and of the words as $L'$ lists them, and does not refer to $L$. The theorem `escapeInBadChallenges` states: a group without openings that leaves doom on the run read on $L$ is, on the run read on $L'$, a group at a reachable boundary $h'$ with the same challenges, and they are bad on $h'$.

   Step 1 bounds the bad challenges of a boundary that is doomed itself. The set of step 2 is a union over the histories with fewer columns, and $h'$ need not be doomed: a word can have one candidate that satisfies the relation and one that does not, and a list that holds only columns on which the word agrees with the second gives a doomed history while the run read on $L'$ is not doomed. The share of this set among the group's challenges, discounted by the proof of work, is still at most $2^{-128}$ (`badChallengesDensity`). Every reachable history is in the front phases, where doom is a conjunction over the stack's candidates, or inside the WHIR opening. In the front phases a reading with fewer listed columns has fewer candidates, so a bad challenge revives a dead candidate of $h'$, and leanVM's specification at that family of candidates gives the bound. In the opening, the fold rounds' exceptional set does not depend on which columns are listed, out-of-domain separation holds for the larger list, the tail reads no word, and the query groups open columns.
3. *So an escape is a correlation-intractability break.* The adversary has produced a transcript on which the sponge's output lies in a small set that the transcript had already fixed.

This assumption is stronger than the one for batching in one respect. As a relation on transcripts, the bad set is the one fixed by the run read on a list $L'$ that contains $L$ and has no collision, and for a partly listed word the transcript does not determine such a list: it is a mathematical object, not something anyone holds. The game is a different matter. It is played on the adversary's output, which includes its list, and given that list a win can be decided by list-decoding the committed words. Correlation intractability for relations whose bad challenges cannot be computed from the transcript holds for a random function, but no hash function is known to have it under a standard assumption. Every proof system that applies Fiat–Shamir with a concrete hash to a protocol analysed in the list-decoding regime, which includes FRI, STIR and WHIR, relies on the same assumption. Usually this is left implicit. Here it is stated as a game.

Step 2 does not apply to column queries, which is why they are treated separately below.

**Where it could fail.** Assumptions of this kind are about the program being proved and cannot hold for all programs: there are published attacks in which a statement computes its own challenge. The section [Attacks that make a statement compute its own challenge](#attacks-that-make-a-statement-compute-its-own-challenge) says why their preconditions fail here.

**Zero-testing at the opening.** This game is modelled on zero-testing [LS24, Def. 10; FS26, Def. 11], where a commitment and a hash have the property if it is hard to find committed data whose test polynomial is not zero and vanishes at the hash of the commitment. Here the commitment is a Merkle root, and the test reads the committed words through list decoding: a challenge is bad when some candidate fails the claims before it and satisfies them after it. Those papers state the property for polynomial commitments and asymptotically. The hypothesis `FreshZeroTesting`, modelled on it, is stated for leanVM's test on statements that list a fresh random message: the probability of an escape is at most a constant times the attempts times leanVM's density of bad challenges, $2^{-128}$. The README's bound for fresh messages uses it.

**In the random-permutation model.** The witness game and the awareness game are bounded together. With $Q = Q_A + 12674\,N$ and $Q' = Q_A + 12674 \cdot 2^{30} \cdot N$, the probability that either is won at any of $N$ proofs is at most

```math
Q \cdot 2^{-128} \;+\; 9\,Q^2 \cdot 2^{-256} \;+\; Q'^2 \cdot 2^{-508}.
```

The number 12674 is the most oracle queries the verifier makes on one proof.

**Status.** The game is defined in Lean. Step 1 is leanVM's theorem. The fact behind step 2, that a smaller list has fewer candidates, is proved on our branch of leanVM's formalization, for the main commitment and for the folded commitments of the later rounds. Step 2 is the theorem `escapeInBadChallenges`, and the bound on the share of its set is the theorem `badChallengesDensity`. The ideal-model bound is proved. A win can be decided from the adversary's output by a program that finds the codewords doom reads by list decoding, with leanVM's decoder, with a proof that it agrees with leanVM's definition of doom. Its running time is bounded in a counting model (`witnessCIRefereeRunningTime`): a hand-written counted copy of the program, proved to compute the same value, takes at most `refereeBudget` steps. One step is one tick of that copy, at prices set in this repository for field operations, Keccak rounds and fixed-size helpers; the parts taken from leanVM's compiled programs (the tree, Keccak-f[1600], the stack's list decoder, the pruning in the WHIR levels' list decoding, at most $2^{99}$ per level) are priced at their proved budgets in the cost machine's word operations, so the budget is a sum of the two kinds of step and not the running time of a program of the cost machine. The budget is a sum over the extracted tree, and a node's term depends on the decoded child proof, through its number of openings, and on the decoded statement's size. The dominant term is the WHIR list tests, which compare every pair of the at most $2^{25}$ messages decoded at a level, each pair by two closeness tests of about $2^{99.4}$ steps, about $2^{152}$ per evaluation of doom, which the referee evaluates twice at each of at most $50690$ prefixes of a node's history and one more per phase of the proof's openings, about $2^{168.6}$ per node: a worst-case price proved for the counted copy at leanVM's list bound, not an estimate of the time a run takes. The referee decides the witness game, and its proved budget is too large for it to count as an efficient test of the assumption.

**With the permutation split in two.** leanVM's proof system proves Keccak-f[1600] in two segments of twelve rounds and commits to the input states and to the states between the segments. `SplitGroupEscape` (`RecursionStatement/Split.lean`) is a bound for tests that read the two segments. The permutation is $V \circ U$ for two independent uniform permutations, the adversary makes $Q$ queries to $U$, $V$ and their inverses, the list is the Keccak-256 inputs read off its queries, and the test is a family of doom predicates on histories that may read both halves, at most $w$ of their answers per group, with sparsity $\delta$. The event is a group escape on the accepted listed history: a boundary in doom whose group ends outside it. With $k$ the blocks of the program's IV, $v = 12674$, $n = Q + 2k + 2v$ and $M = n + w + 2(v + 1) + 2$, its probability is at most

```math
\min\Big(1,\; (Q + v)\,\delta \;+\; \epsilon_{\mathrm{ord}}(n) \;+\; (Q + v)\,(v + 1)\Big(\frac{2M}{2^{1600} - M} + \frac{M}{2^{576}}\Big)\Big),
```

where $\epsilon_{\mathrm{ord}}(n) = \frac{2n^2}{2^{1600} - n} + \frac{2^{1600}}{2^{1600} - n}\big(\frac{3n^2 + 2n}{2^{512}} + \frac{8n^2 + n}{2^{256}}\big)$ bounds the half queries meeting in the middle, repeating a capacity or predicting a digest. For leanVM's guest $k = 493448$, and `guestSplitGroupEscape` states the bound for any test family of the guest with $w = 2^{37}$ and $\delta = 2^{-128}$. The theorem bounds group escapes, not acceptance, and it is about ideal halves, not about Keccak. It takes the test as a parameter. leanVM's own doom is such a test, with $w = 0$ and $\delta = 2^{-128}$ (`certTest`), so the bound holds for an accepted proof whose listed history has a group leaving leanVM's doom, and for the witness escape at $V \circ U$ with the list read off the half queries (`certSplitGroupEscape`, `witnessEscape_split`). The escape is charged at the first forward query to $U$ of the group's first state, at most $Q + 12674$ times, at $\delta$ plus a coupling cost each, and the half queries that meet in the middle, repeat a capacity or predict a digest are a separate term.

`Seg.doomAt` (`RecursionStatement/Seg/`) is this repository's doom at two segment functions: leanVM's executable doom with every read of a segment's output on a candidate's row taken from two functions in place of the segments, equal to leanVM's doom at Keccak's segments. The reads are the derived output lanes, the comparison of the first segment with the committed middle state, and the start of the Keccak reduction. It reads the two functions only at the committed rows of the candidates of the stack's word, the input of each segment at each step of the `KECCAK` table, at most $2^{37}$ states (`segmentKeysBound`). These states are computed from the history at a boundary, before the challenges of its group, and along the group the doom reads the functions nowhere else (`segmentDoomReadsKeys`). At Keccak's segments it is leanVM's doom on reachable histories (`segmentDoomDecides`). After the first product read of the Keccak reduction it is the guard checked at the start of the public input, which reads the two functions, together with leanVM's doom (`segmentDoomAfterProduct`). With the halves $U$ and $V$ as the two functions it is a group test with $w = 2^{37}$ (`Seg.splitTest`, `leanVmSplitTest`). At Keccak's own halves, its two twelve-round segments, which are permutations of the state whose composition is Keccak-f[1600] (`keccakTables`, `keccakTablesHalves`), the test is leanVM's doom on reachable histories (`splitDoomDecides`).

Its groups are sparse at any two functions, bijective or not: from a doomed reachable boundary, the probability over the group's challenges that the group ends outside this doom, discounted by the proof of work before it, is at most $2^{-128}$ (`segmentDoomSparse`). So the doom at two segment functions is sparse over uniform challenges when the two halves of Keccak-f[1600] inside it are replaced by arbitrary functions, and with $U$ and $V$ in their place the bound above holds for the doom at the halves with $w = 2^{37}$ (`splitDoomSparse`, `guestHalvesSplitEscape`). At functions other than Keccak's segments a prover move can leave it, so these bounds are on group escapes and give no bound on acceptance at $V \circ U$. The proof is leanVM's specification of the verifier with the stack's root, the bus, the table sumcheck, the public input and the start of the Keccak reduction restated on the candidates' columns at the two functions, each group charged as leanVM charges it. The proof does not ask prover moves to keep this doom, which after the first product read of the Keccak reduction is leanVM's doom together with the guard checked at the start of the public input: the specification bounds groups and has no rule for prover moves (`GroupSpec`), and after `committed` it continues with leanVM's specification of the reduction, whose bounds on groups hold from any start. This is evidence that the bad sets of the witness game stay sparse when the two halves of Keccak inside the tests are replaced by arbitrary functions; it is not a statement about Keccak.

## Awareness

**The game.** The adversary wins if, at some proof in the tree, one of two things happens.

- *An unlisted input.* The verifier accepts, but would not accept if Keccak-256 answered only on the inputs in $L$. So some Merkle opening that the verifier checked passes through a hash input that the adversary did not list.
- *A bad column query over a partly listed word.* The challenges that choose which columns to open take the transcript out of doom, while $L$ does not hold the whole Merkle tree of one of the committed words.

**Why it is in the theorem.** With a real hash function there is no query log. The only way an extractor can learn what a Merkle root commits to is to be shown the hash inputs. The list is how the adversary shows them, and this game is lost exactly when the list does not cover what the proof relies on.

The second event belongs here and not in the witness game because it can happen with nothing wrong with Keccak. Take an honest prover with a valid witness that lists only the columns it later opens. Read on that list, its committed word has too few listed columns to have any candidate, so the transcript is doomed before the column queries and is no longer doomed after them. The "escape" comes from the incomplete list, not from the challenge.

**What kind of assumption this is.** It is not an assumption about Keccak alone, and it cannot be refuted by an experiment: any adversary can win this game on purpose by outputting an empty list. The claim behind the game is about what a prover can be made to do: *every efficient attack on the proof system can be turned into one that succeeds as often and also outputs a list for which the awareness advantage is small.* This is a knowledge assumption. It is the counterpart, for a concrete hash function, of *preimage awareness* [DRS09], a property defined for hash functions built from an ideal primitive, and it belongs to the family of extractability assumptions such as extractable collision-resistant hash functions [BCCT12]. The quantification over attacks is in the sentence above and not in Lean: the theorem holds for every adversary and carries its awareness advantage as a term.

**Why we believe it.** The only known way to produce a digest that later opens to a given leaf is to compute the hash of that leaf and of every node above it. An adversary that gets an opening accepted without having computed one of the hash inputs on its path has produced the digest of an input it does not hold, which for a random function is a matter of guessing a 256-bit value. And an adversary that did compute the inputs can simply write them down.

In the random-permutation model this is a theorem and not an assumption. The list is the adversary's query log, nothing has to be assumed about how it computes, and the probability of winning this game is covered by the bound stated for the witness game above.

**Where it could fail.** Knowledge assumptions are known to be delicate when the adversary receives input from elsewhere: extractable one-way functions cannot exist against adversaries with arbitrary auxiliary input, if indistinguishability obfuscation exists [BCPR14]. An adversary that is handed digests whose preimages it never sees, for example part of someone else's Merkle tree, can build on them without being able to list them. That is as it should be: such an adversary does not know the witness, and a knowledge soundness theorem must not credit it with one. But it means the assumption is about adversaries that compute their proofs themselves.

**Status.** The game is defined in Lean and the ideal-model bound is proved, jointly with the witness game. The claim that every efficient attack can be made aware is an assumption stated in words.

## Attacks that make a statement compute its own challenge

Two published attacks break the Fiat–Shamir transform for every concrete hash function, by making the statement compute its own challenge. Each needs a structural precondition, and leanVM's proof system with its aggregation program meets neither. This is a statement about those preconditions. It is not a proof that no attack exists: what remains assumed is exactly that the witness and batching advantages are small for Keccak.

**Uncommitted computation deep enough to compute the hash [KRS25].** The attack is on arguments built on the GKR protocol, where the prover does not commit to the inner wires of the computation. The adversary's circuit evaluates the commitment and the Fiat–Shamir hash on uncommitted values, and so knows its challenge in advance. The authors' countermeasure is to keep the uncommitted circuit too shallow to compute the hash. leanVM uses GKR on two fixed circuits only. The grand products of its bus argument are product trees, with no gate chosen by the adversary. The Keccak permutation is proved in two segments of twelve rounds each, and the inputs and the state between the two segments are committed columns. leanVM's doom, written with the two segments as parameters (`Seg.doomAt`), reads them only at these committed rows: on each candidate of the stack's word, the input of each segment at each step, at most $2^{37}$ states (`segmentKeysBound`), computed from the transcript before the challenges of a group, and along the group nowhere else (`segmentDoomReadsKeys`). At Keccak's segments it is leanVM's doom (`segmentDoomDecides`), and with any functions in place of the segments its groups stay as sparse as leanVM's (`segmentDoomSparse`). That sparsity is over uniform challenges; it says nothing about challenges computed by the Keccak whose segments the table proves. Everything else the proof system's constraints read is a committed word, and a commitment's root is absorbed into the sponge before the challenges that follow it.

**A statement generated by a hashed program [Fen26].** The attack is on protocols in which the transcript hashes a program while the verifier's decision depends only on a statement that the program generates. A self-referential program then generates a statement that already knows its challenges. The paper names two kinds of protocol that escape: those that hash the generated statement, and those in which the generation is itself proved. leanVM is of both kinds. The bytes its verifier hashes are the program's bytecode, the same table the proof's constraints read. The program's execution is the committed witness, and is never something the verifier computes. And the theorem fixes the program to leanVM's aggregation program. What the verifier derives from hashed data is arithmetic on the sizes the proof announces and one evaluation of the bytecode as a polynomial.

**The hashing inside the aggregation program.** The aggregation program does compute Keccak, in two places: when it replays a child proof's transcript, and when it derives the challenges that fold the children's claims. Neither is the pattern of these attacks. In both, the bad challenges are determined by data that enters the sponge before the challenge comes out, and the program never evaluates the sponge on the transcript of the proof that proves it.

**The formal counterpart** is the shape of the games. Each game is one definition that takes the hash function and the permutation as parameters, and the predicates that say which challenges are bad, leanVM's doom and the batching's bad challenge, take no hash at all. A committed word can therefore depend on its own challenge only through its Merkle root, which is absorbed before that challenge. Winning then means finding committed data whose own transcript hashes into its own bad set, and that is the event the witness and batching games measure. That the root is absorbed first is a theorem over leanVM's verifier: in every run of the verifier on a statement and a proof, each challenge is the sponge's output on everything absorbed before it, and the two halves of every earlier commitment's root are among what was absorbed (`verifier_root_absorbed_before_challenge`). A proof of work's nonce is absorbed the same way, and the rows an opening returns are never absorbed: they are checked against a root absorbed earlier, at positions computed from earlier challenges. The games read Keccak only where the verifier does: replacing Keccak-256's and Keccak-f[1600]'s answers by any others that agree at the listed inputs and at the inputs the verifier's runs evaluate changes none of the events of one proof (`unlisted_congr`, `incompleteQueryEscape_congr`, `witnessEscape_congr`), and replacing them by others that agree at the inputs the batching transcript evaluates does not change the batching's bad challenge (`batchBadWith_congr`).

leanVM's own statement of what it proves makes the same point from the other side: its random-permutation model excludes, by construction, programs that evaluate the sponge of their own proof, because in the model the transcript's permutation and a proved program's Keccak are independent.

## Summary

| Game | A win is | Assumption on Keccak | Ideal-model bound |
|---|---|---|---|
| Collision | an explicit colliding pair | collision resistance | proved |
| Batching CI | a bad challenge in the folding of child claims | correlation intractability for a relation whose bad challenges are efficiently computable | proved |
| Membership CI | a bad membership challenge for the matrix the DA root commits to | correlation intractability for a relation whose bad challenges are efficiently computable from the committed matrix | proved |
| Witness CI | a bad challenge in a proof, other than the case below | correlation intractability for a sparse relation fixed by the transcript, whose bad challenges are not computable from the transcript alone | proved, jointly with awareness |
| Awareness | an accepted opening through an unlisted input, or a bad column query over a partly listed word | none on Keccak alone: a knowledge assumption on provers | proved, jointly with witness CI |

No statement about the whole tree is proved in the random-permutation model. The tree's statements are about a program that computes the real Keccak, and a program cannot query an ideal permutation. The ideal-model bounds are evidence for each game separately.

## References

- [BCCT12] Nir Bitansky, Ran Canetti, Alessandro Chiesa and Eran Tromer. *From extractable collision resistance to succinct non-interactive arguments of knowledge, and back again.* ITCS 2012. [doi:10.1145/2090236.2090263](https://dl.acm.org/doi/10.1145/2090236.2090263)
- [BCPR14] Nir Bitansky, Ran Canetti, Omer Paneth and Alon Rosen. *On the existence of extractable one-way functions.* STOC 2014. [ePrint 2014/402](https://eprint.iacr.org/2014/402)
- [BDPV08] Guido Bertoni, Joan Daemen, Michaël Peeters and Gilles Van Assche. *On the indifferentiability of the sponge construction.* EUROCRYPT 2008. [doi:10.1007/978-3-540-78967-3_11](https://link.springer.com/chapter/10.1007/978-3-540-78967-3_11)
- [CCH+19] Ran Canetti, Yilei Chen, Justin Holmgren, Alex Lombardi, Guy N. Rothblum, Ron D. Rothblum and Daniel Wichs. *Fiat–Shamir: from practice to theory.* STOC 2019. [doi:10.1145/3313276.3316380](https://dl.acm.org/doi/10.1145/3313276.3316380)
- [CGH98] Ran Canetti, Oded Goldreich and Shai Halevi. *The random oracle methodology, revisited.* STOC 1998. [ePrint 1998/011](https://eprint.iacr.org/1998/011)
- [DDS13] Itai Dinur, Orr Dunkelman and Adi Shamir. *Collision attacks on up to 5 rounds of SHA-3 using generalized internal differentials.* FSE 2013. [ePrint 2012/672](https://eprint.iacr.org/2012/672)
- [DRS09] Yevgeniy Dodis, Thomas Ristenpart and Thomas Shrimpton. *Salvaging Merkle–Damgård for practical applications.* EUROCRYPT 2009. [ePrint 2009/177](https://eprint.iacr.org/2009/177)
- [Fen26] Giacomo Fenzi. *How to prove more false statements: Fiat–Shamir limitations on (generated) R1CS.* [ePrint 2026/1838](https://eprint.iacr.org/2026/1838)
- [FS26] Georg Fuchsbauer and Marek Sefranek. *Plonk without random oracles.* [ePrint 2026/200](https://eprint.iacr.org/2026/200)
- [JKKZ21] Ruta Jawale, Yael Tauman Kalai, Dakshita Khurana and Rachel Zhang. *SNARGs for bounded depth computations and PPAD hardness from sub-exponential LWE.* STOC 2021. [ePrint 2020/980](https://eprint.iacr.org/2020/980)
- [KRS25] Dmitry Khovratovich, Ron D. Rothblum and Lev Soukhanov. *How to prove false statements: practical attacks on Fiat–Shamir.* CRYPTO 2025. [ePrint 2025/118](https://eprint.iacr.org/2025/118)
- [LS24] Hyeonbum Lee and Jae Hong Seo. *On the security of Nova recursive proof system: limitations of and alternatives to bounded-depth analysis.* [ePrint 2024/232](https://eprint.iacr.org/2024/232)
- [PS19] Chris Peikert and Sina Shiehian. *Noninteractive zero knowledge for NP from (plain) learning with errors.* CRYPTO 2019. [ePrint 2019/158](https://eprint.iacr.org/2019/158)
- [Rog06] Phillip Rogaway. *Formalizing human ignorance: collision-resistant hashing without the keys.* VIETCRYPT 2006. [ePrint 2006/281](https://eprint.iacr.org/2006/281)
- [ZHL24] Zhongyi Zhang, Chengan Hou and Meicheng Liu. *Probabilistic linearization: internal differential collisions in up to 6 rounds of SHA-3.* CRYPTO 2024. [ePrint 2024/1136](https://eprint.iacr.org/2024/1136)

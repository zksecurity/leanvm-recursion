# The local games

The theorem of this project, `saltedNodeProgramSoundness`, bounds the probability, over a published salt, that a root proof is accepted while a claim of its statement is not held by the extracted tree and awareness is not broken. Its proof, through its general form `saltedAggregationSoundness`, turns every such output into a win of one of four *local games* by a program that runs the adversary, the tree extractor and a writer of records. The tree extractor is a proved program, so the only hypothesis on a program is the salted guest's correctness, with its decoder's bounds. The theorem's hypothesis on Keccak bounds the four games. Awareness, a knowledge assumption on provers, is excluded in the theorem's event. This document says, for each game and for awareness, what a player has to do to win, why we believe that is hard for Keccak, and what is proved and what is argued.

## The setting

**Salt and seed.** A uniform 256-bit salt $\rho$ is published once. Its seed is $\sigma = \text{Keccak-256}(\rho \,\|\, \text{tag} \,\|\, \text{bytecode})$. Every hash call on data the adversary chooses is keyed by $\sigma$: Merkle leaves and nodes, data-availability (DA) cells and nodes, claim lists and DA claims are hashed as $H_\sigma(x) = \text{Keccak-256}(\sigma \,\|\, 0^{240} \,\|\, x)$, a statement's digest starts with $\sigma$, and every sponge of a transcript, of the batching and of the membership challenge starts at a call with $\sigma$ in its first four lanes. The seed is also the second public digest of every proof. The definitions are in `RecursionStatement/Salted/Hash.lean`.

**Players and records.** A player of a local game is a program of leanVM's cost machine. It receives the salt and its seed and outputs *records*. A challenger checks them. A game has no tree, no extractor and no recursion in it: it is a predicate on the records, the salt and the guest program (`RecursionStatement/Salted/Games.lean`). A record names the strings the challenger hashes, and the challenger computes them itself. The challenger's work is counted: `Records.evaluations` is the number of evaluations of Keccak-f[1600] its checks take, and `recordsCheckWithinEvaluations` proves that the checks, written with Keccak-256 and Keccak-f[1600] as oracle calls, take at most that many.

**The hypothesis.** For every program of $S$ bits with budget $t$, and with $e = t/\tau + w$ for $w$ the evaluations of checking its records and $\tau$ the steps one evaluation of Keccak-f[1600] costs it, the collision game is won with probability at most

```math
2e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508} + \alpha(S, e),
```

and each of the other three at most

```math
2e\,\delta + 14\,e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508} + \alpha(S, e),
```

with $\delta$ the density of the game's bad challenges and $\alpha(S, e) = \big(24(S+512)\,e + 6\big) \cdot 2^{-256} + \big(24(S+512) + 16\big)\,e^2 \cdot 2^{-512}$ the price of $S$ bits of advice (`collisionBound`, `zeroTestBound`, `adviceBound`).

**Two kinds of evidence.** For each game we give an argument for the real Keccak, in prose, and a theorem in the *random-permutation model*, where Keccak-f[1600] is a uniformly random permutation $\pi$ that the player queries in both directions, at most $Q$ times, with $e = Q + w$. That model is the standard idealization of a sponge hash [BDPV08]. The theorems are proved in three forms, each within the bounds above:

- without advice (`saltedIdealTheorems`): the collision game at most $e^2 \cdot 2^{-256} + e^2 \cdot 2^{-508}$, the others at most $e\,\delta + 7e^2 \cdot 2^{-256} + e^2 \cdot 2^{-508}$;
- from preset edges (`saltedPresetTheorems`): the player fixes $P_0$ edges of $\pi$ beforehand, and each bound grows by $2P_0(1 + 2^{-1000}) \cdot 2^{-256} + (2eP_0 + 7e^2) \cdot 2^{-512} + e \cdot 2^{-760}$;
- against $S$ bits of advice computed from all of $\pi$ before the salt is drawn (`adviceTheorems`), with the transfer from preset edges to advice of [CDG18, Theorem 1, part 2] proved in Lean (`AdviceTransfer`), at $P_0 = 6(S + 512)e$.

The step from preset edges rests on one fact about the challenger: every Keccak-256 input it hashes starts with the salt or the seed, and every direct call of Keccak-f[1600] has the seed in lanes 0 to 3 and capacity zero, or keeps the capacity of an earlier answer. So the challenger's chains start in two sets of states that the preset edges, fixed before the salt, meet with probability about $2P_0 \cdot 2^{-256}$, and continue by the capacities of fresh answers. The argument follows [CDG18, Theorem 5], which is about a sponge whose initial capacity is uniform; here the salt is in the rate.

The ideal-model theorems count a player by its queries; the hypothesis counts a program by its steps. No theorem connects the two. Without the salt, an assumption of this kind about a fixed function can only say that nobody knows how to write a winning program down [Rog06]. With it, the hypothesis is a statement about a probability over a key drawn after the program is fixed.

## Collision

**The game** (`WinsCollision`). The records name strings: listed inputs, keyed under the seed; a statement, whose preimage under the seed and two keyed claim lists the challenger builds; a DA claim, keyed; and a DA root, whose derived claim the challenger computes and keys. The challenger adds the salt's own string, $\rho \,\|\, \text{tag} \,\|\, \text{bytecode}$. The player wins when two different strings have one Keccak-256 digest, or one has the zero digest.

**Why it is in the theorem.** A Merkle root binds the committed data only if no two different inputs hash to the same node. A statement digest binds the statement only if no two statements share it under the seed. A DA digest binds the claim the outer verifier derived only if no other claim shares it. And the zero digest means "no DA claim" to the guest, so a claim whose digest is zero is charged here.

**Why we believe it is hard.** This is collision resistance of Keccak-256 on strings that start with a seed derived from a fresh salt. A win is a colliding pair or a preimage of zero, which anyone can check. The generic attack on a 256-bit digest costs about $2^{128}$ evaluations. Published collision attacks on hash functions built from Keccak-f reach 5 or 6 of the permutation's 24 rounds, 5 for a 256-bit digest [DDS13, ZHL24]. Collisions found before the salt are collisions of strings with another prefix.

**Status.** The game is defined in Lean, a win can be checked with a few hash evaluations, and the ideal-model bounds are proved in the three forms.

## A proof's challenge groups

**The game** (`WinsProof`). The player outputs a list $L$ of byte strings and pairs of a statement and a proof. It wins when $L$ with the IV input has no collision under the keyed hash, and for some pair the verifier with a second public digest, with the hash answers that $L$ explains, accepts the proof for the statement's digest under the seed and the seed, and on the history read through $L$ one of two things happens:

- **R** (`BadGroup`): a group without an opening has challenges bad on its boundary;
- **Q over a complete word** (`QueryPassComplete`): at a level whose committed word $L$ holds completely, a query group passes an unsupported member or residual.

**The words.** leanVM's verifier draws many challenges: for its sumchecks, for folding the committed data, for checking it at points outside the evaluation domain, and for choosing which columns of a committed word to open. All are computed by the Keccak-f sponge from the transcript. A *group* is the run of challenges and openings between two prover moves, and its *boundary* is the history before it. leanVM's soundness proof follows a transcript round by round and calls a prefix *doomed* when no candidate for the committed data satisfies the claims made so far. A history is read through $L$: a committed word is known on its *listed* columns, those with an opening that $L$ explains. The challenges of a group are *bad* on its boundary when some reachable reading of the boundary with fewer listed columns is doomed there and is not doomed after them (`BadChallenges`). A member of the next level's list, or the final residual, is *unsupported* when its encoding agrees with the folded word on fewer listed columns than the level's threshold, or it fails the running claim (`Supported`).

**Why it is in the theorem.** It is "the Fiat–Shamir challenges were bad": the place where the interactive soundness argument, which assumes random challenges, meets the real hash. If the verifier accepts and the erasure-decoding extractor returns no valid execution, then an input outside the list was hashed, two listed inputs collide, R holds, or Q holds at some level (`secondDigestStatementAboutOneProof`).

**Why we believe it is hard.** The argument has three steps.

1. *The bad set is small.* At every reachable boundary, the share of challenges bad on it, discounted by the proof of work before the group, is at most $2^{-128}$ (`secondDigestBadChallengesDensity`). At a query group, the share of positions and combination challenges at which an unsupported member passes, discounted the same way, is at most $2^{-128}$ (`queryPassDensityAtLevel`, `queryPassDensityAtLast`). A query group's challenges are never bad on its boundary (`secondDigestQueryGroupNeverBad`), so R and Q are never charged to one group, and `proofError` is $2^{-128}$. These rest on leanVM's round-by-round analysis, which contains its analysis of WHIR, of the sumchecks and of the proofs of work.
2. *The bad set is fixed before the challenges.* Take any list $L' \supseteq L$ without a collision. A group whose challenges are bad on its boundary read on $L$ is, read on $L'$, a group at a reachable boundary whose challenges are bad on it (`secondDigestBadGroupOnLargerList`). A passing query group over a word complete on $L$ has the same opening values on $L'$, and Q holds there or a group is bad (`secondDigestQueryPassOnLargerList`). The bad set read on $L'$ is a function of the boundary: of the roots and statements absorbed before the group and of the words as $L'$ lists them.
3. *So a win is a correlation-intractability break.* The player has produced a transcript on which the sponge's output lies in a small set that the transcript had already fixed.

This assumption is stronger than the one for batching in one respect. As a relation on transcripts, the bad set is the one fixed by the history read on a list $L' \supseteq L$ without a collision, and for a partly listed word the transcript does not determine such a list. In the ideal model one can take for $L'$ the hash inputs queried in the game. Correlation intractability for relations whose bad challenges cannot be computed from the transcript holds for a random function, but no hash function is known to have it under a standard assumption. Every proof system that applies Fiat–Shamir with a concrete hash to a protocol analysed in the list-decoding regime, which includes FRI, STIR and WHIR, relies on the same assumption. Here it is stated as a game.

**Zero-testing.** The game is modelled on zero-testing [LS24, Def. 10; FS26, Def. 11], where a commitment and a hash have the property if it is hard to find committed data whose test polynomial is not zero and vanishes at the hash of the commitment. Here the commitment is a Merkle root, and the test reads the committed words through the list. In this game the polynomial of a later challenge depends on earlier challenges, which [FS26, Remark 5] excludes from its definition.

**Where it could fail.** Assumptions of this kind are about the program being proved and cannot hold for all programs: there are published attacks in which a statement computes its own challenge. The section [Attacks that make a statement compute its own challenge](#attacks-that-make-a-statement-compute-its-own-challenge) says why their preconditions fail here. The doom of this game evaluates the Keccak-f that leanVM's proof system proves, and the hypothesis asserts that it has no usable relation to the Keccak-f that computes the challenges; see [The Keccak-f inside doom](#the-keccak-f-inside-doom).

**Status.** The game is defined in Lean. Steps 1 and 2 are theorems for the verifier with a second public digest. The ideal-model bounds are proved in the three forms, with the Keccak-f inside doom the fixed function.

## Batching

**The game** (`WinsBatching`). A node of the tree verifies up to 16 child proofs. Each child leaves behind two claims about the program being run, of the form "the program's encoding, read as a polynomial, takes this value at this point". The node folds them into a single claim, in two steps: a random linear combination of all the claims, with the powers of one challenge as coefficients, then a sumcheck that reduces the combination to one evaluation. The transcript starts at the batching's seed call under the seed and absorbs the children's statement digests and claims before the first challenge. A record is a list of children and batching hints. The player wins when some record has at most 16 children, each of the bytecode's shape, hints of $\log_2 \lvert\text{bytecode}\rvert$ sumcheck rounds, and a *bad* challenge:

- at least one child claim is false, yet the linear combination of the errors is zero; or
- in some round of the sumcheck the prover's polynomial is not the true one, yet the two agree at the challenge.

The round count is fixed because a round's bad challenges depend on the number of rounds; at a node whose deferred claim has the bytecode's shape the hints have that many rounds.

**Why it is in the theorem.** If no challenge is bad, a true folded claim implies that every child claim is true. This is how the truth of the root's claim reaches every node of the tree.

**Why we believe it is hard.** In both cases the set of bad challenges is determined by data absorbed into the sponge before the challenge is squeezed out. The set is the set of roots of a nonzero polynomial of low degree in one challenge, out of a field of $2^{192}$ elements, and it is easy to compute from the transcript. `batchingError` is $17 \cdot 2^{-191}$, leanVM's theorem on its batching.

Asking that a hash function's output does not land in such a set is *correlation intractability* [CGH98], here for a sparse relation whose bad challenges can be computed from the transcript. The assumption has to be about particular relations: the paper that introduced the notion also shows that no hash function family avoids every sparse relation. Relations of this kind are the best understood. A random function avoids them. For relations whose bad challenge can be computed efficiently there are hash functions built for the purpose with a proof of correlation intractability from lattice assumptions [CCH+19, PS19], and the Fiat–Shamir transform of the sumcheck protocol has been proved sound with such a hash from sub-exponential LWE [JKKZ21]. For Keccak it is a conjecture, as it is wherever Fiat–Shamir is used with a concrete hash. The game is modelled on zero-testing [LS24, FS26] with the data hashed in the clear.

**Status.** The game is defined in Lean and the ideal-model bounds are proved in the three forms. A win can be checked by recomputing the batching.

## Membership

**The game** (`WinsMembership`). The root statement carries a DA digest, and the outer verifier accepts it only for the DA root $R$ of the data it is shown: it squeezes a challenge $z$ once from the call with the seed, $R$ and the digest of leanDA's membership label, and expects the keyed digest of the claim $(R, z)$. A matrix of one to 1024 rows of $2^{15}$ symbols *opens* the claim when its Merkle root under the keyed hash is $R$ and each row has inner product zero with the dual codeword of $z$. A record is a root and a matrix. The player wins when the matrix opens the claim derived from its root while some row is not a codeword of leanDA's Reed–Solomon code, the evaluations of a polynomial of degree below $2^{14}$ on $2^{15}$ points.

**Why it is in the theorem.** A codeword passes the test at every challenge. If no challenge is bad, a matrix that passes it consists of codewords, so the DA root commits to the encoding of one payload per row. This is what `DaHeldAt` gives.

**Why we believe it is hard.** For a row that is not a codeword, the inner product with the dual codeword of $z$ is a nonzero polynomial in $z$ of degree below $2^{14}$, so at most $2^{14} - 1$ of the $2^{192}$ challenges are bad (leanDA's count; `membershipError`). Without a collision the root determines the matrix, and the root enters the sponge before $z$ comes out. Given the matrix, the bad challenges are the roots of a polynomial that can be computed. As for the batching, this is correlation intractability for a sparse relation whose bad challenges are computable, here from the committed data, and it is an instance of zero-testing [FS26, Def. 11].

Without the salt this game has a counterexample against advice: with a few four-way colliding cells stored in the program, one root has a space of rows of dimension 256, and for every challenge a nonzero row of it passes the test ([notes/advice.md](../notes/advice.md)). Under the keyed hash the cells are hashed from a state whose capacity is fresh, and the ideal-model bound against advice holds.

**Status.** The game is defined in Lean and the ideal-model bounds are proved in the three forms. A win can be checked from the matrix and the root.

## Awareness

**The event** (`BreaksAwarenessAt`). At some node of the tree extracted under the seed, one of two things happens.

- *An unlisted input* (`Unlisted`): the verifier accepts the node's proof by hashing an input that is not in $L$.
- *Q over an incomplete word* (`QueryPassIncomplete`): at a level whose committed word $L$ does not hold completely, a query group passes an unsupported member or residual.

**Why it is in the theorem.** With a real hash function there is no query log. The only way an extractor can learn what a Merkle root commits to is to be shown the hash inputs. The list is how the adversary shows them, and awareness is broken exactly when the list does not cover what the extractor needs.

The second event is charged to the prover and not to Keccak because it can happen with nothing wrong with Keccak. Take an honest prover with a valid witness that lists only the columns it later opens. The level's committed word then has too few listed columns on which the later rounds' codeword agrees with it, so that codeword is unsupported, and it passes the query group. So awareness asks more than that the opened paths are listed: on every accepted proof of the tree, the list holds, of each level's committed word, all of its columns or at least the level's threshold of listed columns on which the encoding of the message the later rounds determine agrees with the folded word. A prover that lists every input it hashes meets this, since every committed word is then complete.

**What kind of assumption this is.** It is not an assumption about Keccak alone, and it cannot be refuted by an experiment: any adversary breaks it on purpose by outputting an empty list. The claim behind it is about what a prover can be made to do: *every efficient attack on the proof system can be turned into one that succeeds as often and also outputs a list with which it breaks awareness with small probability.* This is a knowledge assumption. It is the counterpart, for a concrete hash function, of *preimage awareness* [DRS09], a property defined for hash functions built from an ideal primitive, and it belongs to the family of extractability assumptions such as extractable collision-resistant hash functions [BCCT12]. The quantification over attacks is in the sentence above and not in Lean: the theorem holds for every program and excludes awareness breaks from its event, so the probability of an awareness break adds to its bound.

**Why we believe it.** The only known way to produce a digest that later opens to a given leaf is to compute the hash of that leaf and of every node above it. An adversary that gets an opening accepted without having computed one of the hash inputs on its path has produced the keyed digest of an input it does not hold, which for a random function is a matter of guessing a 256-bit value. An adversary that did compute the inputs can write them down, and a prover that commits to a word computes its whole Merkle tree.

**Against an ideal permutation** (`chainAwarenessTheorems`, `RecursionStatement/Salted/Awareness.lean`). In the random-permutation model the list can be read off the adversary's queries instead of being taken from its output. This reading is the *chain reading*.

- A transcript of queries holds a *chain* for a byte string $m$ when some of its forward queries to $\pi$, in the transcript's order, absorb the blocks of $m$'s padding one after the other from the zero state: each query's input has the capacity of the state before it, the zero state and then the answer of the query before.
- Under the seed $\sigma$, the list is the strings $x$ whose keyed input $\sigma \,\|\, 0^{240} \,\|\, x$ has a chain in the adversary's transcript (`chainList`). With advice, the transcript is the second stage's, after the salt is drawn.

In the experiment of the game of a proof's challenge groups, with $e = Q + w$, awareness is broken at some proof of the records, at the chain reading:

- without advice, with probability at most $e \cdot 2^{-128} + 10e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508}$ (`SaltedChainAwarenessRpm`);
- from $P_0$ preset edges, with probability at most that bound plus $2P_0(1 + 2^{-1000}) \cdot 2^{-256} + (2eP_0 + 7e^2) \cdot 2^{-512} + e \cdot 2^{-760}$, for $P_0 + e \le 2^{590}$ (`SaltedChainAwarenessPreset`);
- against $S$ bits of advice, with probability at most $2e \cdot 2^{-128} + 20e^2 \cdot 2^{-256} + 4e^2 \cdot 2^{-508} + \alpha(S, e)$, the hypothesis's bound at this game with 20 for its 14 and 4 for its 2, for $6(S + 512)e + e \le 2^{590}$ (`SaltedChainAwarenessAdvice`, through `AdviceTransfer`).

The same bounds hold for the two events of awareness and the two events of the game of a proof's challenge groups together, at the chain reading (`SaltedChainEventsRpm`, `SaltedChainEventsPreset`, `SaltedChainEventsAdvice`). In plain words: for an ideal permutation, a prover that lists what it hashed after the salt was published is aware, whatever it stored before.

The list is defined by chains because the list as leanVM's extractor reads a query log is not robust to stored edges: one forward query at a state of capacity zero with an answer of capacity zero empties it (`ReplayShadowed`), and an adversary that fixed such an edge before the salt, or holds it as advice, has it for free. Other queries hide no chain (`ChainListMonotone`). The chain reading holds the extractor's reading (`QueriedListInChainList`), and without preset edges the two agree except with probability at most $8Q^2 \cdot 2^{-512}$ (`ChainReadingAgrees`).

These statements are about the records of one game, at the list read off the queries; the theorem's awareness is about the tree, at the list the adversary outputs. What they show is that for an ideal permutation a list at which awareness is broken only with small probability exists and is the list of what the adversary hashed after the salt.

**Where it could fail.** Knowledge assumptions are delicate when the adversary receives input from elsewhere: extractable one-way functions cannot exist against adversaries with arbitrary auxiliary input, if indistinguishability obfuscation exists [BCPR14]. An adversary that is handed digests whose preimages it never sees, for example part of someone else's Merkle tree, can build on them without being able to list them. Such an adversary does not know the witness, and a knowledge soundness theorem must not credit it with one. But it means the assumption is about the joint system that computed the proofs: an aggregator that includes proofs made by others and lists only what it saw breaks awareness.

**Status.** The event is defined in Lean. Against an ideal permutation, awareness at the chain reading is proved in the three forms, alone and jointly with the game of a proof's challenge groups. For Keccak, the claim that every efficient attack can be made aware is an assumption stated in words.

## The Keccak-f inside doom

leanVM's proof system proves Keccak-f[1600] inside its own proofs, in two segments of twelve rounds, and commits to the input states and to the states between the segments. So leanVM's doom, which defines the bad challenges of a proof's challenge groups, evaluates Keccak-f on committed rows, and the same Keccak-f computes the challenges. In the random-permutation model only the permutation that computes the challenges is ideal; the Keccak-f inside doom stays the fixed function, and the model says nothing about a relation between the two. The hypothesis asserts that a program cannot use one. The salt neither adds to this assumption nor removes it.

The repository's results on a permutation split in two halves are evidence for it. They are stated for leanVM's verifier with one public digest.

- leanVM's executable doom is written with the two segments as parameters (`doomAt`). It reads them only at the committed rows of the candidates of the stack's word, at most $2^{37}$ states (`segmentKeysBound`), computed from the history at a boundary, and along the group nowhere else (`segmentDoomReadsKeys`). At Keccak's segments it is leanVM's doom on reachable histories (`splitDoomDecides`).
- At any two functions in place of the segments, bijective or not, its groups are as sparse as leanVM's: from a doomed reachable boundary, the group's escape, discounted by the proof of work, is at most $2^{-128}$ (`segmentDoomSparse`).
- When the permutation is $V \circ U$ for two independent uniform permutations and the doom may read both halves, group escapes on an accepted listed history are bounded (`SplitGroupEscape`, `guestHalvesSplitEscape`). This bounds escapes at ideal halves, not acceptance, and it is not a statement about Keccak.

## Attacks that make a statement compute its own challenge

Two published attacks break the Fiat–Shamir transform for every concrete hash function, by making the statement compute its own challenge. Each needs a structural precondition, and leanVM's proof system with its aggregation program meets neither. This is a statement about those preconditions. It is not a proof that no attack exists: what remains assumed is that the local games are hard to win for Keccak.

**Uncommitted computation deep enough to compute the hash [KRS25].** The attack is on arguments built on the GKR protocol, where the prover does not commit to the inner wires of the computation. The adversary's circuit evaluates the commitment and the Fiat–Shamir hash on uncommitted values, and so knows its challenge in advance. The authors' countermeasure is to keep the uncommitted circuit too shallow to compute the hash. leanVM uses GKR on two fixed circuits only. The grand products of its bus argument are product trees, with no gate chosen by the adversary. The Keccak permutation is proved in two segments of twelve rounds each, and the inputs and the state between the two segments are committed columns, which the doom reads only at committed rows (previous section). Everything else the proof system's constraints read is a committed word, and a commitment's root is absorbed into the sponge before the challenges that follow it.

**A statement generated by a hashed program [Fen26].** The attack is on protocols in which the transcript hashes a program while the verifier's decision depends only on a statement that the program generates. A self-referential program then generates a statement that already knows its challenges. The paper names two kinds of protocol that escape: those that hash the generated statement, and those in which the generation is itself proved. leanVM is of both kinds. The bytes its verifier hashes are the program's bytecode, the same table the proof's constraints read. The program's execution is the committed witness, and is never something the verifier computes. And the theorem fixes the program to the salted aggregation program. What the verifier derives from hashed data is arithmetic on the sizes the proof announces and one evaluation of the bytecode as a polynomial.

**The hashing inside the aggregation program.** The aggregation program computes Keccak in two places: when it replays a child proof's transcript, and when it derives the challenges that fold the children's claims. Neither is the pattern of these attacks. In both, the bad challenges are determined by data that enters the sponge before the challenge comes out, and the program never evaluates the sponge on the transcript of the proof that proves it.

**The formal counterpart** is the shape of the games. Each game is also stated with the answers of Keccak-256 and of Keccak-f[1600] as parameters (`RecursionStatement/Salted/Generic.lean`), and at Keccak's answers these are the games (`SaltedGamesWithAnswersAtKeccak`). A game reads the hash only through those answers, and the predicates that say which challenges are bad, doom and the batching's bad challenge, take the challenges as arguments. A committed word can therefore depend on its own challenge only through its Merkle root. That the root is absorbed first is a theorem over leanVM's verifier with one public digest: in every run, each challenge is the sponge's output on everything absorbed before it, and the two halves of every earlier commitment's root are among what was absorbed (`verifier_root_absorbed_before_challenge`). The verifier with a second public digest differs from it in its public-input phase and its seed call. A proof of work's nonce is absorbed the same way, and the rows an opening returns are never absorbed: they are checked against a root absorbed earlier, at positions computed from earlier challenges.

leanVM's own statement of what it proves makes the same point from the other side: its random-permutation model excludes, by construction, programs that evaluate the sponge of their own proof, because in the model the transcript's permutation and a proved program's Keccak are independent.

## Summary

| | A win is | Assumption on Keccak | In the theorem | Ideal-model bound |
|---|---|---|---|---|
| Collision | a colliding pair or a preimage of zero among strings under the seed | collision resistance | hypothesis, `collisionBound` | proved, three forms |
| A proof's challenge groups | a bad group without an opening, or a passing query group over a complete word | correlation intractability for a sparse relation fixed by the transcript, whose bad challenges are not computable from the transcript alone | hypothesis, density $2^{-128}$ | proved, three forms |
| Batching | a bad challenge in the folding of child claims | correlation intractability for a relation whose bad challenges are computable | hypothesis, density $17 \cdot 2^{-191}$ | proved, three forms |
| Membership | a bad membership challenge for the matrix a DA root commits to | correlation intractability for a relation whose bad challenges are computable from the committed matrix | hypothesis, density $\le (2^{14} - 1) \cdot 2^{-192}$ | proved, three forms |
| Awareness | an unlisted input, or a passing query group over an incomplete word | none on Keccak alone: a knowledge assumption on provers | not broken, in the event | proved at the chain reading, three forms |

No statement about the whole tree is proved in the random-permutation model. The tree's statements are about a program that computes the real Keccak, and a program cannot query an ideal permutation. The ideal-model bounds are evidence for each game and for awareness separately, and the main theorem joins the games for the fixed Keccak.

## References

- [BCCT12] Nir Bitansky, Ran Canetti, Alessandro Chiesa and Eran Tromer. *From extractable collision resistance to succinct non-interactive arguments of knowledge, and back again.* ITCS 2012. [doi:10.1145/2090236.2090263](https://dl.acm.org/doi/10.1145/2090236.2090263)
- [BCPR14] Nir Bitansky, Ran Canetti, Omer Paneth and Alon Rosen. *On the existence of extractable one-way functions.* STOC 2014. [ePrint 2014/402](https://eprint.iacr.org/2014/402)
- [BDPV08] Guido Bertoni, Joan Daemen, Michaël Peeters and Gilles Van Assche. *On the indifferentiability of the sponge construction.* EUROCRYPT 2008. [doi:10.1007/978-3-540-78967-3_11](https://link.springer.com/chapter/10.1007/978-3-540-78967-3_11)
- [CCH+19] Ran Canetti, Yilei Chen, Justin Holmgren, Alex Lombardi, Guy N. Rothblum, Ron D. Rothblum and Daniel Wichs. *Fiat–Shamir: from practice to theory.* STOC 2019. [doi:10.1145/3313276.3316380](https://dl.acm.org/doi/10.1145/3313276.3316380)
- [CDG18] Sandro Coretti, Yevgeniy Dodis and Siyao Guo. *Non-uniform bounds in the random-permutation, ideal-cipher, and generic-group models.* CRYPTO 2018. [ePrint 2018/226](https://eprint.iacr.org/2018/226)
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

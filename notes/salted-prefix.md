# The cheapest salted design that still has a proof

Research note, 2026-11-20. It follows [salted-design.md](salted-design.md) (cited as [SD]) and [salted-formal.md](salted-formal.md) (cited as [SF]), and answers the point where they meet: the design with a proof changes every permutation call of the guest, and the design that changes little has no proof. It reads the repository at revision `77c3a9c`, leanVM's formalization at `8d96fc4` and the guest source that formalization transcribes. Nothing here is checked by Lean. Each claim is marked as proved on paper, sketched, or guessed.

## Answers in short

1. **Design A is proved.** Hashing $\rho \,\|\, x$ with the present Keccak-256 and putting $\rho$ into the three sponge seeds has, in the random-permutation model with $S$ bits of advice, the same bounds for the five games as design B up to lower-order terms: twice the present bound without advice, plus an advice term $\alpha_A(S,q) = (24(S+512)q + 6)\cdot 2^{-256} + (24(S+512)+9)\,q^2 \cdot 2^{-512}$, with $q$ all permutation calls of the game. The proof is one lemma (S1): a chain that starts at a call containing the salt meets a preset edge only if a 512-bit capacity repeats, so the game with preset edges is the game without advice up to $2P_0 \cdot 2^{-256} + (2qP_0 + 4q^2)\cdot 2^{-512}$. At $S = T = 2^{64}$ the bound for awareness and witness is $2^{-63}$ for both designs; the advice terms are $2^{-123.4}$ for A and $2^{-124.4}$ for B. Design A is not weaker.
2. **Variants.** The salt as a capacity value of the initial state (a keyed IV) has the same proof with $P_0 \cdot 2^{-256}$ in place of $2P_0 \cdot 2^{-256}$ and costs no permutation call; it is the construction of the published salted-sponge theorem, and it is no longer Keccak-256. The salt as a prefix of whole blocks has the proof of design A, costs no call per hash once the state after the prefix is computed, and is Keccak-256 of a longer string. All three change the same guest functions, namely every function with a hash call on salted data; they differ in how much of each call changes and in what the dependency's hash layer has to restate.
3. **What must be salted.** With the guest's code unchanged the salt can enter through the seed, and then every proof transcript and every statement digest is salted in the sense of design A, at no cost. Nothing recovers binding of the DA tree or of a proof's Merkle trees without changing the guest's hash calls on them: the opening is seen only inside the guest, and every value computed outside it is known to the adversary before it chooses the opening. For DA this is a counterexample for every salt and every rule for the challenge (proposition S4). For a proof's trees I have no counterexample of that strength; the transfer to preset edges gives no bound, and stored words under one root multiply the candidates (sketch). The hash calls that must change are the commit-then-challenge ones: proof Merkle leaves and nodes, DA cells and nodes.
4. **Recommendation.** Design S: the published salt enters the seed the guest already reads, and inside the guest the seed keys the hash calls on Merkle and DA data as a prefix of two blocks, with the state after the prefix computed once per execution. It has the theorem of design A (theorem S3, with an advice term of the same form), costs no permutation call per hash, keeps Keccak-256, keeps one bytecode for all salts, and leaves the transcript code of the guest untouched. In leanVM's per-function proofs it redoes the functions that hash Merkle and DA data, about 13,000 lines by my count against 68,000 for design A and most of 234,000 for design B, and changes call sites in their callers.

## 0. Notation and the transfer

$\pi$ is a permutation of $\{0,1\}^{1600}$, 25 lanes of 64 bits, and $N = 2^{1600}$. For a state $s$, $\mathrm{cap}(s)$ is its lanes 17 to 24, 512 bits. Keccak-256 XORs a block of 136 bytes into lanes 0 to 16 and keeps $\mathrm{cap}$; the duplex of the transcript overwrites lanes 0 to 15 and keeps lanes 16 to 24, so it keeps $\mathrm{cap}$ as well. $H$ is Keccak-256 over $\pi$ and $\rho$ is the salt, 256 bits.

The model is that of [NUB18, pp. 7–8]: an unbounded first stage sees all of $\pi$ and writes $S$ bits, a second stage with these bits makes at most $T$ queries to $\pi$ and $\pi^{-1}$, and a challenger with its own queries decides a win. The salt is drawn by the challenger after the first stage. $q$ is the number of queries of the second stage and the challenger together.

[NUB18, Theorem 1, part 2, p. 9] says: if every attacker wins an unpredictability application with probability at most $\varepsilon'$ in the bit-fixing model with $P \ge 6(S + 2\log_2\gamma^{-1})\cdot q$ preset edges, then every attacker with $S$ bits of advice wins with probability at most $2\varepsilon' + 2\gamma$. I checked the statement in the paper; $q$ is its combined query complexity. As [SD] does, I take $\gamma = 2^{-256}$ and $P_0 = \lceil 6(S+512)\,q \rceil$, and I prove bit-fixing bounds for every preset list and for a second stage that knows the list.

The bounds without advice that this note builds on are the repository's bounds in leanVM's random-permutation model. Each has the form $\varepsilon^{\mathrm{rom}}(Q) + Q'^2 \cdot 2^{-508}$, where $\varepsilon^{\mathrm{rom}}$ is the bound in the model with two independent random functions for the hash and the duplex call, $Q$ counts oracle queries, and $Q'$ counts permutation calls. The second term is the dependency's transfer theorem `transfer2`, which I read: it is stated for any honest part before the adversary, any adversary with $\pi^{\pm 1}$, any honest part after it that follows the duplex discipline, any event, and any initial state of the sponge.

## 1. Design A, proved

### 1.1 The design

As in [SD, section 1.2]: wherever the protocol hashes $x$ it hashes $\rho \,\|\, x$ with Keccak-256, and $\rho$ is written into lanes 8 to 11 of the three seed inputs (the proof's, the batching's, the DA challenge's), which are zero at present. Nothing else changes.

The first permutation call of a hash then has $\rho$ in lanes 0 to 3 and zero capacity, and each seed call has $\rho$ in lanes 8 to 11 and zero in lanes 16 to 24. Let

```math
I_\rho \;=\; \{\, s : \mathrm{cap}(s) = 0 \ \text{and (lanes 0 to 3 of } s \text{ are } \rho \ \text{or lanes 8 to 11 of } s \text{ are } \rho) \,\}.
```

Every chain of calls that the protocol makes starts in $I_\rho$, and each later call of the chain has the capacity of the answer before it.

### 1.2 Lemma S1: chains from the salt do not meet preset edges

**Statement.** Fix a consistent list $E_0$ of at most $P_0$ edges and let $\pi$ be uniform among the permutations that contain it. Let $I$ be a random set of states, drawn independently of $\pi$, with $\Pr[x \in I] \le p$ for every fixed state $x$ and $|I| \le \eta N$. An algorithm that knows $E_0$ and $I$ makes at most $q$ queries to $\pi^{\pm 1}$, with $P_0 + q \le N/2$. Call a forward query $s$ *tainted* if $s \in I$, or if $\mathrm{cap}(s) = \mathrm{cap}(y)$ for the answer $y$ of an earlier tainted forward query. In the *isolated* experiment a tainted forward query is answered by a uniform permutation $\pi''$, sampled lazily and independent of everything else; an inverse query on a value that $\pi''$ returned earlier is answered by the input that produced it; every other query is answered by a permutation $\pi'$ that is uniform among those containing $E_0$ and independent of $\pi''$. Then the two experiments are identical until an event $\mathrm{Bad}$ of the isolated experiment, and

```math
\Pr[\mathrm{Bad}] \;\le\; p\,P_0 \;+\; \frac{2qP_0 + 4q^2}{2^{512}} \;+\; 2q\,\eta \;+\; \frac{2qP_0 + 6q^2}{N}.
```

**Proof.** Run the isolated experiment and keep four sets: $X_T, Y_T$, the inputs and answers of tainted forward queries so far, and $X_U, Y_U$, the inputs and outputs of the edges of $\pi'$ revealed so far, which contain those of $E_0$ from the start. Taint is monotone: the set of capacities of tainted answers only grows, so a query that is tainted once is tainted later. $\mathrm{Bad}$ is the union of six events.

1. *Preset.* An input of $E_0$ lies in $I$. Probability at most $p\,P_0$, since $E_0$ is fixed before $I$ is drawn.
2. *Capacity.* A fresh tainted answer $y$ has $\mathrm{cap}(y) = \mathrm{cap}(x)$ for some $x \in X_U$. The answer is uniform over at least $N - q$ states and $2^{1088}$ states share a capacity, so the probability is at most $|X_U| \cdot 2^{1088}/(N - q) \le 2(P_0 + q) \cdot 2^{-512}$ per query.
3. *Output of a tainted query.* A fresh tainted answer lies in $Y_U$. At most $(P_0+q)/(N-q) \le 2(P_0+q)/N$ per query.
4. *Output of another query.* A fresh forward answer of $\pi'$ lies in $Y_T$. At most $2q/N$ per query.
5. *Inverse, input.* A fresh inverse answer of $\pi'$ lies in $X_T$. At most $2q/N$ per query.
6. *Inverse, taint.* A fresh inverse answer $x$ of $\pi'$ lies in $I$, or $\mathrm{cap}(x)$ is the capacity of an earlier tainted answer. The answer is uniform over at least $N - P_0 - q$ states, so the probability is at most $2\eta + 2q \cdot 2^{-512}$ per query.

Off these events two invariants hold. First, $X_T \cap X_U = \emptyset$: an element of $X_U$ is a preset input, an untainted forward query or an inverse answer; it was not in $I$ (events 1 and 6, and the definition of untainted), its capacity was not that of an earlier tainted answer (event 6 and the definition; a preset input is there before any tainted answer), and no later tainted answer took its capacity (event 2). So it is never tainted, while every element of $X_T$ is. Second, $Y_T \cap Y_U = \emptyset$, by events 3 and 4 and because an inverse query on a value of $Y_T$ creates no edge of $\pi'$.

Now compare the conditional law of each answer with the real experiment, in which one table holds $X_T \cup X_U$ and $Y_T \cup Y_U$. A fresh tainted query is not in $X_U$ by the first invariant, so in the real experiment its answer is uniform outside $Y_T \cup Y_U$; in the isolated one it is uniform outside $Y_T$, and given that event 3 does not occur the laws agree. A fresh untainted forward query is not in $X_T$ by monotonicity, and the same comparison holds with event 4. A fresh inverse query has, in the real experiment, an answer uniform outside $X_T \cup X_U$, and in the isolated one outside $X_U$; given that event 5 does not occur the laws agree. Repeated queries, queries on preset points and inverse queries on values of $Y_T$ return stored values in both. Summing the six events over at most $q$ queries gives the bound. $\square$

**Consequence.** Take a game whose challenger makes only tainted calls. In the isolated experiment the challenger's calls are answered by $\pi''$, and $\pi'$ with its preset list is independent of $\pi''$. So an adversary without advice in the plain random-permutation model simulates the second stage: it is given $I$, forwards tainted forward queries to its own oracle, answers inverse queries on earlier answers from its table, and answers every other query from a permutation containing $E_0$ that it samples itself. It makes at most as many queries as the second stage and no inverse query. If every adversary without advice wins the game with probability at most $\varepsilon^{\mathrm{plain}}$, the bit-fixing bound is $\varepsilon^{\mathrm{plain}} + \Pr[\mathrm{Bad}]$. The Keccak-256 inputs whose whole chains are in the simulating adversary's log are those whose chains are in the second stage's log and start in $I$.

For design A, $I = I_\rho$, $p = 2 \cdot 2^{-256}$ and $\eta = 2^{-767}$, and the challenger of each game makes only tainted calls by section 1.1.

**Relation to the literature.** This is the argument of [NUB18, Theorem 5, pp. 16–17], which proves collision resistance of a sponge with a uniform capacity IV: its event is that no preset supernode is reachable from the IV, and its bit-fixing bound is $O\big((T+\ell)^2/2^r + ((T+\ell)^2 + (T+\ell)P)/2^c\big)$, the term $(q^2 + qP_0)/2^{512}$ of the lemma. The lemma differs in three ways: the roots are a set of inputs with the salt in the rate, the duplex chains of the transcripts run over the same permutation, and the conclusion is the whole game without advice and not one property. The simulation is that of [RON18, Theorem 17, p. 30] for a salt prefixed to every query of a random function, which costs $P/K$.

### 1.3 Lemma S2: the salted protocol without advice

**Statement.** For every fixed $\rho$, each game of the repository for design A has, in the random-permutation model without advice, the bound of the present protocol, $\varepsilon^{\mathrm{rom}}(Q) + Q'^2 \cdot 2^{-508}$, with $Q'$ counted for hash inputs that are 32 bytes longer.

**Proof (on paper, from the statements of the Lean theorems).** The salted game has the shape `transfer2` asks for: the seed calls absorb a block whose byte 135 is zero into the zero state, which is the duplex discipline, and $\rho$ sits in rate lanes. So the game is within $Q'^2 \cdot 2^{-508}$ of the game with two random functions $H$ and $F$. There the protocol calls $H$ only on inputs with the prefix $\rho$, so it is the present protocol over the random function $H'(x) = H(\rho \,\|\, x)$ with seeds that still have zero capacity and still name the statement, which is what the dependency's random-oracle theorem asks of a seeding ([SF, section 2], fields `cap0` and `inj`). An adversary with $H$ is simulated by one with $H'$ that answers queries without the prefix by its own coins. The byte layouts that the random-oracle proofs read are those of $x$, not of $\rho \,\|\, x$. $\square$

I did not restate the repository's theorems for the salted protocol in Lean, and the lemma rests on [SF]'s reading that the random-oracle layer takes the hash's answers as a parameter.

### 1.4 Theorem S3: the five games with advice

**Statement.** For design A, for an adversary with $S$ bits of advice and $T$ queries that outputs $N$ records, each game of the repository is won with probability at most

```math
2\,\varepsilon^{\mathrm{rom}}(Q) \;+\; 2\,Q'^2 \cdot 2^{-508} \;+\; \alpha_A(S, Q'), \qquad \alpha_A(S,q) = \big(24(S+512)\,q + 6\big)\cdot 2^{-256} + \big(24(S+512) + 9\big)\,q^2 \cdot 2^{-512},
```

for $q, S \le 2^{250}$, where $\varepsilon^{\mathrm{rom}}$ is $Q \cdot 2^{-128} + 9Q^2 \cdot 2^{-256}$ for awareness and witness together with $Q = T + 12674N$, $17Q \cdot 2^{-191} + 5Q^2 \cdot 2^{-256}$ for the batching, $Q \cdot 2^{-178} + 65Q^2 \cdot 2^{-256}$ for membership with $Q = T + 263171N$, and $5(T + cN)^2 \cdot 2^{-256}$ with $c \in \{1, 6, 2\}$ for the three collision games. The list in the awareness and witness games is the set of inputs $x$ such that the whole chain of $\rho \,\|\, x$ is in the adversary's online log.

**Proof.** By lemma S1 and its consequence the bit-fixing bound is the bound without advice plus $\Pr[\mathrm{Bad}] \le 2P_0 \cdot 2^{-256} + (2qP_0 + 4q^2) \cdot 2^{-512} + q \cdot 2^{-765}$ at $q = Q'$, the last term covering the lemma's terms in $\eta$ and $1/N$. By lemma S2 the bound without advice is $\varepsilon^{\mathrm{rom}}(Q) + Q'^2 \cdot 2^{-508}$. The transfer of section 0 doubles the sum and adds $2 \cdot 2^{-256}$; with $P_0 \le 6(S+512)q + 1$ and $8q^2 + 4q + q\cdot 2^{-252} \le 9q^2$ this is the statement. $\square$

**Against design B.** [SD, Theorem 3] has $2\varepsilon^{\mathrm{rom}}(Q) + 8Q_*^2 \cdot 2^{-256} + \alpha(S, Q_*)$ with $\alpha(S,q) = (12(S+512)q + 4q + 5)\cdot 2^{-256}$. The main term is the same. Design A's advice term is twice design B's in its leading part, because the salt sits at two positions and a preset edge can aim at either; it has one more term, in $2^{-512}$, which is the price of chains that do not carry the salt. Design A keeps the capacity of the present constructions, so it has $2Q'^2 \cdot 2^{-508}$ where design B has $8Q_*^2 \cdot 2^{-256}$.

**At $S = T = 2^{64}$ and one record.** $P_0 \approx 2^{130.6}$. Awareness and witness: $2^{-63}$ for both designs, to within a factor $1 + 2^{-59}$. Advice terms: $\alpha_A \approx 2^{-123.4}$, of which the part in $2^{-512}$ is $2^{-315}$; $\alpha \approx 2^{-124.4}$. So design A loses nothing that can be seen at these resources.

### 1.5 The four local games

[SD, section 4] states the theorem for the fixed Keccak as a reduction to four games in which the adversary supplies its own list or opening (CR, ZT-P, ZT-B, ZT-M), and bounds them in section 3.5. For design A the same bounds hold with the same route as theorem S3, and I state them without repeating the arguments.

- Lemma S1 takes each game to the game without advice, and `transfer2` takes that to the game with two random functions, at $Q'^2 \cdot 2^{-508}$. Both steps are for any event of the output and the challenger's answers, so they do not need the list to be the log.
- In the model with two random functions the arguments of [SD, section 3.5] apply with the *link* of an answer read as the 256-bit digest for a hash call and as lanes 16 to 24, 576 bits, for a duplex call. The collision event has probability at most $7Q^2 \cdot 2^{-256}$ with $Q$ the oracle queries; order, uniqueness and stability hold off it; and the charging lemma [SD, Lemma 4] holds because consecutive duplex calls of a chain are linked by a fresh capacity.

So with $q = Q'$:

```math
\begin{aligned}
U^A_{\mathrm{CR}} &= Q^2 \cdot 2^{-256} + 2Q'^2 \cdot 2^{-508} + \alpha_A, &
U^A_{\mathrm{P}} &= 2Q \cdot 2^{-128} + 14\,Q^2 \cdot 2^{-256} + 2Q'^2 \cdot 2^{-508} + \alpha_A, \\
U^A_{\mathrm{B}} &= 34\,Q \cdot 2^{-191} + 14\,Q^2 \cdot 2^{-256} + 2Q'^2 \cdot 2^{-508} + \alpha_A, &
U^A_{\mathrm{M}} &= 2(2^{14}-1)\,Q \cdot 2^{-192} + 14\,Q^2 \cdot 2^{-256} + 2Q'^2 \cdot 2^{-508} + \alpha_A.
\end{aligned}
```

Status: the two transfer steps are proved above; the bounds in the two-oracle model are [SD]'s proofs read at a different link, which I went through for CR and ZT-M and take as a sketch for ZT-B and ZT-P. The reduction [SD, Theorem 5] and its corollary are unchanged, with these bounds in the hypothesis.

## 2. Variants between A and B

All variants below have the proof of section 1; what changes is the set $I$ in lemma S1, what the hash is called, and what a hash call looks like in the guest. The guest computes a hash as a sequence of `KECCAK` instructions, each of which names the cells of its message and the cells of its capacity; the first instruction of a hash names a run of zero cells as its capacity.

**V1, the salt in the capacity (a keyed IV).** The initial state of every hash and the input of every seed call has $\rho$ in lanes 21 to 24 and zero in lanes 17 to 20; padding and rate are the present ones.

- *Proof.* Lemma S1 with $I = \{s : \text{lanes 17 to 20 are zero and lanes 21 to 24 are } \rho\}$, so $p = 2^{-256}$ and $\eta = 2^{-512}$: the advice term is $(12(S+512)q + 4)\cdot 2^{-256}$ plus the same term in $2^{-512}$, the leading part of design B's. Lemma S2 needs `transfer2` at a nonzero initial state, for which it is stated, and a seeding whose capacity is that of the initial state and not zero, which the dependency's random-oracle layer does not have at present ([SF, section 2], `cap0`). This is the construction of [NUB18, Theorem 5], with 256 of the 512 capacity bits random and a 256-bit output. Proved on paper to the same level as design A.
- *Guest.* No permutation call more. Every first instruction of a hash names the salt's cells as its capacity in place of the zero run, and the seed call does the same. The byte layout of every message is the present one.
- *Outside the guest.* The hash is not Keccak-256: it needs a sponge with a chosen initial state.

**V2, the salt as a prefix of whole blocks.** Hash $\rho \,\|\, 0^{k} \,\|\, x$ with Keccak-256, the prefix filling one block pair (272 bytes), and seed as in design A.

- *Proof.* It is design A with a longer prefix: lemma S1 with the same $I_\rho$, lemma S2 as it stands. Proved as design A.
- *Guest.* The calls on the prefix are the same for every hash, so the state after them is computed once per execution, two permutation calls, and every hash continues from it. A hash then costs the permutation calls it costs now. Its first block is XORed into that state, one XOR instruction per message cell, where it is now written into a zero state. A prefix of one block pair keeps each later block at the cell positions it has now, which the guest language's hash continuation requires.
- *Outside the guest.* The hash is Keccak-256 of a prefixed string, so the dependency's hash layer is used as it is ([SF, section 2], case A).

**Design A proper, the salt inside the first block.** One permutation call more for a hash whose length crosses a block boundary. A Merkle node (96 bytes) and a DA cell (2080 bytes, 16 calls) do not; a level-0 leaf of a proof does: it is 512 bytes, four calls, and becomes 544 bytes, five calls. In the guest the cells of every message shift by two.

| | proof | advice term, leading part | calls per hash | a hash call in the guest | hash |
|---|---|---|---|---|---|
| A, prefix in the first block | section 1 | $24(S+512)q \cdot 2^{-256}$ | at most one more | message cells shift by two | Keccak-256 |
| V1, keyed IV in the capacity | section 1 with one root pattern | $12(S+512)q \cdot 2^{-256}$ | same | capacity operand of the first instruction | not Keccak-256 |
| V2, prefix of a block pair | section 1 | $24(S+512)q \cdot 2^{-256}$ | same, two per execution | first block XORed into a computed state | Keccak-256 |
| B, salt in every call ([SD]) | [SD] | $12(S+512)q \cdot 2^{-256}$ | same for nodes and cells | every permutation call, the duplex included | new chained hash |

**Which hash calls of the guest change.** For A, V1 and V2 the set is the same: every hash call on salted data. In the guest source these are the Merkle node calls of the path walk and of the cap check, the leaf hash of a query, the statement digest, the claim-list digests and their child variants, the DA cell hash, the DA node calls, the DA-claim digest, and the seed call of a child's transcript; the batching seed is a constant of the bytecode. The duplex calls of the transcripts do not change in any of the three. In leanVM's per-function proofs these functions are in the families that [SF, section 3] counts at about 68,000 lines. So the variants do not differ in which functions are proved again. They differ in how much of each function changes, which I rank V1, then V2, then A from least to most, by reading the guest language's description and without testing it.

## 3. What must be salted

### 3.1 What the unchanged guest already salts

The guest reads its Fiat–Shamir seed as a hint, puts it first in every statement digest, and seeds each child's transcript with it and the child's public input ([SF, section 3]; in the guest source, the seed call of the child verifier absorbs the seed's two cells and the public input's two cells into the zero state). So if the seed is $\sigma = H(\rho \,\|\, \text{tag} \,\|\, \text{bytecode})$, with no change to the guest:

- every statement digest is $H(\sigma \,\|\, \cdots)$, a hash with a prefix that depends on the salt;
- every proof transcript starts at a call with $\sigma$ in lanes 0 to 3 and zero capacity.

**These are salted in the sense of lemma S1, with one more term.** Let the challenger compute $\sigma$ before the adversary runs and add $J_\sigma = \{s : \text{lanes 0 to 3 of } s \text{ are } \sigma,\ \mathrm{cap}(s) = 0\}$ to the root set. The chain of $\sigma$ starts in $I_\rho$, so in the isolated experiment $\sigma$ is the digest of a fresh answer, and at that time the only edges of $\pi'$ are the preset ones: a preset input lies in $J_\sigma$ with probability at most $P_0 \cdot 2^{-256}(1 + 2^{-1000})$. The rest of the proof of lemma S1 does not use that $I$ is fixed at the start. So statement-digest collisions have the bound of theorem S3 and every challenge of a proof transcript is the answer of a tainted call. Proved, as a corollary of lemma S1.

**What the seed does not reach** is listed in [SF, section 3]: the Merkle leaves and nodes of a proof, the claim-list digests, the DA-claim digest, the DA tree, and the batching seed.

### 3.2 Two kinds of hash use

The unsalted calls are of two kinds, and the salt is needed for different reasons.

- **Commit, then challenge.** A root is absorbed, a challenge is computed, and data under the root is opened afterwards: a proof's Merkle trees, and the DA tree with its membership challenge. A stored collision here is not shown in the output. The adversary lists and opens one version, the one that suits the challenge.
- **Naming.** A digest stands for data and no opening follows a challenge: the claim-list digests inside a statement, the DA-claim digest. A stored collision here is shown in the output: the extracted tree contains both inputs, and the collision game is won.

The present theorem has the collision game in its event. So for the naming digests an unsalted hash leaves the theorem true, with a collision that anyone can check as the excluded case. For the commit-then-challenge trees it does not, and that is where the hypothesis of the present theorem fails.

### 3.3 Proposition S4: nothing outside the guest repairs the DA tree

**Statement.** Consider any system in which the node that opens a DA claim runs the present guest code on the matrix: it reads the challenge $z$ as a hint, computes the root $R$ of the matrix with unsalted Keccak-256, tests every row at $z$, and publishes the digest of $(R, z)$ in its statement. Let the challenge be computed by any rule from $R$, the salt, and any values that exist before that node's execution. Then in the random-permutation model there are 2176 bits of advice, which exist with probability at least $1 - e^{-64} - 2^{-43}$ over the permutation by the count of advice.md, and an adversary making the queries of hashing two rows and of the rule, such that for every salt the node's execution is valid while its matrix has a row that is not a codeword. With more advice, about $2^{18.1}$ bits and a stored row, the adversary can also arrange that no opening of the root it knows consists of codewords (sketch).

**Proof.** The advice is that of [advice.md](advice.md), section 3: cell differences $u, v$ with $H(0) = H(u) = H(v) = H(u+v)$ for the zero cell. The rows whose cells are elements of $\{0, u, v, u+v\}$ form a space over $\mathbb{F}_2$ of dimension 256 with one Merkle root. The adversary computes $R$ from the zero row and any further rows, then $z$ by the rule, which it can do because every input of the rule exists before the opening node runs. The test at $z$ is $\mathbb{F}_2$-linear with values in $\mathbb{F}_{2^{192}}$, so the rows of the space that pass it form a subspace of dimension at least 64. The adversary gives the node a passing row that is not the zero row; such a row is not a codeword because its weight is at most 2176 symbols and the code's distance is 16385. The guest's checks on the matrix all hold, so the execution is valid. $\square$

**The sketch for the last claim.** Take a base row at distance more than 2176 symbols from the code and, for each of its 128 cells $c_i$, differences with $H(c_i) = H(c_i + u_i) = H(c_i + v_i) = H(c_i + u_i + v_i)$. The count of advice.md is for the zero cell; I expect it to carry over to a fixed cell and did not recheck it. No row of the resulting affine space is a codeword, and a row of it passes the test whenever the test's linear map is onto on the space of differences, which has dimension 256 against 192. I did not bound the probability that it is not onto.

**What it shows.** The challenge is a hint of the execution and enters the node's public input, so it exists before the execution; that is what forces the order "challenge, then opening". Re-hashing the root with the salt is one such rule, which is why it does not help ([result-shapes.md](result-shapes.md), section 2). A salted challenge sponge is another. A second, salted commitment handed to the outer verifier is a third, unless the guest checks it against the matrix, which is a change to the guest's hash calls. The tree event, an accepted root with the DA claim not held, follows if the honest prover's proof of a valid execution is accepted; the repository does not prove completeness, so I state that step as an assumption.

**So the DA cell and node hashes in the guest must take the salt.** With them salted, [SD]'s membership proof applies (section 1.5 for design A).

### 3.4 A proof's Merkle trees

**No counterexample of the same strength.** The DA test is one linear equation on a whole row, so a stored space of rows of dimension 256 contains rows that pass it. A proof's query round checks each opened leaf against a value that the rest of the transcript determines. What helps the adversary there is not a space of words under the root but a second codeword under it, which is the next paragraph.

**What stored collisions do give (sketch).** A root does not determine a codeword. At level 0 a leaf holds 64 symbols of 64 bits, 4096 bits, and at rate $2^{-R}$ the codewords whose leaves all have given digests number about $2^{n(4096 \cdot 2^{-R} - 256)}$ for $n$ leaves, which is large for $R \le 3$. So an unbounded first stage can store $L$ codewords under one root, $L$ about $S$ divided by the bits of a message, $2^{42}$ at $S = 2^{64}$ and the smallest stack. Online, each transcript then tests $L$ candidates at once: the adversary commits to the common root, sees the challenges, and continues with a stored word for which they are bad, listing only that word's tree. The list has no collision and the proof has a witness escape. Its success is about $T \cdot L \cdot \delta_1$, where $\delta_1$ is the probability that one fixed invalid word passes the weakest challenge that separates it; I did not compute $\delta_1$ for leanVM's checks; it is at most the density of a challenge group. So this is between no loss and a factor $2^{42}$ on that term. It is not a refutation of a bound with a number, but it shows that the bound would have to depend on $S$ through the number of stored words, which no density theorem of leanVM supplies.

**No proof through preset edges.** In the bit-fixing game the first stage presets edges freely, about $2^{13}$ per word of the smallest stack, so it has $L \approx P_0 \cdot 2^{-13} \approx 2^{117}$ words under one root at $S = q = 2^{64}$. The attack above then succeeds with probability about $\min(1, q L \delta_1)$ divided by the calls of one attempt, and $q L \delta_1 \ge 2^{-11}$ if $\delta_1 \ge 2^{-192}$, the least a test in a field of $2^{192}$ elements can have when it can be passed at all. So the transfer of section 0 gives nothing for an unsalted tree under a salted transcript. A direct bound in the model with advice, by counting how many words under one root $S$ bits can make openable, is the only route I see, and I have no proof of one. Guess: the true loss is the factor $L \approx S/|\text{word}|$ on the per-candidate part of the round error.

**So the leaf and node hashes of a proof's trees must take the salt for a proof to exist today.** With them salted the tree under a root is fixed by online calls, which is what [SD]'s stability step uses.

### 3.5 A salt that the adversary can select costs $S q^2 \cdot 2^{-256}$

Three cheaper ideas put, in place of the one salt, a fresh value that the adversary can choose among $q$: a digest in the rate.

- **Inner nodes unsalted, leaves salted** ([SD, section 1.2]): a node call is linked to the salt through its two child digests.
- **The batching seed left as it is.** Its seed is a constant of the bytecode, and the first value in its rate that depends on the salt is the first child's statement digest, in the second call after the seed.
- **A Merkle key per proof**, derived from the proof's own transcript before the commitment.

In each, lemma S1 needs a further root set for every fresh digest $d$ that the adversary obtains: the inputs that carry $d$ at the given place. A preset or earlier input carries $d$ with probability at most $2(P_0 + q)\cdot 2^{-256}$ per fresh digest, so the lemma gains a term $2q(P_0 + q) \cdot 2^{-256}$, and after the transfer the bound gains about $24(S+512)\,q^2 \cdot 2^{-256}$. At $S = q = 2^{64}$ this is $2^{-59.4}$, above the main term $2^{-63}$. The preset edges can aim at $P_0$ different digests and the adversary gets $q$ tries, where for the one salt it gets one. This is proved as an upper bound for the lemma's event; I did not write the rest of the argument for each of the three, so the resulting bounds are sketches. The term comes from the transfer, in which $P_0$ grows with $q$; I do not claim an attack of that size.

The same count gives the price of leaving the DA-claim digest unsalted while the challenge is salted: a preset pair must contain the fresh challenge, 192 bits, so the collision has probability at most $P_0 \cdot 2^{-192}$, which after the transfer is $2^{-60.4}$ at $S = q = 2^{64}$.

### 3.6 Answer

**There is no design with a proof in which the guest's code is unchanged.** The reason is one sentence: binding against advice means that the adversary cannot know, before the salt, a digest together with two things under it, and for a hash that does not take the salt it can; the only party that sees what is under the digest is the guest, so only a change to what the guest hashes can prevent the choice after the challenge.

**The least that must change** is the guest's hash calls in commit-then-challenge positions: the leaf hash and the node hashes of a proof's trees, and the cell hash and node hashes of the DA tree. The salt can be the seed the guest already reads, so no new input is needed, and the functions between the entry point and these calls pass it down.

**What can stay**, with its price:

- the transcripts' duplex calls and the proof seed: nothing to pay (section 3.1);
- the statement digest: nothing to pay (section 3.1);
- the claim-list digests: their collisions stay in the theorem's event as collisions of the unkeyed Keccak-256, shown in the output; they get no number;
- the DA-claim digest: the same, or $2^{-60.4}$ at $S = q = 2^{64}$ (section 3.5);
- the batching seed: $2^{-59.4}$ at $S = q = 2^{64}$ on the batching game (section 3.5).

## 4. Recommendation

### 4.1 Design S

- **The salt** is $\rho$, uniform, 256 bits, published once after the adversary's program is fixed, as in [SD, section 2].
- **The seed** is $\sigma = H(\rho \,\|\, \text{tag} \,\|\, \text{bytecode})$, computed outside the guest. The guest reads it as it does now, and the outer verifier seeds the root proof with it.
- **Transcripts and statement digests** are the present ones.
- **The keyed hash** is $H_\sigma(x) = H(\sigma \,\|\, 0^{240\text{ bytes}} \,\|\, x)$, Keccak-256 with a prefix of one block pair. The guest computes the state after the prefix once, with two permutation calls, and continues every keyed hash from it.
- **Keyed in the guest:** the leaf and node hashes of a child proof's trees, the DA cell and node hashes, the DA-claim digest, and the claim-list digests. The batching seed is the seed call on $\sigma$ and the label's digest, one permutation call, in place of the constant.
- **Outside the guest:** the prover and the outer verifier use $H_\sigma$ in the same places, and the DA challenge sponge is seeded with a value derived from $\sigma$.
- **Constants of the bytecode that depend on the hash** become values computed from $\sigma$: the batching seed, and the root of a padding blob in the DA tree, which either is computed in the guest (about 2,200 permutation calls in an execution that opens a matrix, against about 2.2 million for a full matrix) or is replaced in leanDA's definition by a fixed digest.

If the work has to be cut further, drop the claim-list digests first and the batching seed second, at the prices of section 3.6.

### 4.2 The theorem it has on paper

**In the random-permutation model with advice,** each of the five games of design S has the bound of theorem S3 with the advice term $\alpha_S(S,q) = \big(12(1+k)(S+512)\,q + 2k + 4\big)\cdot 2^{-256} + \big(24(S+512)+9\big)\,q^2\cdot 2^{-512}$, where $k \le 3$ counts the values derived from $\rho$ that head a chain ($\sigma$, and the two sponge labels if they are derived separately); at $k = 1$ it is $\alpha_A$. Proof: lemma S1 with the root set of states that have $\rho$ in lanes 0 to 3 and zero capacity, for the seed's own hash, and the sets $J$ of section 3.1 for the derived values, each of which costs $P_0 \cdot 2^{-256}$; every call of the challenger is tainted, since each chain starts with $\rho$ or a derived value in lanes 0 to 3 at zero capacity; lemma S2 as stated, because $H_\sigma$ is Keccak-256 on prefixed inputs and all seeds have zero capacity. At $S = T = 2^{64}$ and one record: $2^{-63}$, with an advice term between $2^{-123.4}$ and $2^{-122.4}$. Status: proved on paper, given the Lean bounds without advice and the two readings named in section 1.3.

**For the fixed Keccak,** the reduction of [SD, Theorem 5] and its corollary hold with the family $(H_\sigma, \text{Keccak-f})_\rho$ and the bounds of section 1.5 in the hypothesis. A program holding collisions or proofs computed before the salt does not refute that hypothesis, by theorem S3 for the ideal family.

### 4.3 What it costs in the guest

**Permutation calls.** Two per execution for the prefix state, one per batching, and none per hash: a node is one call, a level-0 leaf four, a DA cell sixteen, as now. The first block of each keyed hash costs one XOR instruction per message cell.

**leanVM's per-function proofs,** by my line counts over the files of each family, grouped by file name:

- *proved again, because a hash call in the function changes:* the Merkle family (783 lines), the query and path-walk part of the opening family (about 10,500 of 13,291), the cell and level part of the DA family (about 1,800 of 9,734); with the optional parts, the claim-list part of the digest family (about 10,200 of 11,093) and the batching part of the main family (about 4,400 of 18,310);
- *changed at call sites only, to pass the prefix state down:* the rest of the opening family, the child verifier (13,735), the rest of the DA family, and the main function;
- *untouched:* every family that drives a transcript (tables, WHIR, the Keccak reduction, GKR, sumcheck, terminal), the statement digest, the transcript primitives, and the signature schemes.

So the functions whose hashing changes are about 13,000 lines without the optional parts and about 28,000 with them, against about 68,000 for design A applied everywhere and most of 234,000 for design B. How much of a caller's proof survives a changed call site is the question [SF] could not settle and I could not either. The generated data and kernel checks are regenerated for the whole guest in every case.

**One bytecode for all salts.** In design S the salt reaches the guest only through its seed, which it reads as an input, and the guest's theorem holds for every seed. In a design that builds salt-dependent constants into the bytecode, as [SD, section 2] proposes for design B, the bytecode is a function of the salt, and a kernel check of one bytecode is a statement about one salt. This is my inference from [SF, section 3]; if it is right, it is a reason for the seed as the salt's carrier in any variant.

**Outside the guest** the changes are those [SF, section 6] lists for its route (b′) with a salted seed, plus the node relation and the single-proof events at the hash $H_\sigma$, which [SF] expects to be an instantiation.

### 4.4 Status

- *Proved on paper here:* lemma S1; the corollary for the seed (section 3.1); theorem S3 given lemma S2; proposition S4 given the advice of advice.md and, for the tree event, completeness of the honest prover.
- *Proved from the statements of Lean theorems, not from their proofs:* lemma S2.
- *Sketched:* the local bounds of section 1.5 for ZT-B and ZT-P; the candidate attack and the preset-edge count of section 3.4; the three bounds of section 3.5; the ranking of the variants by how much of a guest function changes.
- *Guessed:* the true loss of an unsalted proof tree in the model with advice.
- *Not done:* a machine check of anything; a build of a changed guest; $\delta_1$ for leanVM's checks.

## Sources

Page numbers are the printed pages of the ePrint PDFs, which I downloaded and read at the cited places.

- [NUB18] *Non-Uniform Bounds in the Random-Permutation, Ideal-Cipher, and Generic-Group Models.* [ePrint 2018/226](https://eprint.iacr.org/2018/226). Models and definitions pp. 7–8; Theorem 1 p. 9; Theorem 5 p. 16 with its proof on pp. 16–17, including the bit-fixing bound and the event that no preset supernode is reachable from the IV.
- [RON18] *Random Oracles and Non-Uniformity.* [ePrint 2017/937](https://eprint.iacr.org/2017/937). Section 6.1 and Theorem 17 with its proof, p. 30.
- [SD] [salted-design.md](salted-design.md), [SF] [salted-formal.md](salted-formal.md), [advice.md](advice.md), [result-shapes.md](result-shapes.md): notes of this repository. I rely on advice.md for the existence of the cell collisions and did not recheck its counting.

Read in leanVM's sources: the Keccak-256 and duplex definitions, the batching transcript, the statements of the transfer theorem and of the duplex discipline, the fields of the seeding structure, the WHIR ladder parameters, the guest source's hashing functions and entry point, and the description of the guest language's hash instruction.

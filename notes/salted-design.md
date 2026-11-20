# A salted leanVM and its soundness theorems

Research note, 2026-11-20. It follows section 2 of [result-shapes.md](result-shapes.md) and the counterexample of [advice.md](advice.md). It reads the repository at revision `a7edd9a` and leanVM's formalization at `8d96fc4`. Nothing here is checked by Lean. Each claim is marked as proved on paper, sketched, or guessed.

## Answers in short

1. **The design.** Every hash call on data the adversary chooses must take the salt: Merkle leaves and inner nodes of a proof, the statement, claim-list and DA-claim digests, the DA cells and nodes, and the three transcripts (the proof's, the batching's, the DA challenge's). The smallest change is to hash $\rho \,\|\, x$ in place of $x$ and to put $\rho$ in each sponge seed; it costs at most one permutation call per hash and none for Merkle nodes and DA cells, and I have no written proof for it. The change proved here puts $\rho$ into four capacity lanes of every permutation call, with a tag lane; it leaves the protocol unchanged as a protocol over a hash $H$ and a duplex function $F$, costs no call for duplex steps, Merkle nodes and DA cells, and at most $\lceil n/2176 \rceil$ calls more for an $n$-byte hash.
2. **The salt.** It is a uniform 256-bit string fixed after the adversary's program, and it is not derived from the statement. One string published once at deployment suffices; then it is a constant of the two hash functions, what the literature calls a uniform reference string, and nothing else in the protocol changes. The signed message cannot serve in general: it can cover the DA commitment it would salt, block producers influence it, and one tree holds claims on several messages. An adversary that chooses among $n$ candidate salts gains a factor $n$; one that chooses the salt freely gets every stored collision back.
3. **Theorems with advice.** In the random-permutation model with $S$ bits of advice and $T$ online queries, each of the five games of the salted system has the repository's random-oracle bound doubled, plus $8Q_*^2 \cdot 2^{-256}$ and an advice term $(12(S+512)Q_* + 4Q_* + 5)\cdot 2^{-256}$, where $Q_*$ counts all permutation calls. The technique is the transfer to preset edges of [NUB18, Theorem 1], a salt-isolation lemma that turns the salted calls into a random function without advice, and a simulation lemma to the two-oracle model in which the Lean bounds are proved. The DA proof of result-shapes.md is correct as far as I can check. Collisions get a number too, so only awareness stays without one.
4. **The fixed Keccak.** The theorem is a reduction with stated resources: an accepted root with a claim not held and no awareness break gives a win in one of four local games about the salted Keccak functions (collision, and zero-testing for a proof's challenge groups, for the batching and for DA membership), for a program that is the adversary followed by the tree extractor. The hypothesis is that the salted Keccak family is within a factor $\kappa$ of the ideal family on these four games. A stored collision or a stored proof is fixed before the salt, so it does not refute the hypothesis. The price is the extractor's running time inside the budget: about $2^{-55}$ at depth 2 with the present extractor bound, against about $2^{-63}$ if the hypothesis is stated on the tree as in the present theorem.
5. **How slight.** With a salt fixed at deployment: two functions change, constants derived from labels and the bytecode are recomputed once, proof sizes and public inputs stay, and the verifier's 12674 oracle queries stay. DA roots change identifier once. A variant keeps the present DA root next to a salted one and assumes unkeyed collision resistance only for naming the data.
6. **Recommendation.** Adopt the tagged design with a deployment salt, state the tree theorem as the reduction to the four local games plus the awareness assumption, and state the ideal-model theorems with advice as theorems. Proved on paper here: salt isolation, the simulation lemma, the collision bound, the bounds for the three zero-testing games. Sketched: the smallest design, the per-epoch variant. Open: awareness, a class of relations in place of leanVM's three, and a reduction that does not pay for the extractor.

## 0. Notation

$\pi$ is a permutation of $\{0,1\}^{1600}$, read as 25 lanes of 64 bits; at the deployed system it is Keccak-f[1600]. $D = 2^{1600}$ and $K = 2^{256}$. $\rho$ is the salt, 256 bits, four lanes. $E$ is the challenge field of $2^{192}$ elements.

The protocol calls two functions (`Rom.verify hash perm` in leanVM's formalization): a hash $H$ from byte strings to 256-bit digests, at present Keccak-256, and a function $F$ on states, at present Keccak-f, called in a duplex. The duplex input holds up to four waiting scalars in lanes 0 to 15 and the previous state's lanes 16 to 24. All Lean bounds of leanVM and of this repository are proved in a model where $H$ and $F$ are two independent random functions (`KnowledgeSoundnessRom`, `Recursion/Rom/`), and reach the random-permutation model through one transfer lemma (`Common.keccak256_transfer2`, cost $q^2/2^{508}$). I call that model the two-oracle model.

The present uses of the two functions, read from the formalization:

- **Proof Merkle trees.** A leaf digest is $H$ of the leaf's words, an inner node is $H$ of 64 bytes (`openOneWithHash`, `climbWithHash`).
- **Proof transcript.** The IV is $H$ of a version tag and the bytecode, the seed is $F$ of the IV and the public input, and each later challenge is $F$ of the duplex input (`leanVmSeed`, `duplex`).
- **Digests.** The public input is $H$ of the statement's preimage, which holds two claim-list digests and the DA digest; the DA digest is $H$ of the root and the challenge (`statementDigest`, `daClaimDigest`).
- **Batching transcript**, inside the guest: seed $F(H(\text{label}) \,\|\, 0)$, then the duplex (`runBatching`).
- **DA.** A cell digest is $H$ of 2048 bytes, a node is $H$ of 64 bytes, and the challenge is one squeeze of a sponge seeded with $H(\text{label})$ and the root (`commitCellsWith`, `membershipChallengeWith`).
- **Signature verification** hashes with Keccak as well. It is outside this note: the tree theorem's conclusion is that a signature verifies.

## 1. The design

### 1.1 Which calls need the salt

**Every call whose input the adversary chooses and whose output must bind or must be unpredictable.** The refutation in advice.md uses DA cell hashes that absorb nothing fresh. The same holds for a proof's Merkle leaves and nodes. A statement digest that is unsalted lets a stored pair of statements with one digest be used at every salt. A transcript that is unsalted lets a stored transcript prefix with a known challenge be reused, as in the stored batching solution of the docstring of `RecursionStatement/Aggregation.lean`. So the list is: proof Merkle leaves and nodes, the statement, claim-list and DA-claim digests, DA cells and nodes, and the three transcripts.

Label hashes and the bytecode IV have inputs the adversary does not choose in the tree theorem, where the program is the guest. They can stay constants. Salting them as well keeps the protocol identical over $(H, F)$, which is what section 3 uses.

### 1.2 Design A, the smallest change: prefix and seed

Hash $\rho \,\|\, x$ wherever the protocol hashes $x$ with Keccak-256, and write $\rho$ into lanes 8 to 11 of each of the three sponge seed inputs, which are zero at present (`seedInput`). The permutation-call layout does not change.

**Cost.** An $n$-byte hash takes $\lfloor (n+32)/136 \rfloor + 1$ calls in place of $\lfloor n/136 \rfloor + 1$: at most one more, none for a 64-byte node (96 bytes, one block) and none for a 2048-byte DA cell (16 calls both ways). Duplex calls are unchanged.

**Status: a guess, with the technique that should prove it.** Prefixing does not make the salted calls a separate oracle: after the first block of a hash, and after the seed of a transcript, a call's input is a rate part chosen by the adversary and a capacity part from the previous answer, with no salt in it. In the model with preset edges the argument has to show that a chain starting at a salted call does not reach a preset edge. A fresh answer's capacity, 512 bits for the hash and 576 for the duplex, meets one of $P_0$ preset inputs with probability about $P_0/2^{512}$, so I expect the bound of section 3 with one more term of order $P_0 Q_*/2^{512}$. This is the supernode-graph argument of [NUB18, Theorem 5, p. 16], which proves collision resistance of a sponge with a random capacity IV, with the bound $\widetilde O(S(T+\ell)^2/2^c + (T+\ell)^2/2^r)$ for full-rate output. It does not cover a prefix in the rate, a 256-bit output, or the duplex, and I have not written the proof.

A still smaller change, salting leaves, cells, digests and seeds but not inner nodes, would lose more: a fresh pair of child digests completes one of $P_0$ preset node inputs with probability about $P_0/2^{256}$ per call, which gives a term of order $S\,Q_*^2/2^{256}$, at $S = Q_* = 2^{64}$ already as large as the main term. I do not recommend it.

### 1.3 Design B, the change proved here: the salt in every permutation call

Every permutation call of the protocol has the form

```math
W_\rho(B, \tau, c) \;=\; \pi\big(B \,\|\, \tau \,\|\, c \,\|\, \rho\big),
```

with a payload $B$ in lanes 0 to 15 (128 bytes), a tag word $\tau$ in lane 16, a chaining value $c$ in lanes 17 to 20 (256 bits) and the salt in lanes 21 to 24. The salt sits in lanes that are capacity lanes of both present constructions.

**The duplex function.** $F_\rho(s) = W_\rho(s_{0..15}, \tau_D, s_{17..20})$ with a fixed tag $\tau_D$. In words: before each permutation call of a duplex, lane 16 is overwritten with the tag and lanes 21 to 24 with the salt. The challenge is lanes 0 to 2 of the answer as now, and the next call chains through lanes 17 to 20 of the answer.

**The hash.** $H_\rho(m)$ splits $m$ into blocks $B_0, \dots, B_{n-1}$ of 128 bytes, $n = \max(1, \lceil |m|/128 \rceil)$, the last padded with zeros. With $c_{-1} = 0$, $c_i$ is lanes 0 to 3 of $W_\rho(B_i, \tau_i, c_{i-1})$, and the digest is $c_{n-1}$. The tag $\tau_i$ holds a hash tag different from $\tau_D$ (8 bits), the block index $i$ (32 bits), a bit that says whether the block is the last, and for the last block its length in bytes (8 bits, zero otherwise). The map from $m$ to its sequence of (block, tag) pairs is injective.

**The protocol** is the present one with $H_\rho$ for Keccak-256 and $F_\rho$ for Keccak-f in the duplex, in all uses of section 0, labels and the bytecode IV included. Byte strings hashed, duplex inputs and the verifier program are unchanged.

**Cost in permutation calls.** A duplex step costs one call, as now. A 64-byte Merkle node costs one call, as now. A 2048-byte DA cell costs 16 calls, as now. An $n$-byte hash costs $\max(1, \lceil n/128 \rceil)$ calls against $\lfloor n/136 \rfloor + 1$, at most $\lceil n/2176 \rceil$ more; the bytecode IV, 493448 blocks at present, becomes about 524300. The verifier's count of oracle queries, 12674 per proof (`leanVmQueryBound_eq`), does not change, because the calls of $H$ and $F$ are the same.

**What is given up.** The duplex chains through 256 bits where it now keeps 576, and the hash through 256 where the sponge keeps 512. The bounds below have $Q_*^2 \cdot 2^{-256}$ where the present ones have $Q'^2 \cdot 2^{-508}$; the present ones already have terms $9Q^2 \cdot 2^{-256}$ from digest collisions.

**Why the prefix warning of result-shapes.md does not apply.** There the salt is a prefix of the bytes a sponge hashes, so later permutation calls do not contain it. Here each permutation call contains it, so the salted calls are the restriction of $\pi$ to a set of inputs fixed by $\rho$, which is the situation of lemma 1.

## 2. The salt

**What it is.** A 256-bit string, uniform and independent of the adversary's program. In the model with advice: drawn after the advice is fixed.

**Who fixes it and when.** Two modes are possible.

- **Deployment salt.** One string, published once by a public process whose output cannot be known before, such as a beacon value at a date fixed in advance. It is then a constant of $H_\rho$ and $F_\rho$. The adversary's program is everything written before the publication; all work after it is online work and is counted in $T$ or in the budget $t$. Constants that depend on the salt (the bytecode IV, the label hashes, the batching seed) are computed once and built into the guest, as the present constants are.
- **Epoch salt.** A fresh string per epoch from a beacon. It bounds online work by the epoch, which the theorems do not need: their main term is $T \cdot 2^{-128}$, and $T$ since deployment stays far below $2^{128}$. It has costs the deployment salt does not have (section 5).

**How it reaches every node.** With a deployment salt it is a constant of the guest program, so every node of a tree runs the same salted functions; the guest program is bound to its proofs as now, through the seed in the statement's preimage and the deferred claim on the bytecode that the outer verifier checks. I read this off the statement definitions (`statementPreimage`, `RootAccepted`) and did not read the guest code. With an epoch salt the program must not depend on it, so it becomes part of the public input: a node's public input is the pair of $\rho$ and the statement digest, the guest reads $\rho$ from it and requires each child's public input to carry the same $\rho$, and the outer verifier supplies $\rho$ at the root. A witness-supplied salt would not do: a node proved under a salt of the adversary's choice is open to stored collisions for that salt.

**Can it be the signed message.** In general, no, for three reasons.

- A message that covers the DA data, as a block root does, cannot salt the commitment to that data: the commitment would have to exist before the message that determines it. This is the circularity result-shapes.md warns of, and it holds for any value computed from the statement.
- One statement lists claims on several messages (`NodeClaims.xmss` pairs each key with its message), and a tree has one salt.
- A block producer chooses among many messages. The theorem needs a salt the adversary cannot steer.

For a tree of signature claims on one message that is uniform given the adversary's program, the message could be the salt. That is the premise of the present theorem, and with it the "carries the message" bookkeeping of that theorem would go, but the three objections remain for the general case. I recommend a salt that is independent of statements.

**What the theorem needs of it, and what influence buys.** Lemma 1 uses the salt's distribution in one place: the probability that a preset edge carries it. If the salt has min-entropy $k$ given the advice, the term $P_0/2^{256}$ becomes $P_0/2^{k}$ and nothing else changes. If the adversary chooses the salt among $n$ candidates that are each uniform, a union bound over the candidates multiplies every bound by $n$. If the adversary chooses the salt, the theorem says nothing, and the program of advice.md with collisions stored for that salt succeeds.

## 3. Theorems in the random-permutation model with advice

### 3.1 The model and the transfer

The model is that of [NUB18, pp. 7–8]: $\pi$ is uniform, an unbounded first stage reads all of $\pi$ and writes $S$ bits of advice, and a second stage with the advice makes at most $T$ queries to $\pi$ and $\pi^{-1}$. A game is a challenger that draws $\rho$ after the first stage, gives it to the second stage, receives its output and decides a win, with its own queries to $\pi$. $q$ is the number of queries of the second stage and the challenger together.

[NUB18, Theorem 1, part 2, p. 9] says: if every attacker wins a game with probability at most $\varepsilon'$ in the bit-fixing model, where the first stage fixes at most $P_0$ consistent edges and $\pi$ is uniform among the permutations that contain them, and $P_0 \ge 6(S + 2\log_2 \gamma^{-1})\,q$, then every attacker with $S$ bits of advice wins with probability at most $2\varepsilon' + 2\gamma$. I take $\gamma = 2^{-256}$ and $P_0 = \lceil 6(S + 512)\,q \rceil$. The bit-fixing bound must hold for every preset list and for a second stage that knows the list.

### 3.2 Lemma 1: salt isolation

**Statement.** Fix a consistent list of at most $P_0$ edges and let $\pi$ be uniform among the permutations containing it. Let $\rho$ be uniform and independent, and let an algorithm that knows $\rho$ and the list make at most $q$ queries to $\pi^{\pm 1}$, with $P_0 + q \le D/2$. Call a forward query *salted* if its input ends with $\rho$. Consider the *isolated* experiment in which salted forward queries are answered by a uniform function $R$ from $\{0,1\}^{1344}$ to $\{0,1\}^{1600}$, all other queries by a permutation $\pi'$ drawn as above and independent of $R$, and an inverse query on a value that $R$ returned earlier by the salted input that produced it. Then the two experiments are identical until an event Bad of the isolated experiment, and

```math
\Pr[\mathrm{Bad}] \;\le\; \frac{P_0 + 2q}{2^{256}} + \frac{3q^2 + q P_0}{2^{1600}} .
```

**Proof.** Sample both experiments lazily, query by query, and compare the conditional laws of the answers. Bad is the union of four events.

1. *A preset edge has a salted input.* The list is fixed before $\rho$ and has at most $P_0$ inputs, so this has probability at most $P_0/K$.
2. *A fresh inverse answer is a salted input.* In the isolated experiment the answer is uniform over the inputs $\pi'$ has not used, at least $D - P_0 - q$ of them, and $D/K$ inputs are salted, so the probability is at most $(D/K)/(D - P_0 - q) \le 2/K$ per query. In the real experiment the same event has probability no larger, because the salted inputs already queried are excluded there. Given that the event does not occur, both answers are uniform over the unused inputs that are not salted.
3. *A fresh answer of $R$ is a value already in use*: an output of a preset edge, an earlier forward answer, or a value submitted to an inverse query. At most $P_0 + q$ values are in use, so the probability is at most $(P_0 + q)/D$ per query. Given that it does not occur, the answer is uniform over the unused outputs, as in the real experiment.
4. *A fresh forward answer of $\pi'$ equals an earlier answer of $R$.* The probability is at most $q/(D - P_0 - q) \le 2q/D$ per query. Given that it does not occur, the answer is uniform over the outputs unused in the real experiment.

Off these events every answer has the same conditional law in both experiments, and repeated queries return stored answers in both. Summing over at most $q$ queries gives the bound. $\square$

**Consequence.** In the isolated experiment $\pi'$ and the preset list are independent of $R$ and of $\rho$, so an algorithm without advice that makes $q$ queries to a random function $R$ can simulate them. So if a game's win is decided by salted calls and every $q$-query algorithm wins it with probability at most $\varepsilon_R(q)$ against a random function, the bit-fixing bound is $\varepsilon_R(q) + \Pr[\mathrm{Bad}]$, and by the transfer every attacker with $S$ bits of advice wins with probability at most

```math
2\,\varepsilon_R(q) + \alpha(S, q), \qquad \alpha(S,q) = \big(12(S+512)\,q + 4q + 5\big) \cdot 2^{-256},
```

for $q, S \le 2^{256}$, where the term over $2^{1600}$ is below $2^{-256}$. Unsalted constants of the protocol, if any are kept, are functions of $\pi'$, so $\varepsilon_R$ must hold for every value of them.

This is the permutation form of the statement for functions in [RON18, Theorem 17, p. 30], where a salt prefixed to every oracle query costs $P/K$. The new part is the inverse queries, event 2.

### 3.3 Lemma 2: from the salted calls to the two-oracle model

Write $H^R$ and $F^R$ for design B's hash and duplex function with $R(B, \tau, c)$ in place of $W_\rho$.

**Statement.** Take a game in which an adversary with oracle $R$ makes at most $q_A$ queries and outputs $o$, and then an honest part computes on $o$ with calls to $H^R$ and with calls to $F^R$ that follow the duplex discipline: each state it passes to $F^R$ has lanes 16 to 24 all zero or equal to those of an earlier answer of $F^R$ to it. Let $Q_*$ be the number of calls to $R$ in the whole game. There is a simulator that answers queries to $R$ with at most one query to $H$ or $F$ each, such that every event of $o$ and of the answers of $H$ and $F$ has, in the game with $(H^R, F^R)$ and in the two-oracle game with the adversary run on the simulator, probabilities that differ by at most $4Q_*^2 \cdot 2^{-256}$.

**The simulator.** It keeps a table of paths, from a pair of a block index and a chaining value to a message prefix, starting with the pair of index 0 and chaining value 0 for the empty prefix, and a table of lifts, from a chaining value to nine capacity lanes, starting with the zero chaining value for nine zero lanes.

- On a hash call $(B, \tau_i, c)$ with a path $p$ for $(i, c)$: if the block is not the last, answer a uniform state $y$ and record the path $p \,\|\, B$ for $(i+1, y_{0..3})$; if it is the last, answer a uniform state whose lanes 0 to 3 are $H$ of the message that $p$, $B$ and the tag's length encode.
- On a duplex call $(B, \tau_D, c)$ with a lift $\kappa$ for $c$: answer $y = F(B \,\|\, \kappa)$ and record the lift $y_{16..24}$ for $y_{17..20}$.
- On any other call, with no path, no lift or a malformed tag: answer a uniform state.

**Proof.** The two games are identical until one of the following events, each counted where its probability is immediate.

1. *A recorded key is already present* in the path or lift table. A new key is 256 uniform bits and the tables hold at most $q_A + 1$ keys: at most $q_A(q_A+1)/2^{256}$ in all.
2. *A recorded key was queried before it was recorded*, as the chaining value of an earlier call that had no path or no lift. At most $q_A$ earlier calls: at most $q_A^2/2^{256}$ in all.
3. *The honest part meets a call the adversary made without its predecessor.* An honest hash chain or duplex chain whose call $j$ the adversary did not make has a chaining value after it that is uniform given the adversary's view, and it equals the chaining value of one of the adversary's calls with probability at most $q_A/2^{256}$: at most $(Q_* - q_A)\,q_A/2^{256}$ in all.
4. *Two answers of $F$ agree on lanes 17 to 20 and differ elsewhere, or an answer has these lanes zero.* Then $F^R$ ignores a difference that $F$ sees. At most $Q_*^2/2^{257} + Q_*/2^{256}$.

Off these events: a message whose whole chain the adversary queried has the digest $H(m)$ in both games; a message or duplex state the adversary did not complete has a fresh uniform answer in both; and each state the honest part passes to $F$ is the lift the simulator used for the corresponding call, because the lift is the capacity of the unique earlier answer with that chaining value. The sum is at most $4Q_*^2/2^{256}$. $\square$

The list of hash inputs that the two-oracle theorems read off the adversary's queries (`transcriptInputs`) is, under the simulator, the set of messages whose whole chain the adversary queried. That is the list the salted extractor reads from a log of permutation queries.

The lemma is the counterpart of `Common.keccak256_transfer2` for design B, with a shorter proof because the tags separate the hash from the duplex and the block index removes length extension. It is a paper proof by the simulation technique of the indifferentiability literature for chained hashes; I have not machine-checked it and the constant is not optimized.

### 3.4 Theorem 3: the five games with advice

**Statement.** For design B with all calls of $H$ and $F$ salted, for an adversary with $S$ bits of advice and $T$ queries that outputs $N$ records, with $Q$ the adversary's queries plus the oracle queries of checking the records and $Q_*$ the permutation calls of the whole game, each game of the repository is won with probability at most

```math
2\,\varepsilon^{\mathrm{rom}}(Q) \;+\; 8\,Q_*^2 \cdot 2^{-256} \;+\; \alpha(S, Q_*),
```

where $\varepsilon^{\mathrm{rom}}$ is the game's bound in the two-oracle model: $Q \cdot 2^{-128} + 9Q^2 \cdot 2^{-256}$ for awareness and witness together with $Q = T + 12674N$, $17Q \cdot 2^{-191} + 5Q^2 \cdot 2^{-256}$ for the batching, $Q \cdot 2^{-178} + 65Q^2 \cdot 2^{-256}$ for membership with $Q = T + 263171N$, and $5(T + cN)^2 \cdot 2^{-256}$ with $c \in \{1, 6, 2\}$ for the three collision games. The list in the awareness and witness games is the set of messages whose chains the adversary's online queries contain.

**Proof.** By lemma 1 the game is, up to $\Pr[\mathrm{Bad}]$, a game against a random function without advice. By lemma 2 it is, up to $4Q_*^2 \cdot 2^{-256}$, the two-oracle game of the unchanged protocol against an adversary of at most $T$ queries, whose bound is $\varepsilon^{\mathrm{rom}}$. The transfer of section 3.1 doubles the sum and adds $2\gamma$. $\square$

**What this rests on.** The values of $\varepsilon^{\mathrm{rom}}$ are the first terms of the bounds in the repository's README, which says that the last term of each is the cost of the transfer to the permutation; I have read the statements (`romSound`, `KnowledgeSoundnessRom`, the files of `Recursion/Rom/`) and not the proofs. The two-oracle theorems are about the protocol over abstract $H$ and $F$, which design B does not change. Two of them name the guest program (the batching's query count and the bound of 16 children), and the guest that computes $H_\rho$ and $F_\rho$ is a different program, so those constants would be established again for it.

**Reading.** At $S = 2^{64}$ bits, $T = 2^{64}$ and $N = 2^{10}$ the bound for awareness and witness is below $2^{-62.9}$: the main term doubles and the advice term is about $2^{-118}$ even at $Q_* = 2^{70}$. For one record it is a knowledge-soundness theorem with a number for one proof of the salted system against adversaries with advice, and leanVM's round-by-round analysis is inside it through $\varepsilon^{\mathrm{rom}}$. Awareness is a theorem here because the list is the log.

### 3.5 The four local games, proved directly

Section 4 states its hypothesis on four games in which the adversary supplies its own list or its own opening. Theorem 3 reads the list off the log, so these games need their own proofs. All four are bounded in the random-function experiment of lemma 1, and then $2\varepsilon_R + \alpha$ applies.

**The collision event.** Call the *link* of an answer its lanes 0 to 3 for a hash call and its lanes 17 to 20 for a duplex call. Let $\mathsf{Col}$ be the event that a fresh answer's link equals the link of an earlier answer, or zero, or one of the 256-bit strings *referenced* by an earlier call's input: its chaining value, the two halves of a 64-byte node payload, the digests that two consecutive absorbed scalars form (at most four per duplex call, one of them with the preceding call of the chain), and the two digests of a seed input. An earlier call references at most five strings, so

```math
\Pr[\mathsf{Col}] \;\le\; \frac{Q_*(6Q_* + 1)}{2^{256}} \;\le\; 7\,Q_*^2 \cdot 2^{-256} .
```

**Collisions (CR).** The adversary outputs byte strings and wins if two different ones have one digest under $H_\rho$; the challenger hashes them. Suppose $m \ne m'$ have one digest. Their last calls have the same link. If the inputs of the last calls differ, two different calls have one link. If they are equal, the block indices, the lengths and the last blocks agree and so do the chaining values before them, and the same alternative holds one block earlier. If all inputs agree down to index 0 the messages are equal. So a win gives two different calls with one link, and $\varepsilon_R \le Q_*^2/2^{257}$. With advice: $Q_*^2 \cdot 2^{-256} + \alpha(S, Q_*)$. Proved.

**Structure off $\mathsf{Col}$.** Three facts hold, each by induction along references. (a) *Order*: if a digest or chaining value referenced by a call is ever the link of a call, that call was made earlier. (b) *Uniqueness*: a digest or chaining value is the link of at most one call. (c) *Stability*: for a digest $r$ referenced at time $\tau$, the set of byte strings and Merkle openings that hash up to $r$ through calls of the final log is the set that does so through calls made before $\tau$; and for a duplex call first made at time $\tau$, the chain of duplex calls behind it, back to a seed call, is unique and was made before $\tau$. For (c): the call that outputs $r$ precedes the reference by (a), each child's call precedes its parent's because the parent's input references the child's digest, and each block's call precedes the next because of the chaining value.

**Lemma 4 (charging at the first call).** Suppose that a win, off $\mathsf{Col}$, gives a duplex call $u$ such that the challenges in question are the challenges of $u$ and of the next $k-1$ calls of its chain, each with no waiting scalar, and they lie in a set $\mathcal{B}_u$ that the log at the first query of $u$ determines and whose measure under uniform challenges is at most $\delta$. Then $\Pr[\text{win}] \le Q_D \cdot \delta + \Pr[\mathsf{Col}]$, with $Q_D \le Q_*$ the number of duplex calls. Proof: at the first query of $u$ its answer is uniform; the next call's input contains the fresh chaining value, so off $\mathsf{Col}$ it was not queried before and its answer is uniform and independent, and so on for $k$ calls. So the event at $u$ has conditional probability at most $\delta$, and the union over first queries gives the bound. $\square$

**Membership (ZT-M), and a referee's reading of the DA proof in result-shapes.md.** The adversary outputs a root and a matrix; it wins if the matrix commits to the root under $H_\rho$, passes the test at the root's challenge, and has a row that is not a codeword. The seed call of the challenge references the root. By stability the tree under the root is fixed at that call, by uniqueness and the injective encoding it fixes one matrix, and for its first row that is not a codeword at most $(2^{14}-1)$ of the $2^{192}$ challenges pass (`card_acceptSet_le`). Lemma 4 with $u$ the seed call gives $\varepsilon_R \le Q_D\,(2^{14}-1)\,2^{-192} + 7Q_*^2 \cdot 2^{-256}$. Proved.

The proof in result-shapes.md is this argument for its own encoding, done directly with preset edges. I checked it step by step and found no error. Step 1 charges $P_0/K$ for a preset edge with the salt and $a/K$ per inverse call, as events 1 and 2 of lemma 1. Step 2 counts at most $3q+2$ values that a fresh digest must avoid, which is right because a commitment call references at most two digests. Step 3 fixes the tree at the first challenge call and charges $a\,\delta_M$ from the past of that call, without conditioning on later events, which is the sound order. Its example ($S \le 2^{32}$, $q \le 2^{40}$, below $2^{-136}$) is correct. Three remarks. Its shape header is not needed when the last block's length is in the tag, because a 2048-byte cell and a 64-byte node then have different last calls. It bounds a record game; the tree event needs in addition a guest that computes the same salted functions. And its bound has $P_0/K$ with $P_0 \approx 6Sq$, the same advice term as $\alpha$.

**Batching (ZT-B).** The adversary outputs the claims of fewer than 17 children and the batching hints; it wins if a batching challenge is bad (`BatchBad`). The batching transcript absorbs the children's cells before the first challenge and each round's two values before that round's challenge, in the clear. For each challenge, let $u$ be its squeeze call: by stability the chain behind $u$ fixes everything absorbed before it, so the bad set, the roots of a nonzero polynomial fixed by that data, is determined at $u$, and its measure is at most `batchingError` $= 17 \cdot 2^{-191}$. Lemma 4 with $k = 1$ gives $\varepsilon_R \le 17\,Q_D \cdot 2^{-191} + 7Q_*^2 \cdot 2^{-256}$. Proved, given the per-challenge density that leanVM's `batchε` states.

**A proof's challenge groups (ZT-P).** The adversary outputs a list $L$ and $N$ pairs of a public input and a proof for the guest program; it wins if $L$ has no collision under $H_\rho$ and some pair has a witness escape on $L$ (`WitnessEscape`). The list is the adversary's and may be shorter than its log. This is the game in the list-decoding regime, with words read through the list.

Let $L'$ be the set of byte strings whose whole chains are in the final log. The challenger hashes $L$, so $L \subseteq L'$, and off $\mathsf{Col}$ there is no collision in $L'$. Take a winning pair and its group from the boundary $h$.

- *The group opens no column.* `EscapeInBadChallenges`, which is stated for any answers of the hash and the permutation, gives a boundary $h'$ of the history read on $L'$, with the same challenges, which are bad on $h'$ (`BadChallenges`). Let $u$ be the first duplex call that belongs to the group, the call that absorbs the proof-of-work nonce when a proof of work precedes the group. The chain behind $u$ fixes the public input, the scalars and the roots absorbed before the group and the earlier challenges, and by stability the words under those roots as $L'$ lists them are the words as the log at the first query of $u$ lists them. The verifier program is deterministic given these, so $h'$ is determined at $u$; a history records a proof of work as an event with its bit count $g$ and not with its answer (`grindBits`). `BadChallengesDensity` bounds the measure of the bad challenges on $h'$, times $2^{-\min(g,64)}$, by $2^{-128}$. The factor is the probability that the proof of work passes: the check is that the low $g$ bits of the answer's first lane are zero (`powOk`). The proof-of-work answer and the group's challenges are the answers of consecutive calls of the chain from $u$, so the set of lemma 4 is the set of tuples whose first entry passes the proof of work and whose other entries are bad on $h'$.
- *The group opens columns and the words are complete on $L$.* Then the words on $L'$ are the same words, the history on $L'$ leaves doom at the same group, and the measure of the challenges that leave doom from a doomed boundary, with the same discount, is at most `roundError` $\le 2^{-128}$ (`leanVmCert_bound`). The opened rows are not absorbed and are fixed by the words and the positions.

Lemma 4 gives $\varepsilon_R \le Q_D \cdot 2^{-128} + 7Q_*^2 \cdot 2^{-256}$. This is a proof on paper that uses two Lean theorems of the repository as stated; I read their statements and not their proofs. One step is taken on trust: `BadChallengesDensity` asks for a reachable boundary and `EscapeInBadChallenges` gives a reachable history of which $h'$ is a prefix, and I did not look up the lemma that a prefix of a reachable history is reachable.

**The four bounds with advice.** With $Q_*$ for $Q_D$:

```math
\begin{aligned}
U_{\mathrm{CR}} &= Q_*^2 \cdot 2^{-256} + \alpha(S,Q_*), &
U_{\mathrm{P}} &= 2Q_* \cdot 2^{-128} + 14\,Q_*^2 \cdot 2^{-256} + \alpha(S,Q_*), \\
U_{\mathrm{B}} &= 34\,Q_* \cdot 2^{-191} + 14\,Q_*^2 \cdot 2^{-256} + \alpha(S,Q_*), &
U_{\mathrm{M}} &= 2(2^{14}-1)\,Q_* \cdot 2^{-192} + 14\,Q_*^2 \cdot 2^{-256} + \alpha(S,Q_*).
\end{aligned}
```

## 4. The theorem about the fixed Keccak

### 4.1 What the literature does at this step

The step is the one where the oracle becomes a function because a proof is verified inside a proof. I read each treatment for what it assumes there.

- **Recursive composition of arguments** [RC12]. The composition theorem (Theorem 6.1, pp. 28–29) takes an argument with adaptive proof of knowledge in the plain or reference-string model: for every polynomial-size prover there is a polynomial-size extractor, for every auxiliary input (Definition 4.3, pp. 21–22). The extractor's size may grow by a polynomial at each level, so the theorem is for constant depth, and deeper trees need assumed bounds on that growth (Remark 6.3, p. 29). On hash-based arguments the paper says that one "could always assume that [the hash-based] protocol, when the random oracle is instantiated with a sufficiently-complicated hash function, is sound", and that this "does not seem to be satisfying, because it strongly depends on the specific construction, and does not shed light on the required properties from such a hash function" (p. 4). *Unsatisfactory here:* the assumption is knowledge soundness of the instantiated argument, which is the conclusion for one node; it is asymptotic; the extractor is not given.
- **Recursion over a holographic hash-based argument** [FRA19]. Section 2.5 (pp. 14–15): "for recursion we now leave this model (by heuristically instantiating the random oracle with a cryptographic hash function)", and "we will assume that there is a secure instantiation of the random oracle for the preprocessing SNARKs produced via Theorem 1 (which, in particular, preserves proof of knowledge)". Its definition replaces the oracle "by a poly($\lambda$)-size uniform random string urs" (Section 11.1, p. 49), and Theorem 11.5 (p. 51) composes any such argument for constant depth. *Unsatisfactory:* the same assumption; and the reference string is in the definition, while the paper does not say where a random string enters the hash that is used.
- **Accumulation** [ACC20]. The paper's "constructions of PCD are heuristic as they involve instantiating the random oracle of certain SNARK constructions with an appropriate hash function" (p. 6); the composition theorem is stated without oracles, from an argument assumed secure in the reference-string model (Section 3.3, p. 18). *Unsatisfactory:* a sentence, not a hypothesis.
- **Folding** [NOVA21]. Assumption 1 (Section 4.2, p. 16): the non-interactive folding scheme "satisfies completeness, knowledge soundness, and zero-knowledge in the standard model when $\rho$ is instantiated with a cryptographic hash function". *Unsatisfactory:* a numbered assumption that is the conclusion for one step.
- **Straightline extractors** [SLE23]. Theorem 5.1 (p. 24) gives a tree no loss in error, $\kappa_{\mathrm{PCD}} \le \kappa_{\mathrm{ARG}}$ at a query budget enlarged by $N \cdot Q$, for an argument that can prove statements about its own oracle. In the random-oracle model such an argument is built by putting the query–answer trace of the proved computation into the proof, where the verifier checks it against the oracle (Theorem 6.5 and Construction 6.8, pp. 31–32). For deployed systems the paper says that this "is tantamount to conjecturing that attacks against [the deployed scheme] are no more effective than attacks against [the idealized one]" (Section 2.3, p. 14). *Unsatisfactory:* the theorem is about proofs that carry a trace growing with the tree, which deployed proofs do not carry; the link is a conjecture in prose.
- **Oracles with structure.** [SLE23, Section 2.2 with Remark 2.2, pp. 11–12] describes three models in which trees are proved without instantiation: an arithmetized random oracle, a random oracle combined with a signature scheme, and a low-degree random oracle. I read only that summary of them. [FRA19, footnote 6, p. 15] says of the second that it "requires embedding a secret in the oracle". *Unsatisfactory:* no hash function has the structure.
- **Why no direct theorem.** [REL24, Theorem 1 (informal), p. 4]: with a random oracle, deterministic time-$t$ computations relative to the oracle have no non-interactive argument whose verifier makes $o(t)$ oracle queries.
- **Zero-testing** [ZT24, Definitions 9–10, p. 27; ZT26, Definition 11, p. 11]. A hash and a commitment have the property for a map $D$ from messages to low-degree polynomials if it is hard to find $m$ with $D(m) \not\equiv 0$ and $D(m)(H(\mathsf{Com}(m))) = 0$. [ZT26, Remark 4, p. 11] defines it for an unkeyed hash and notes that public parameters inside the commitment key it implicitly; Remark 5 says that $D$ must not be able to call $H$, and that $m$ can encode the parameters. [ZT26, Theorem 3, p. 13] derives it from binding in the random-oracle model, with a binding term under a square root as printed. *What is missing for us:* a Merkle commitment, the list-decoding regime, a concrete bound for a keyed family, and the recursion.

### 4.2 The salt as a hash key

**The reading is honest for the salted protocol and not for the present one.** [FRA19] and [ACC20] state recursion for an argument in a uniform-reference-string model. For a hash-based system the only thing that string can be is a key of the hash. leanVM has no such key: its labels and version tag are constants chosen by the designers, they are not drawn after the adversary, and they do not enter Merkle or DA hashing at all. For the reading to be honest the key has to enter where section 1.1 says. With design B and a deployment salt it does, and then the change is a change of the two functions and of nothing else: the salted family $(H_\rho, F_\rho)_\rho$ is a keyed family and the deployed pair is one draw from it. A statement "for a uniform key" is then a statement with a probability space, which a statement about one unkeyed function is not.

### 4.3 Four local games and what is assumed

All games are at the fixed Keccak-f, with $\rho$ uniform. A player is a program of leanVM's cost machine, with a bit length $s$ under a fixed binary encoding and a budget $t$, run on $\rho$.

- **CR.** Output a list of byte strings; win if two different ones have one digest under $H_\rho$.
- **ZT-P.** Output a list $L$ and $N$ pairs of a public input and a proof of the guest; win if $L$ with the IV input has no collision under $H_\rho$ and some pair has a witness escape on $L$ at $(H_\rho, F_\rho)$.
- **ZT-B.** Output $N$ pairs of child claims and batching hints; win if some pair has a bad batching challenge at $F_\rho$.
- **ZT-M.** Output $N$ pairs of a root and a matrix; win if some matrix opens its root at the root's challenge under $(H_\rho, F_\rho)$ and has a row that is not a codeword.

$\mathrm{Adv}^{G}(s, t, N)$ is the largest winning probability of a program within $(s, t)$. These are numbers. None of the games has a tree, an extractor, the recursion or an acceptance condition for a whole tree in it. CR is about the hash alone. The other three are zero-testing in the sense of [ZT26, Definition 11] with a key: ZT-B on data hashed in the clear, ZT-M at a Merkle commitment for the membership test, ZT-P at Merkle commitments read through a list for leanVM's doom. In each, the set of bad challenges is defined without the hash and has a proved density.

**Hypothesis (local ideality).** There are $\kappa \ge 1$ and $c_K \ge 1$ such that for all $s, t, N$ and each of the four games, $\mathrm{Adv}^{G}(s, t, N) \le \kappa \cdot U_G$, where $U_G$ is the bound of section 3.5 at $S = s$ and $Q_* = t/c_K + b_G N$, with $b_G$ the permutation calls of checking one record. In ZT-P, ZT-B and ZT-M the density is written as `roundError`, `batchingError` and `membershipError`, so that the proved bounds on them are used in the conclusion.

**Awareness** is the fifth assumption and is unchanged: the adversary lists what it hashes, in the sense of `BreaksAwareness` at $(H_\rho, F_\rho)$. It is a knowledge assumption about hash inputs and one list serves the whole tree.

### 4.4 Theorem 5: the reduction, with no hypothesis

**Statement.** For every program $A$ within $(s, t)$ and every depth $d$, with $N$ the node bound `maxTreeNodes` $d$, there is a program $B$ within $(s + s_E,\; t + t_E)$, where $s_E$ and $t_E$ are the size and the budget of the tree extractor program on $A$'s output (`treeExtractorRunningTime`), such that

```math
\Pr_\rho\big[\,\text{root accepted} \wedge \text{a claim not held} \wedge \text{no awareness break}\,\big] \;\le\; \mathrm{Adv}^{\mathrm{CR}}_B + \mathrm{Adv}^{\mathrm{ZT\text{-}P}}_B + \mathrm{Adv}^{\mathrm{ZT\text{-}B}}_B + \mathrm{Adv}^{\mathrm{ZT\text{-}M}}_B ,
```

the four terms being $B$'s winning probabilities with $N$ records. The claims are all claims of the root statement, on any message.

**Proof.** $B$ runs $A$ on $\rho$, runs the tree extractor on the output, and writes out: for CR, the list, the IV input, each node's statement-digest candidates and the two DA-claim preimages; for ZT-P, the list and each node's public input and proof; for ZT-B, each decoded node's child claims and hints; for ZT-M, each decoded node's DA root and matrix. By `applicationSoundness` at $(H_\rho, F_\rho)$, an accepted root with a claim not held has, at some node, an awareness break, a list collision, a witness escape, a bad batching challenge, a statement-digest collision, a DA-claim collision or a bad membership challenge. An awareness break is excluded by the event. A collision of any of the three kinds is a win of CR. A witness escape with no list collision is a win of ZT-P, and with one it is a win of CR. The other two are wins of ZT-B and ZT-M. A union bound gives the inequality. $\square$

**What it rests on.** `applicationSoundness` is proved for the present guest. The events of one proof take the hash and the permutation as parameters, but the guest's soundness theorem is about a program that computes Keccak, so for the salted guest it has to be proved again. That is the subject of the parallel brief and I take it as given. The DA disjunct "the derived claim's digest is zero" of `DaHeld` can be charged as well with a salt: finding a root whose salted claim digest is zero is a game with ideal bound $2Q_* \cdot 2^{-256} + \alpha$.

### 4.5 Corollary 6: the number

Under the hypothesis, with $Q_* = (t + t_E)/c_K + bN$ and the three errors replaced by their proved bounds,

```math
\Pr_\rho\big[\,\text{root accepted} \wedge \text{a claim not held} \wedge \text{no awareness break}\,\big] \;\le\; \kappa \cdot \Big( 2\,Q_* \big(2^{-128} + 2^{-177}\big) + 43\,Q_*^2 \cdot 2^{-256} + 4\,\alpha(s + s_E,\, Q_*) \Big).
```

**The number is weaker than the present theorem's, and the reason is the extractor.** For a list of $2^{20}$ inputs and depth 2 the extractor's proved budget is about $2^{90.1}$ word operations, almost all of it the worst-case price of list decoding. At $c_K = 335259$ this is $2^{71.7}$ evaluations, so the bound is about $\kappa \cdot 2^{-55}$ for any $t \le 2^{90}$. At depth 0 it is about $\kappa \cdot 2^{-63}$. The loss is not in the error analysis. It comes from stating the hypothesis in running time: a time-based assumption cannot see that the extractor evaluates Keccak only on the listed inputs.

**The tree form.** The alternative is to state the same four bounds for the events on $A$'s own extracted tree, at $A$'s budget, as the present theorem does: for instance $\Pr_\rho[\exists\, n \in \text{tree}_d(A(\rho)) : \text{witness escape at } n,\ \text{no list collision}] \le \kappa \cdot U_{\mathrm{P}}$ at $Q_* = t/c_K + bN$. Then the conclusion holds with $Q_* = t/c_K + bN$, about $\kappa \cdot 2^{-63}$ at $t/c_K = 2^{64}$. The local hypothesis at budget $t + t_E$ implies the tree form at budget $t$, by the reduction above, so the tree form assumes more: that running the extractor does not help. Its statement contains the tree extractor.

### 4.6 The three-step structure, judged

The structure was: (i) an ideal-model theorem with advice that one proof is knowledge sound, (ii) the hypothesis that this bound holds for the keyed Keccak family, (iii) a tree theorem from it.

- **(i) is theorem 3 with one record.** It is a result of its own for a single proof.
- **(ii) is too close to the conclusion.** It is the assumption of [RC12], [FRA19] and [NOVA21] with a number attached: knowledge soundness of the instantiated argument. It bundles binding, three kinds of challenge derivation and a knowledge assumption with the proof that these give soundness, which is the part leanVM's analysis proves. It is also not enough for (iii): the tree needs the batching and the membership test, which are not proofs of the argument system.
- **What replaces it** is the hypothesis of section 4.3: binding as collision resistance of the keyed hash; challenge derivation as three zero-testing games, each about one challenge group and one relation with a proved density; knowledge as awareness of hash inputs. The implication from these to soundness of one proof and of the tree is then a theorem (`singleProofCore`, `applicationSoundness`, theorem 5), and leanVM's analysis is used in it twice: in the structure, that an accepted run without extraction has a group leaving doom, and in the numbers.
- **What (iii) then needs:** the reduction program with its budget, which the repository's extractor running-time theorem supplies; a bit length for programs, which `MachineProgram.size` is not; and the salted guest's soundness.

**Can less be assumed?**

- ZT-P can be split by the kind of group, as section 7 of zero-testing.md does for a fixed permutation: root tests, fold tests and the linked work-and-positions test, each with its own density. That is a weaker and more local set of hypotheses with the same theorem, at the price of a longer list.
- I see no way to derive the three zero-testing bounds from collision resistance. zero-testing.md reports a permutation under which the tree hash is any given compression function while consecutive squeezes are affinely related; I rely on that note for it. So binding and challenge derivation are separate assumptions.
- I see no class of relations to put in place of leanVM's three. A class given by density alone contains the graph of the challenge map; [ZT26, Remark 5] and astra-diagonalization-boundary.md show that a key does not help when the relation can read the key out of the message. leanVM's doom does not call the hash, which is a fact about three relations and not a definition of a class.
- **An ideal model for the tree itself.** The model of [SLE23] gives a tree theorem with no hypothesis: in it, and with lemma 1 in front of its Theorem 5.1 to handle advice, the salted tree with traces in the proofs would have the single-proof error. I do not pursue it, because the proved object would carry traces and the link to the deployed system would again be a sentence. The mixed experiment of result-shapes.md, where only the root verifier is ideal, is compatible with everything here and gives the root's extraction without hypothesis.

### 4.7 The hypothesis against the known counterexamples

The test is whether some program, fixed before $\rho$, wins a local game more often than $\kappa \cdot U_G$ for a reason that is not a weakness of Keccak-f. In the ideal family no program does, by section 3.5, so each item below fails in the ideal family and would have to use structure of Keccak-f.

| Counterexample | Why it does not refute the hypothesis |
|---|---|
| Four-way colliding DA cells stored in the program (advice.md, section 3) | The equalities are needed under $H_\rho$. Blocks stored for other salts are preset edges without the salt; lemma 1, event 1. A pair that collides for a noticeable share of salts would be a multi-key collision of Keccak-f. |
| A stored Merkle collision used to choose the committed word after the challenge (common brief) | The same, for proof leaves and nodes. In ZT-P the list has no collision by definition, and a collision is a win of CR. |
| A stored accepted proof of a false statement | Every challenge is $F_\rho$ of a chain from a salted seed; a stored transcript is for another salt. |
| A stored batching solution (docstring of `Aggregation.lean`) | The batching transcript is salted in every call; no child carrying a message is needed. |
| A DA root fixed in advance, or a stored opening | The root is under $H_\rho$ and the challenge under $F_\rho$. |
| A table of answers for $n$ salts | It wins with probability $n \cdot 2^{-256}$, below $\alpha(s, \cdot)$ since the table has at least $n$ bits. |
| A generator that prints the advised program (result-shapes.md, section 3) | The printed program is fixed before the salt. |
| One advice used for $k$ messages (result-shapes.md, section 5) | Messages play no part; the salt is the only fresh value. |
| A relation that is the graph of the challenge map, or that interprets a program in the word (result-shapes.md, section 6) | The hypothesis is for three relations that do not call the hash, with the guest fixed. |
| A permutation with affinely related squeezes | It shows that the zero-testing bounds do not follow from collision resistance. They are assumed. |

Further tests I constructed.

- *The adversary chooses the salt.* Every stored attack returns. The hypothesis is for a uniform salt and fails otherwise, as it should.
- *A node proved under another salt.* With an epoch salt taken from the witness, the adversary runs a node under a salt for which it holds collisions. The public-input binding of section 2 prevents it. With a deployment salt there is one guest program.
- *An unsalted remainder.* If the bytecode IV stays an unsalted constant, two programs with one IV are a stored collision that the salt does not touch. The tree theorem fixes the program, so it is unaffected; a theorem for arbitrary programs needs the IV salted.
- *A program that is handed digests by others.* It breaks awareness, as now. The salt does not change this.
- *A program whose size makes $\alpha \ge 1$.* The bound is then trivial and true.

### 4.8 What the ideal theorems are evidence for

Section 3.5 proves that the hypothesis holds with $\kappa = 1$, and with queries in place of $t/c_K$, when Keccak-f is replaced by a uniform permutation, for adversaries with any $S$ bits about it. So the hypothesis says that Keccak-f is no easier than a random permutation, by more than a factor $\kappa$, on four games, for programs that may contain anything computed before the salt. The ideal theorems show that the four bounds are consistent and that no generic strategy with advice beats them. They say nothing about Keccak-f's structure.

Still assumed: the hypothesis; awareness, which no experiment refutes; the conversion from steps to evaluations through $c_K$; and that the salt is uniform for the adversary.

## 5. How slight the change is

**With a deployment salt and design B**, a reader from the leanVM team changes the following.

- **Two functions.** Keccak-256 becomes $H_\rho$ and the duplex's permutation call becomes $F_\rho$, in the verifier, the prover, the guest and the DA code. The Keccak-f table of the proof system is untouched: the guest calls the same permutation on inputs laid out differently.
- **Constants.** The bytecode IV, the label hashes and the batching seed are recomputed once with the salt and built in as now.
- **Interfaces and sizes.** Proofs, openings, statements and the public input keep their formats and sizes. No salt travels in a proof.
- **Cost.** Duplex steps, Merkle nodes and DA cells cost the same calls. Hashes longer than 128 bytes cost at most $\lceil n/2176 \rceil$ calls more. The verifier's oracle-query count stays 12674.
- **Precomputation.** Nothing that is computed after deployment is affected. DA roots, Merkle roots and digests computed before the salt exists are under the old functions and get new values once.
- **A salt the protocol already has.** The version tag and the labels are domain separators with the right role in the transcript, but they do not enter Merkle and DA hashing and are not random. The salt can be presented as a new, random version tag that enters every call.

**With an epoch salt** the public input grows from four lanes to eight, the guest passes the salt to its children, constants that depend on the salt are recomputed each epoch (the IV is about 524300 calls) or stay unsalted, and DA commitments cannot be computed before the epoch's salt is known. I see no gain that justifies this.

**A variant that keeps existing DA identifiers.** Keep the present root $R_0$ as the name of the data and add a salted root $R_\rho$ over the same cells; the claim becomes $(R_0, R_\rho, z)$ with $z$ the challenge of $R_\rho$, and the guest opens one matrix against both roots. The membership theorem is then about $R_\rho$: it commits to a matrix of codewords. That $R_0$ names that matrix and no other is collision resistance of the unkeyed Keccak-256, in the sense of ignorance of a collision, and it is used only to identify data, not for the soundness of the test. The cost is a second hashing of the matrix in the guest, about $2.2 \cdot 10^6$ calls for 1024 rows. Binding the session to $R_0$ by hashing $(\rho, R_0)$ alone does not work, as result-shapes.md says: it does not distinguish two openings of $R_0$.

## 6. Recommendation

**Design.** Design B with a deployment salt: the salt in four capacity lanes of every permutation call, a tag lane, a chained hash with 128-byte blocks, and the protocol otherwise as it is.

**Theorems.**

1. In the random-permutation model with advice, one proof of the salted system is knowledge sound with error $2(T + 12674) \cdot 2^{-128}$ plus terms in $2^{-256}$, and the batching, membership and collision games have the corresponding bounds (theorem 3). No hypothesis.
2. For the fixed Keccak, an accepted root with a claim not held and no awareness break gives a win of one of four local games for the adversary followed by the extractor (theorem 5). No hypothesis.
3. Under local ideality of the salted Keccak family on these games, the probability is at most $\kappa \cdot 2Q_*(2^{-128} + 2^{-177})$ plus lower-order terms, with the extractor's budget inside $Q_*$ (corollary 6); under the tree form of the hypothesis, without it.

**Status.**

- *Proved on paper here:* lemma 1; lemma 2; theorem 3 given the Lean two-oracle bounds; the collision bound; lemma 4; the bounds for ZT-M, ZT-B and ZT-P, the last given two Lean theorems and one unchecked reachability step; theorem 5 given `applicationSoundness` for the salted guest.
- *Checked as a referee:* the DA proof of result-shapes.md, with no error found.
- *Sketched:* design A and its expected bound; the epoch-salt variant; the DA variant with two roots; the trace-carrying tree theorem with advice.
- *Not done:* a machine check of anything; the constants $b_G$ for the salted guest.

**What this treatment has that the literature's do not.**

- The step from oracle to function is a theorem with a reduction program and its budget, not a sentence.
- What is assumed is four statements about a keyed hash family on fixed relations, one challenge group each, and one knowledge assumption about hash inputs. None of them is soundness of the argument system, and the implication to soundness is proved with leanVM's analysis inside.
- The assumptions have a probability space, because the family is keyed, and adversaries may hold anything computed before the key. Each assumption is a theorem for the ideal family with advice, with the number the hypothesis conjectures.
- The knowledge assumption is one list for the whole tree and the extractor is a fixed program with a proved running time, so there is no extractor that grows with depth. Depth costs the extractor's time, additively per node.

**What it leaves open.**

- Awareness. It is weaker than assuming an extractor for the argument, but it is not falsifiable.
- The three zero-testing hypotheses name leanVM's relations. A class that contains them and excludes the diagonal relations is not known.
- The reduction pays the extractor's worst-case list-decoding budget. A cheaper way to locate the failing node, or a hypothesis in a measure other than time, would recover the lost bits without the tree form.
- Whether design A, which changes fewer lanes, has the same bounds.
- A bit length for cost-machine programs, and a lower bound that justifies $c_K$.

## Sources

Page numbers are the printed pages of the ePrint PDFs, which I downloaded and read at the cited places.

- [NUB18] *Non-Uniform Bounds in the Random-Permutation, Ideal-Cipher, and Generic-Group Models.* [ePrint 2018/226](https://eprint.iacr.org/2018/226). Models and definitions pp. 7–8, Theorem 1 p. 9, Theorem 5 p. 16.
- [RON18] *Random Oracles and Non-Uniformity.* [ePrint 2017/937](https://eprint.iacr.org/2017/937). Section 6.1 and Theorem 17, p. 30.
- [RC12] *Recursive Composition and Bootstrapping for SNARKs and Proof-Carrying Data.* [ePrint 2012/095](https://eprint.iacr.org/2012/095). Page 4, Definition 4.3 pp. 21–22, Theorem 6.1 pp. 28–29, Remark 6.3 p. 29.
- [FRA19] *Fractal: Post-Quantum and Transparent Recursive Proofs from Holography.* [ePrint 2019/1076](https://eprint.iacr.org/2019/1076). Section 2.5 pp. 14–15 with footnote 6, Section 11.1 p. 49, Theorem 11.5 p. 51.
- [ACC20] *Proof-Carrying Data from Accumulation Schemes.* [ePrint 2020/499](https://eprint.iacr.org/2020/499). Pages 5–6, Section 3.3 p. 18.
- [NOVA21] *Nova: Recursive Zero-Knowledge Arguments from Folding Schemes.* [ePrint 2021/370](https://eprint.iacr.org/2021/370). Section 4.2 and Assumption 1, p. 16.
- [SLE23] *Security Bounds for Proof-Carrying Data from Straightline Extractors.* [ePrint 2023/1646](https://eprint.iacr.org/2023/1646). Theorem 1 p. 4, Section 1.1.2 pp. 5–6, Sections 2.2–2.3 pp. 11–14, Definition 3.6 p. 19, Theorem 5.1 p. 24, Theorem 6.5 and Construction 6.8 pp. 31–32.
- [REL24] *Relativized Succinct Arguments in the ROM Do Not Exist.* [ePrint 2024/728](https://eprint.iacr.org/2024/728). Theorem 1 (informal), p. 4.
- [ZT24] *On the Security of Nova Recursive Proof System.* [ePrint 2024/232](https://eprint.iacr.org/2024/232). Definitions 9 and 10, p. 27.
- [ZT26] *Plonk without Random Oracles.* [ePrint 2026/200](https://eprint.iacr.org/2026/200). Definition 11 and Remarks 4–5 p. 11, Theorem 3 p. 13.

Not obtained or not read: the three papers on oracles with structure, which I know only through [SLE23]; the original paper on prefix-free chained hashes, whose simulation technique lemma 2 follows with its own proof.

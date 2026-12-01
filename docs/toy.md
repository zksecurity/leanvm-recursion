# A toy version of the proof

This page proves a small example with the same argument as the end theorem: one Merkle tree in place of a tree of proofs, and one game in place of four. It then proves the same example in the random oracle model, to show where the two models differ. The last section lists what the real theorem adds. [`Recursion/AggregationSoundness.lean`](../Recursion/AggregationSoundness.lean) has the full statement, and [`RecursionStatement/Salted/Comparison.lean`](../RecursionStatement/Salted/Comparison.lean) and [`Halves.lean`](../RecursionStatement/Salted/Halves.lean) define the games and hypotheses.

## The setting

- **Programs.** A program runs on a machine that counts steps. It can call a permutation $f$ of Keccak's state, and each call costs `c` steps. A program has a running time and a length in bits.
- **The salt.** A random salt is drawn after the program is fixed, and is given to the program. The hash $H$ is Keccak-256 with the salt in front of the input. It is computed with $f$ in place of Keccak-f.
- **The tree.** A Merkle tree of depth $d$ under $H$. To *open* a root at a position, one gives the leaf and the $d$ siblings on its path. The opening is valid when hashing up the path gives the root.

A *double opening* is one root and one position, opened validly to two different leaves. The toy theorem says: no program of feasible running time outputs a double opening, except with small probability over the salt.

## The game and the hypothesis

**The collision game.** A program gets the salt and outputs two strings. It wins when the strings are different and have the same hash.

**The advantage** $\mathrm{adv}_f(T, S)$ is the best winning probability, over the salt, of any program of at most $S$ bits. The program's computation plus the verification of its result are restricted to $T$ steps.

**The hypothesis.** For every $T$ and $S$,

$$\mathrm{adv}_{\text{Keccak-f}}(T, S) \le 2 \cdot \mathbb{E}_f\big[\mathrm{adv}_f(T, S)\big].$$

The average is over all permutations $f$. In words: take all programs of some time and length. The best of them against Keccak-f wins at most twice as often as the best of them against an average permutation. The factor 2 allows for a permutation that is above the average by chance.

## The claim

Let $A$ be a program with time $T_A$ and length $S_A$. Then

$$\Pr_{\text{salt}}\big[A \text{ outputs a double opening against Keccak-f}\big] \le 4 q_B^2 \cdot (2^{-256} + 2^{-508}) + 50 \cdot (S_B + 512) \cdot q_B \cdot 2^{-256}.$$

Here $B$ is a program built from $A$ in step 2 below, $T_B$ and $S_B$ are its time and length, and $q_B = T_B / c$ is the number of hash queries that $B$'s time pays for.

## The proof

Each step gives one inequality. Together they lead from the probability of a double opening to the bound.

1. **A double opening contains a collision.** No probability is involved here. Hash up both paths. The leaves differ at the bottom and the roots agree at the top, so at some level the two nodes agree for the first time. Each of them is the hash of the node below and a sibling, in the same order because the position is the same. The nodes below differ. So two different strings have the same hash.
2. **Build a program $B$.** $B$ runs $A$ and passes on each of $A$'s calls. Then it hashes up both paths of $A$'s output and outputs the two colliding strings of step 1. Whenever $A$ outputs a double opening, $B$ wins the collision game. So $\Pr[A \text{ outputs a double opening}] \le \Pr[B \text{ wins}]$.
3. **$B$ is one program among many.** Its time is $T_B = T_A + T_{\text{pass}} + T_{\text{paths}} + T_{\text{verify}}$: $A$'s time, a few steps for each call it passes on, hashing up the paths, and the verification of its result. Its length is $S_B = S_A + S_{\text{paths}}$: $A$'s length and the code for the paths. The advantage is the best over all programs of that time and length, and $B$ is one of them. So $\Pr[B \text{ wins}] \le \mathrm{adv}_{\text{Keccak-f}}(T_B, S_B)$.
4. **Use the hypothesis.** $\mathrm{adv}_{\text{Keccak-f}}(T_B, S_B) \le 2 \cdot \mathbb{E}_f[\mathrm{adv}_f(T_B, S_B)]$.
5. **The average of the best.** In this average, each permutation has its own best program. Such a program can have facts about its permutation written into its code. So the average is bounded by a single adversary against a random permutation, which works in two stages. Before the salt is drawn, it looks at the whole permutation and stores $S_B$ bits: the best program for it. After the salt is drawn, it runs that program. Every query costs `c` steps, so the program's calls and the verification of its result are at most $q_B = T_B / c$ queries together. Write $\mathrm{adv}_{\text{random}}(q, S)$ for the best winning probability of a two-stage adversary with $S$ stored bits and $q$ queries. So $`\mathbb{E}_f[\mathrm{adv}_f(T_B, S_B)] \le \mathrm{adv}_{\text{random}}(q_B, S_B)`$.
6. **Bound it for a random permutation.** $\mathrm{adv}_{\text{random}}(q, S) \le 2 q^2 \cdot (2^{-256} + 2^{-508}) + 25 \cdot (S + 512) \cdot q \cdot 2^{-256}$. This is a theorem about random permutations and assumes nothing. Its terms:
   - $q^2 \cdot 2^{-256}$: two of the $q$ queries give hashes that agree on all 256 bits.
   - $q^2 \cdot 2^{-508}$: two internal states of the hash agree on the 512 bits that a hash does not show.
   - $25 \cdot (S + 512) \cdot q \cdot 2^{-256}$: what the $S$ stored bits add. The factor 2 on the first two terms is also a price of the stored bits.

   This step is where the salt is needed: without it, the stored bits could simply contain a collision.

The whole chain:

```math
\begin{aligned}
\Pr[A \text{ outputs a double opening}] &\le \Pr[B \text{ wins}] && \text{(step 2)} \\
&\le \mathrm{adv}_{\text{Keccak-f}}(T_B, S_B) && \text{(step 3)} \\
&\le 2 \cdot \mathbb{E}_f[\mathrm{adv}_f(T_B, S_B)] && \text{(step 4)} \\
&\le 2 \cdot \mathrm{adv}_{\text{random}}(q_B, S_B), \quad q_B = T_B / c && \text{(step 5)} \\
&\le 4 q_B^2 \cdot (2^{-256} + 2^{-508}) + 50 \cdot (S_B + 512) \cdot q_B \cdot 2^{-256} && \text{(step 6)}
\end{aligned}
```

## The same proof in the random oracle model

In the usual model, the hash is a random function that the adversary can only query. For the toy, $f$ is a uniformly random permutation, drawn after the adversary is fixed, and $H$ is computed from $f$ as before. An adversary is any algorithm that queries $f$ and its inverse at most $q$ times. Its other computation is not counted. There is no salt, no game and no hypothesis.

The claim: let $A$ be an adversary with $q_A$ queries, and let $m$ be the number of queries needed to hash up two paths. Then, with $q_B = q_A + m$,

$$\Pr_f\big[A \text{ outputs a double opening}\big] \le q_B^2 \cdot (2^{-256} + 2^{-508}).$$

1. **A double opening contains a collision.** As step 1 above.
2. **Build a program $B$.** As step 2 above. $B$ makes $q_B = q_A + m$ queries. So $\Pr[A \text{ outputs a double opening}] \le \Pr[B \text{ outputs a collision}]$.
3. **Bound it for a random permutation.** An algorithm with $q$ queries outputs a collision with probability at most $q^2 \cdot (2^{-256} + 2^{-508})$. This is applied to $B$ directly. So $\Pr[B \text{ outputs a collision}] \le q_B^2 \cdot (2^{-256} + 2^{-508})$.

The whole chain:

$$\Pr[A \text{ outputs a double opening}] \le \Pr[B \text{ outputs a collision}] \le q_B^2 \cdot (2^{-256} + 2^{-508}).$$

Steps 3, 4 and 5 of the proof for Keccak-f are missing here: there is no step from $B$ to the best program, no hypothesis and no average.

## Where the two proofs differ

The two bounds side by side:

| | Bound | $B$'s queries |
|---|---|---|
| Random oracle model | $q_B^2 \cdot (2^{-256} + 2^{-508})$ | $q_B = q_A + m$ |
| The proof for Keccak-f | $4 q_B^2 \cdot (2^{-256} + 2^{-508}) + 50 \cdot (S_B + 512) \cdot q_B \cdot 2^{-256}$ | $q_B = (T_A + T_{\text{pass}} + T_{\text{paths}} + T_{\text{verify}}) / c$ |

The error for Keccak-f is larger in three places:

- **The count $q_B$.** For Keccak-f it counts $B$'s whole time, at one query for every `c` steps, and not only the queries $B$ makes. An adversary that spends all its time on calls makes $q_A = T_A / c$ of them, and then the difference is $B$'s other work divided by `c`.
- **A factor 2** from the hypothesis.
- **A factor 2 and the term in $S_B$** from the bits stored in advance. The term is small unless the program is very long: at $q_B = 2^{60}$ and a program of $2^{40}$ bits, more than 100 gigabytes, it is about $2^{-150}$, and the terms in $q_B^2$ are about $2^{-134}$.

Both bounds against a random permutation are the ones proved for the theorem's collision game, without stored bits (`SaltedCollisionRpm`) and with them (`idealAdvantage_collision_le`, for $q \ge 1$ and $(S + 512) \cdot q \le 2^{250}$).

Where these differences come from:

| | Random oracle model | The proof for Keccak-f |
|---|---|---|
| The permutation | random, drawn after the adversary is fixed | Keccak-f, known before the adversary is chosen |
| The adversary | an algorithm with $q$ queries | a program with time $T$ and length $S$ |
| What is counted | queries | steps; a call costs `c` steps |
| The last step bounds | $B$ itself | the best program with $B$'s time and length |
| $B$'s work besides its queries | free | each step counts as $1/c$ of a query |
| What the adversary knows about the permutation in advance | nothing | whatever fits in its code; this is why there is a salt and a term for stored bits |
| What is assumed | nothing | the hypothesis on Keccak-f |
| What the result is about | a random permutation | Keccak-f |

The random oracle model has a variant in which the adversary may store bits about the oracle before a salt is drawn. Step 6 of the proof for Keccak-f is a statement in that variant. So the proof for Keccak-f contains a random-oracle proof: its steps 1, 2 and 6. Its steps 3 to 5 are the bridge from Keccak-f to a random permutation.

A result in the random oracle model says nothing about Keccak-f by itself. That it carries over is usually left informal. Here the hypothesis says exactly what is assumed to carry over, for one game. The bridge is also the reason why steps have to be counted, as the next section explains.

The toy can be proved in both models. The real theorem cannot even be stated in the random oracle model, because a proof in the tree is about a verifier that computes the hash as a program ([README](../README.md#why-recursion-needs-a-different-model)).

## Why $B$'s other work is counted

From step 3 on, the proof for Keccak-f is no longer about $B$. Steps 4 to 6 bound the best program with time $T_B$, whatever that program does. Against a random permutation, a program learns about the permutation only by calling it. So the bound of step 6 counts queries, and the best program spends all its time on them. $B$ itself spends some of its steps on other work, such as walking up the paths. These steps are counted as if they had been calls: each as $1/c$ of a query.

In the random oracle model the bound is applied to $B$ itself, so only its queries count. For Keccak-f that would need a hypothesis about $B$ alone: that $B$ wins against Keccak-f at most twice as often as against an average permutation. Such a statement is false for some programs. Take a program that never calls the permutation and computes Keccak-f in ordinary steps. It searches for collisions of Keccak-f as well as any program, but it knows nothing about any other permutation. $B$ contains $A$, and $A$ is arbitrary, so $B$ may be such a program. This is why the hypothesis compares the best with the best, and why "best" is measured in steps and not in calls.

One kind of work is free: what the game does itself when it decides who wins. Only the queries to $f$ in it are charged. If the game asked directly for a double opening, $B$ would have no paths to walk. But then the hypothesis would be the toy theorem itself. The game is kept to collisions so that the hypothesis is a plain property of Keccak, and walking the paths is left to $B$.

## What the real theorem adds

The proof of `aggregationSoundness` has the same six steps ([README](../README.md#how-the-proof-works-and-why-extraction-time-enters-the-bound)).

| Toy | Theorem |
|---|---|
| a double opening | the root is accepted, the adversary is aware, and the extractor does not find the witnesses |
| hashing up the paths | the preparation, the tree extractor, and writing the records for the games |
| step 1 | the extractor's statement about one proof and the guest's correctness, at every node (`event_wins`) |
| the collision game | four games; on the event, one of them is won |
| step 5 | `average_le_idealAdvantage`, `pairAverage_le` |
| the bound of step 6 | `idealAdvantage_collision_le`, `idealAdvantage_challenge_le`, `SaltedSplitStoredBound` |

What has no counterpart in the toy:

- **Extraction instead of hashing up paths.** In the toy, $A$ outputs everything $B$ needs. A real proof opens only a few positions of the data it commits to, and the theorem says that witnesses are found. So the committed data has to be recovered. For this, the adversary also outputs a list of hash inputs. At each node, the extractor adds the hash inputs of the proof's own openings to the list automatically (so no verifier hash input is missing), looks up the commitments in the combined list, and decodes the data from what it finds ([the extractor](extractor.md)). `Aware` is the condition that wherever an unsupported codeword passes queries, that list holds the level's committed word completely. In the random oracle model, the extractor would read the log of the adversary's queries instead of a list, and its running time would be a separate statement. Here the running time is part of the bound. Step 1 becomes the extractor's statement: if the verifier accepts a proof and the extractor finds no valid execution, then two listed inputs collide, a group of challenges is bad, or an unsupported codeword passes a level's queries (which `Aware` excludes on incomplete words and the proof-challenge game covers on complete words).
- **Challenges.** Three of the four games are about challenges that are computed by hashing. A challenge is bad when it lets a false claim pass, and a program wins by outputting a transcript with a bad challenge. The share $\delta$ of bad challenges is proved from leanVM's soundness analysis. Against a random permutation, these games have a term $q \cdot \delta$ in their bound. This term gives the theorem's bound its shape: $2^{-125}$ for each query.
- **Keccak inside the proofs.** A proof in the tree shows that its program computed Keccak-f correctly, in two halves of 12 rounds. So in one of the games, the definition of a bad challenge evaluates the two halves. For that game the random object is a pair of permutations $(U, V)$ in the place of the halves, with the hashing over $V \circ U$, and a program may ask for each half.
- **The tree.** At a node, a valid execution and the guest's proved correctness give a witness. The witness names the node's children, with proofs that verify, and the extractor continues at each child. Every statement carries a node count that is one more than the sum of its children's, so the tree has no cycle and at most as many proofs as its root declares. The batching game covers the step in which a node combines its children's claims with a hashed challenge. The membership game covers the outer verifier's check of a DA root. There is one program $B$ for the whole tree, and the games are played once on its output. The extractor never reruns the adversary. So the number of proofs enters the bound only through $B$'s time, and the depth of the tree does not appear.
- **The cost of extraction and of verification.** In the toy both are small next to the adversary's time. In the theorem, extraction is a long computation for each proof, and verifying $B$'s result reruns the verifier on each proof. These are the terms in `proofs` and `size` in the bound (`aggregationWork`, [`Recursion/Bounded/Assembly.lean`](../Recursion/Bounded/Assembly.lean)).
- **The key.** The salt enters the hashing through a seed. The seed keys every hash and is a public input of every proof ([the salted leanVM](protocol.md)).
- **The stored bits.** Step 6 with stored bits uses a transfer theorem of Coretti, Dodis and Guo. It costs the `storedData` term and a factor 2 (`aggregationSoundnessExact`, [`Recursion/AggregationSoundness.lean`](../Recursion/AggregationSoundness.lean)).
- **Backward calls.** A program may also call the inverse of the permutation.
- **The cap on the length.** The real hypothesis is for programs of at most $2^{64}$ bits. On the machine a table written into a program costs one step to load and one step to look up, whatever its size. So a long program can hold tables that make Keccak-f cheaper to compute. The cap keeps such tables below $2^{64}$ bits, two exabytes of program. $B$ has to stay within the cap, so the adversary has at most $2^{63}$ bits.
- **The slack.** The real hypothesis adds $2^{-200}$ to the right side. It is for times so small that a game is won only by luck of the permutation. In the real collision game, a program that can only output the empty list wins exactly when a string made from the salt has the all-zero digest. The number of such lucky salts is a small number that varies from one permutation to the next, and the factor 2 does not cover it. The slack is far below every term of the bound, and the proof absorbs it.
- **The accounting.** The cost of passing on a call, and the rounding of the exact bound to one line ([README](../README.md#how-the-proof-works-and-why-extraction-time-enters-the-bound)).

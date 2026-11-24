# A toy version of the proof

The argument of the end theorem on a small example: one Merkle tree in place of a tree of proofs, and one game in place of four. The same example is then proved in the random oracle model, to show where the two models differ. The last section lists what the theorem adds. [The theorem](theorem.md) has the full statement and [the games](games.md) the hypotheses.

## The setting

- **Programs.** A program runs on a machine that counts steps. It may ask for a permutation $f$ of Keccak's state, and each call costs it `c` steps. Its two resources are its running time and the length of its code in bits.
- **The salt.** A random salt is drawn after the program is fixed, and the program receives it. $H$ is Keccak-256 with the salt in front of the input, computed with $f$ in place of Keccak-f.
- **The tree.** A Merkle tree of depth $d$ under $H$. An *opening* of a root at a position is a leaf with the $d$ siblings on its path. It *verifies* when hashing up the path gives the root.

A *double opening* is a root, a position, and two different leaves, each with an opening that verifies. The toy theorem says that no program of feasible time outputs one, except with small probability over the salt.

## The game and the hypothesis

In the **collision game** a program receives the salt and outputs two strings. It wins against $f$ when the strings differ and have the same digest under $H$. Checking an output evaluates $f$ a fixed number of times.

The **advantage** $\mathrm{adv}_f(T, S)$ is the largest probability, over the salt, with which a program of at most $S$ bits wins against $f$. An output counts only if the run's steps and `c` steps for each evaluation of checking it are together at most $T$.

The **hypothesis** is that for every $T$ and $S$

$$\mathrm{adv}_{\text{Keccak-f}}(T, S) \le 2 \cdot \mathbb{E}_f\big[\mathrm{adv}_f(T, S)\big],$$

with the average over all permutations $f$. In words: among programs of the same time and length, the best against Keccak-f wins at most twice as often as the best against an average permutation. The factor 2 is there because a fixed permutation can be above the average by chance.

## The claim

Let $A$ be a program of time $T_A$ and $S_A$ bits. Then, with $T_B$ and $S_B$ the time and length of the program $B$ of step 2, and $\varepsilon$ the bound of step 6,

$$\Pr_{\text{salt}}\big[A \text{ outputs a double opening against Keccak-f}\big] \le 2 \cdot \varepsilon(T_B / c,\ S_B).$$

## The proof

1. **A double opening contains a collision.** This step has no probability in it. Hash up both paths. The two leaves differ and the two roots agree, so there is a lowest level at which the two nodes agree. Each of the two is the digest of the node below it and a sibling, in the same order because the position is the same. The nodes below differ, so the two hashed strings differ and have the same digest.
2. **The reduction.** Let $B$ be the program that runs $A$, passes on each of $A$'s calls, hashes up both paths of $A$'s output, and outputs the two strings of step 1. Whenever $A$ outputs a double opening, $B$ wins the collision game. So the probability of a double opening is at most the probability that $B$ wins.
3. **$B$ is one program among many.** Its time $T_B$ is $A$'s time, a few steps for each call it passes on, the walk up the paths, and `c` steps for each evaluation of checking its output. Its length $S_B$ is $A$'s length and the code of the walk. The advantage is the best over all programs of that time and length, so $B$ wins against Keccak-f with probability at most $\mathrm{adv}_{\text{Keccak-f}}(T_B, S_B)$.
4. **The hypothesis.** This is at most $2 \cdot \mathbb{E}_f[\mathrm{adv}_f(T_B, S_B)]$.
5. **The average of the best.** In the average, the best program is chosen for each permutation separately, so its code may hold facts about that permutation. It is bounded by one adversary against a random permutation that works in two stages. Before the salt is drawn it sees the whole permutation and stores $S_B$ bits, the best program for it. After the salt it runs the stored program. A program of time $T_B$ makes calls and has its output checked within $T_B / c$ evaluations together.
6. **A random permutation.** An adversary with $S$ stored bits and $e$ evaluations after the salt finds a collision under $H$ with probability at most $\varepsilon(e, S)$, which is of the order of $e^2 \cdot 2^{-256}$ and a term for the stored bits. This is a theorem about random permutations, with no assumption. It is where the salt is needed: without one, the stored bits could hold a collision.

Steps 2 to 6 in a row give the claim.

## The same proof in the random oracle model

The usual model replaces the hash by a random function that the adversary can only query. For the toy this is a uniformly random permutation $f$, drawn after the adversary is fixed, with $H$ computed from $f$ as before. An adversary is any algorithm that asks for $f$ and its inverse at most $q$ times. Its other computation is not counted. There is no salt, no game and no hypothesis.

The claim: for an adversary $A$ with $q_A$ queries, with $m$ the evaluations of hashing up two paths and $\varepsilon_0$ the bound of step 3 below,

$$\Pr_f\big[A \text{ outputs a double opening}\big] \le \varepsilon_0(q_A + m).$$

1. **A double opening contains a collision.** As step 1 above.
2. **The reduction.** As step 2 above: $B$ runs $A$, hashes up both paths and outputs the two strings. It asks $q_A + m$ queries.
3. **A random permutation.** An algorithm that asks $e$ queries outputs a collision under $H$ with probability at most $\varepsilon_0(e)$, of the order of $e^2 \cdot 2^{-256}$. This is applied to $B$ itself.

Three steps of the proof for Keccak-f have no counterpart here: that $B$ is one program among many, the hypothesis, and the average of the best.

## Where the two proofs differ

| | Random oracle model | The proof for Keccak-f |
|---|---|---|
| The permutation | random, drawn after the adversary is fixed | Keccak-f, fixed before the adversary is chosen |
| The adversary | an algorithm with $q$ queries | a program of time $T$ and $S$ bits |
| What is counted | queries | steps, a call at `c` steps |
| The last step bounds | $B$ itself | the best program of $B$'s time and length |
| The reduction's bookkeeping | free | each step $1/c$ of an evaluation |
| What the adversary knows of the permutation in advance | nothing | what fits in its code, so a salt is needed and the stored bits are counted |
| What is assumed | nothing | the hypothesis on Keccak-f |
| What the result is about | a random permutation | Keccak-f |

The random oracle model has a variant in which the adversary stores bits about the oracle before a salt is drawn. Step 6 of the proof for Keccak-f is a statement in that variant, for a random permutation. So the proof for Keccak-f contains a proof in that variant, its steps 1, 2 and 6, and its steps 3 to 5 are the bridge from Keccak-f to a random permutation.

A result in the random oracle model says nothing about Keccak-f by itself; that it carries over is left informal. The hypothesis states what is taken to carry over, for one game, and the bridge is what makes the count of steps necessary, as the next section explains.

The toy can be proved in both models. The theorem cannot be stated in the random oracle model, because a proof in the tree is about a verifier that computes the hash as a program ([README](../README.md#why-recursion-needs-its-own-theory)).

## Where the walk's steps become evaluations

From step 3 on, the argument for Keccak-f is no longer about $B$. Steps 4 to 6 bound the best program of time $T_B$, whatever it does with its time. Against a random permutation a program learns about the permutation only by calling it, so the bound of step 6 counts evaluations, and the best program of time $T_B$ spends all of its time on them. The steps that $B$ itself spends on bookkeeping in the walk are therefore counted as if they had been calls, each as $1/c$ of an evaluation.

In the random oracle model the bound is applied to $B$ itself, so only its queries count and the bookkeeping is free. For Keccak-f this is not possible, for this reason. A hypothesis about $B$ alone, that $B$ wins against Keccak-f at most twice as often as against an average permutation, would make the walk free. But such a statement is false for some programs: one that never calls the permutation and computes Keccak-f in ordinary steps searches for collisions of Keccak-f as well as any, and against another permutation it knows nothing. $B$ contains $A$, which is arbitrary and may be such a program. So the hypothesis compares the best with the best, and the budget that defines "best" has to count ordinary steps.

Work that a game's winning condition does itself is in no program's time; only its evaluations are charged. A game that asked directly for a double opening would leave no walk to pay for, and its hypothesis would be the toy theorem. The game is kept to the collision so that the hypothesis is a plain property of Keccak, and the walk is the reduction's work.

## What the theorem adds

The proof of `aggregationSoundness` has the same six steps ([how the proof goes](theorem.md#how-the-proof-goes)).

| Toy | Theorem |
|---|---|
| a double opening | the root is accepted, the adversary is aware, and the extractor does not find the witnesses |
| the walk up the paths | the preparation, the tree extractor, and the writing of records for the games |
| step 1 | the extractor's statement about one proof and the guest's correctness, at every node (`event_wins`) |
| the collision game | the four games; on the event, one of them is won |
| step 5 | `average_le_idealAdvantage` |
| $\varepsilon$ | `idealAdvantage_collision_le`, `idealAdvantage_challenge_le` |

What has no counterpart in the toy:

- **Extraction in place of a walk.** The toy's adversary outputs everything the walk reads. A proof opens only a few positions of the data it commits to, and the theorem's conclusion is that witnesses are found, so the committed data has to be recovered. For this the adversary also outputs a list of hash inputs, and the extractor looks the commitments up in it and decodes the data from what it finds ([the extractor](extractor.md)). In the random oracle model the extractor would read the log of the adversary's queries, and its running time would be a statement beside the bound; here the list takes the log's place and the running time is inside the bound. `Aware` is the condition that the list covers what the proofs rely on. Step 1 becomes the extractor's statement: if the verifier accepts a proof and the extractor finds no valid execution, then a hash input is missing from the list, which `Aware` excludes, or two listed inputs collide, or a group of challenges is bad.
- **Challenges.** Three of the four games are not about collisions but about challenges computed by hashing: the program wins by outputting a transcript in which a challenge is bad, one that lets a false claim pass. The share of bad challenges $\delta$ is proved, from leanVM's soundness analysis, and the bound against a random permutation has a term $e \cdot \delta$ for these games. This term gives the theorem's bound its form, $2^{-124}$ for each evaluation.
- **The tree.** From a valid execution at a node, the guest's proved correctness gives a witness that names the node's children, with proofs that verify, and the extractor repeats at each child. The batching game covers the node's step that combines its children's claims with a hashed challenge, the membership game the outer verifier's check of a DA root. There is one reduction for the whole tree and the games are played once on its output. The extractor does not rerun the adversary. So the number of proofs enters the bound only through the reduction's time, and no factor for the depth appears.
- **The size of the walk and of the check.** In the toy both are small next to the adversary's time. In the theorem the extraction is a long computation for each proof, and checking the reduction's output reruns the verifier on each proof. These are the terms in `proofs` and `size` of the bound ([the work](theorem.md#the-work)).
- **The key.** The salt enters the hashing through a seed that keys every hash and is a public input of every proof ([the salted leanVM](protocol.md)).
- **The stored bits.** Step 6 for an adversary with stored bits comes from a transfer of Coretti, Dodis and Guo, and costs the `storedData` term and a factor 2 ([the exact theorem](theorem.md#the-exact-theorem)).
- **Backward calls.** A program may also ask for the inverse of the permutation.
- **The accounting.** The price of passing on a call, the count of calls and of checking, and the rounding of the exact bound to one line ([where the four bits go](theorem.md#where-the-four-bits-go)).

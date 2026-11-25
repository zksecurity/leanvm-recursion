# Evidence

What is proved when Keccak-f is replaced by a uniformly random permutation, how it enters the theorem, and what separates the hypotheses on Keccak from a theorem. The [README](../README.md) gives the summary.

In short: each of the four games is proved hard against a random permutation, also for an adversary that stored data about the permutation in advance. That part of the argument is a theorem. The step from a random permutation to Keccak-f is assumed in the hypotheses, and the last section says what they leave unproved.

In this page $\pi$ is a uniformly random permutation of the 1600-bit state and Keccak-256 is the sponge over $\pi$. In the games, an adversary's queries to $\pi$ and $\pi^{-1}$ and the evaluations of checking its records are together at most $e$ on every run. For awareness, an adversary asks $\pi$ and $\pi^{-1}$ at most $Q$ times, and $e = Q + w$, with $w$ the evaluations of checking its records.

## The games against a random permutation

These theorems are part of the proof of the end theorem. They bound the four local games' ideal advantages (`LocalGame.idealAdvantage`, [the games](games.md#the-bound-against-a-random-permutation)), and through the average in the hypotheses they bound the event.

They are proved in three steps, each pinned in `Recursion/IdealTheorems.lean` with Lean's three axioms:

1. **Without stored data** (`saltedIdealTheorems`, `RecursionStatement/Salted/Ideal.lean`): the collision game is won with probability at most $e^2 (2^{-256} + 2^{-508})$, and a game with share $\delta$ of bad challenges at most $e \cdot \delta + 7e^2 \cdot 2^{-256} + e^2 \cdot 2^{-508}$.
2. **From preset edges** (`saltedPresetTheorems`, `RecursionStatement/Salted/Preset.lean`): $\pi$ is uniform among the permutations that contain $P_0$ edges fixed in advance. Each bound grows by $2P_0(1 + 2^{-1000}) \cdot 2^{-256} + (2eP_0 + 7e^2) \cdot 2^{-512} + e \cdot 2^{-760}$ (`presetBadBound`). The reason is that every chain of calls the check makes starts at a state with the salt or the seed in its first lanes and capacity zero, and continues by capacities of fresh answers, so it meets a preset edge only with that probability.
3. **With $S$ stored bits** (`adviceTheorems`, `RecursionStatement/Salted/Advice.lean`): a first stage sees all of $\pi$ and writes $S$ bits; then the salt is drawn and a second stage plays. The transfer from preset edges to stored bits of Coretti, Dodis and Guo [CDG18, Theorem 1] is proved in Lean (`AdviceTransfer`, `RecursionStatement/Advice.lean`). With it, the four games are within `collisionBound S e` and `zeroTestBound δ S e` for $6(S + 512)e + e \le 2^{590}$ (`SaltedLocalGamesAdvice`). The proof of the end theorem rewrites these bounds in the terms `birthday` and `storedData` (`idealAdvantage_collision_le`, `idealAdvantage_challenge_le`).

## Awareness against a random permutation

This is evidence beside the theorem, not part of its proof. In the experiment of the proof-challenge game, the list is read off the adversary's queries instead of being taken from its output (`RecursionStatement/Salted/Awareness.lean`, pinned as `chainAwarenessTheorems`).

- *A chain.* A transcript of queries holds a chain for a byte string $m$ when some of its forward queries, in order, absorb the blocks of $m$'s padding from the zero state, each query's input having the capacity of the state before it.
- *The list.* Under the seed $\sigma$, the list is the strings $x$ whose keyed input $\sigma \mathbin{\Vert} 0^{240} \mathbin{\Vert} x$ has a chain (`chainList`). With stored data, the transcript is the second stage's, after the salt.
- *The bounds.* Awareness fails at some proof of the records with probability at most $e \cdot 2^{-128} + 10e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508}$ without stored data (`SaltedChainAwarenessRpm`); that plus `presetBadBound` from $P_0$ preset edges, for $P_0 + e \le 2^{590}$ (`SaltedChainAwarenessPreset`); and `zeroTestBound proofError S e` $+ 6e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508}$ with $S$ stored bits, for $6(S + 512)e + e \le 2^{590}$ (`SaltedChainAwarenessAdvice`). The same bounds hold for awareness and the proof-challenge game's events together (`SaltedChainEventsRpm`, `SaltedChainEventsPreset`, `SaltedChainEventsAdvice`).

In words: against a random permutation, a prover that lists the keyed inputs it hashed after the salt is aware, whatever it stored before.

The list is read off chains because the list read as leanVM's extractor reads a query log is emptied by one forward query at a state of capacity zero with an answer of capacity zero, which a stored edge provides for free (`ReplayShadowed`). Other queries hide no chain (`ChainListMonotone`), the chain list contains the extractor's list (`QueriedListInChainList`), and without preset edges the two agree except with probability at most $8Q^2 \cdot 2^{-512}$ (`ChainReadingAgrees`).

## The Keccak-f inside doom

leanVM proves Keccak-f inside its own proofs, in two segments of twelve rounds, and commits to the input states and to the states between the segments. Its doom, which defines the bad challenges of the proof-challenge game, evaluates Keccak-f on committed rows. In every game, at Keccak-f and at a random permutation alike, this doom stays the fixed one ([the games](games.md#the-hypotheses)). The following results are about it, for leanVM's verifier with one public input and for the salted verifier with a second one; they are not statements about Keccak and do not enter the theorem.

- Doom is computed with the two segments as parameters (`doomAt`, `RecursionStatement/Doom.lean`; `doomAt₂` for two public inputs, `RecursionStatement/SecondDigest/Doom.lean`). It reads them at most at $2^{37}$ states, computed from the history at a boundary (`segmentKeysBound`), and along a group only at those states (`segmentDoomReadsKeys`, `segmentDoomReadsKeys₂`). At Keccak's segments it decides the verifier's doom on reachable histories (`splitDoomDecides`, `leanVmDoomDecides₂`).
- At any two functions in place of the segments, bijective or not, a group's escape from a doomed reachable boundary, discounted by the proof of work, is at most $2^{-128}$ (`segmentDoomSparse`, `segmentDoomSparse₂`).
- When the permutation is $V \circ U$ for two independent uniform permutations and doom may read both halves, group escapes on an accepted listed history are bounded (`SplitGroupEscape`, `guestHalvesSplitEscape`, `RecursionStatement/Split.lean`). The same holds for the salted verifier, with the seed and the keyed hash over $V \circ U$ and an adversary that is given the salt and the seed (`SaltedSplitGroupEscape`, `guestHalvesSaltedSplitEscape`, `RecursionStatement/SplitSalted.lean`). In both, the adversary asks the two halves and their inverses separately, holds no data stored about them, and the list is read off its queries.

## Statements that compute their own challenge

Two published attacks break the Fiat–Shamir transform for every concrete hash function by making a statement compute its own challenge: through uncommitted computation deep enough to evaluate the hash [KRS25], and through a hashed program that generates the statement [Fen26]. A fact that bears on their preconditions is proved for both leanVM's verifier with one public input (`verifier_root_absorbed_before_challenge`) and the salted verifier with a second public input (`saltedVerifier_root_absorbed_before_challenge`, `Recursion/RootGuard.lean`): in every run, each challenge is the sponge's output on everything absorbed before it, and both halves of every earlier commitment's root are among what was absorbed.

## What separates the hypotheses from a theorem

- **Keccak-f is one fixed permutation.** The theorems above are about a uniformly random permutation. An average over permutations does not bound the advantage at one particular permutation. The hypotheses assume that at Keccak-f it is at most twice the average.
- **The doom is fixed.** The hypothesis on the proof-challenge game also covers the relation between the Keccak-f inside doom and the permutation that computes the challenges, which the random-permutation model does not see.
- **The price of a call.** No lower bound on what Keccak-f costs to compute on the machine is proved. One program without tables computes it within 13,196 steps (`keccakFProgram_computes`, `keccakFProgram_price`, `Recursion/KeccakPrice/Price.lean`); a program with tables can take fewer. Read as a statement about all computations, the theorem at a price `c` assumes that no program of at most $2^{64}$ bits computes Keccak-f in fewer than `c` steps ([README](../README.md#the-assumptions-about-keccak)).
- **Awareness** is an assumption about provers. It is proved against a random permutation for the records of one game and the list read off queries, not for the extracted tree and the list an adversary outputs.

## References

- [CDG18] Sandro Coretti, Yevgeniy Dodis and Siyao Guo. *Non-uniform bounds in the random-permutation, ideal-cipher, and generic-group models.* CRYPTO 2018. [ePrint 2018/226](https://eprint.iacr.org/2018/226)
- [Fen26] Giacomo Fenzi. *How to prove more false statements: Fiat–Shamir limitations on (generated) R1CS.* [ePrint 2026/1838](https://eprint.iacr.org/2026/1838)
- [KRS25] Dmitry Khovratovich, Ron D. Rothblum and Lev Soukhanov. *How to prove false statements: practical attacks on Fiat–Shamir.* CRYPTO 2025. [ePrint 2025/118](https://eprint.iacr.org/2025/118)

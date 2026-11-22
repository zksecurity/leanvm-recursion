# Evidence for the hypotheses

What is proved about the four hypotheses on Keccak and about awareness when Keccak-f is an ideal permutation, and what separates those theorems from the hypotheses. The [README](../README.md) gives the summary.

For an ideal permutation the hypothesis is a theorem, at each of the four games. In these statements Keccak-f[1600] is a uniformly random permutation $\pi$ of the 1600-bit states, Keccak-256 is the sponge over $\pi$, the adversary queries $\pi$ and $\pi^{-1}$ at most $Q$ times, and $e = Q + w$ with $w$ the evaluations of checking its records.

- **Without advice** (`saltedIdealTheorems`, `RecursionStatement/Salted/Ideal.lean`): the collision game is won with probability at most $e^2 \cdot 2^{-256} + e^2 \cdot 2^{-508}$, and each other game at most $e\,\delta + 7e^2 \cdot 2^{-256} + e^2 \cdot 2^{-508}$ at its density $\delta$. These are within the hypothesis's bounds at every $S$.
- **From preset edges** (`saltedPresetTheorems`, `RecursionStatement/Salted/Preset.lean`): the adversary fixes beforehand a consistent list of $P_0$ edges of $\pi$, and $\pi$ is uniform among the permutations that contain them. Each bound grows by $2P_0(1 + 2^{-1000}) \cdot 2^{-256} + (2eP_0 + 7e^2) \cdot 2^{-512} + e \cdot 2^{-760}$. The reason is that the challenger's chains of calls start at states with the salt or the seed in their first lanes and capacity zero, and continue by capacities, so they meet the preset edges only with that probability.
- **Against $S$ bits of advice** (`adviceTheorems`, `RecursionStatement/Salted/Advice.lean`): $\pi$ is drawn, a first stage that sees all of it writes $S$ bits, then the salt is drawn and the second stage plays. The transfer from preset edges to advice of [CDG18, Theorem 1, part 2] is proved in Lean (`AdviceTransfer`), and with it the four games are won with probability at most the hypothesis's bounds `collisionBound S e` and `zeroTestBound δ S e`, for $6(S + 512)e + e \le 2^{590}$.

So a program that holds collisions, proofs or tables computed from the permutation before the salt does not win the local games more often than the hypothesis allows, when the permutation is ideal. This covers any precomputation that fits in $S$ bits, which is what the salt is for.

Three things separate these theorems from the hypothesis.

- **Queries and steps.** The ideal-model theorems count an adversary by its queries to $\pi$ and $\pi^{-1}$. The main theorem counts a program by its steps of the cost machine, through $e = t/\tau + w$. No theorem connects the two.
- **The Keccak-f inside doom.** leanVM's proof system proves Keccak-f[1600] inside its own proofs, so leanVM's doom evaluates Keccak-f on committed rows. In the ideal model the permutation that computes the challenges is ideal and the Keccak-f inside doom stays the fixed function. The hypothesis also asserts that the Keccak-f evaluated inside doom has no usable relation to the Keccak-f that computes the challenges, which the ideal-model proofs do not see. The repository's results on a permutation split in two halves are evidence for this, for leanVM's verifier with one public digest; [the games](games.md) states them.
- **One fixed function.** Averaging over a random permutation does not certify one fixed permutation.

**Awareness against an ideal permutation** (`chainAwarenessTheorems`, `RecursionStatement/Salted/Awareness.lean`). In the experiment of the game of a proof's challenge groups, the list is read off the adversary's queries instead of being taken from its output.

- *A chain.* A transcript of queries holds a chain for a byte string $m$ when some of its forward queries to $\pi$, in the transcript's order, absorb the blocks of $m$'s padding one after the other from the zero state: each query's input has the capacity of the state before it, the zero state and then the answer of the query before.
- *The chain reading.* Under the seed $\sigma$, the list is the strings $x$ whose keyed input $\sigma \,\|\, 0^{240} \,\|\, x$ has a chain in the adversary's transcript (`chainList`). With advice, the transcript is the second stage's, after the salt is drawn.
- *Without advice* (`SaltedChainAwarenessRpm`), awareness is broken at some proof of the records with probability at most $e \cdot 2^{-128} + 10e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508}$.
- *From $P_0$ preset edges* (`SaltedChainAwarenessPreset`), at most that bound plus the preset term above, for $P_0 + e \le 2^{590}$.
- *Against $S$ bits of advice* (`SaltedChainAwarenessAdvice`), at most `zeroTestBound proofError S e` $+ \, 6e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508}$, for $6(S + 512)e + e \le 2^{590}$, through the transfer `AdviceTransfer`.
- *Jointly with the proof game* (`SaltedChainEventsRpm`, `SaltedChainEventsPreset`, `SaltedChainEventsAdvice`), the same bounds hold for the awareness events and the events of the game of a proof's challenge groups together, at that list.

In plain words: for an ideal permutation, a prover that lists what it hashed after the salt was published is aware, whatever it stored before.

The list is defined by chains because the list as leanVM's extractor reads a query log is not robust to stored edges: one forward query at a state of capacity zero with an answer of capacity zero empties it (`ReplayShadowed`), and an adversary that fixed such an edge before the salt, or holds it as advice, has it for free. Other queries hide no chain (`ChainListMonotone`), the chain reading holds the extractor's reading (`QueriedListInChainList`), and without preset edges the two agree except with probability at most $8Q^2 \cdot 2^{-512}$ (`ChainReadingAgrees`).

The theorem's awareness is at the list the adversary outputs. The ideal-model statements say that, against an ideal permutation, the list of the keyed inputs it queried after the salt is a list at which awareness is broken only with these probabilities. They are about the records of one game, not about the tree, and they count queries, not steps.

The references are listed in [the games](games.md#references).

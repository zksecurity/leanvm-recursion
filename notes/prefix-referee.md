# Referee report on the prefix designs, and the repaired statement for design S

Research note, 2026-11-20. A referee report on [salted-prefix.md](salted-prefix.md), written to find what is wrong in it, followed by a statement of the hypothesis and the main theorem for its design S. It reads the repository at revision `78b5a2f` and leanVM's formalization at `8d96fc4`. Nothing here is checked by Lean, and no Lean was run. Section 8 lists what I checked against a source and what I did not.

## Verdicts in short

**The proofs for design A hold. The theorem claimed for design S does not follow from them: in design S the value that keys a node's hashing is a hint of that node's execution, tied to the salt only by an equation between two Keccak-256 digests of which one side is free, and the proof gives that equation a term of order $S q^2 \cdot 2^{-256}$ and not the advice term the note states.** I have no program that beats the stated bound in the model with advice. The step that fails is in the game with preset edges, where I give the adversary, and the route of the note cannot give less than that term. Section 7 states the games, the hypothesis and the theorem for design S with this term in them, and with the three defects of the earlier hypothesis removed.

| Result | Verdict | What is wrong, and the repair |
|---|---|---|
| Use of the transfer theorem [NUB18, Theorem 1] | Correct | Statement, conditions and $P_0$ are right. As in the earlier report, the combined query count needs a cap on the size of the adversary's output. |
| Lemma S1 (chains from the salt) | Correct | The six events are complete and the bound is right. "Identical until Bad" has to be read as an inequality between the two experiments, which the proof supplies. |
| Consequence of lemma S1 | Correct under its condition | The condition is that every call of the challenger is tainted. It holds in design A. It fails in one game of design S. |
| Lemma S2 (design A without advice) | Correct with a repair, from statements only | The salted seed inputs are a new seeding family, or the present one after a relabelling of the duplex function; either is a short argument the note does not give. The Lean theorems it cites are for the unsalted protocol. |
| Theorem S3 (design A, five games with advice) | Correct given lemma S2 | The constant needs $q \ge 5$. Its batching game is acceptance with a false child claim, not `BatchBad`. |
| Local bounds of section 1.5 (design A) | Correct for CR and ZT-M; a sketch for ZT-P and ZT-B in which I found no failing step | The density of ZT-P is the larger of two proved quantities, not `roundError` alone. |
| Variants V1 and V2 | Correct to the level claimed | No error found. |
| Section 3.1, the unchanged guest: transcripts | Correct | For a node whose seed is $\sigma$. |
| Section 3.1, the unchanged guest: statement digests | Wrong as stated | A statement digest binds the seed only as a collision in which one input does not start with $\sigma$. The game is not a game of tainted calls. |
| Proposition S4 (DA needs the guest's hash calls) | Correct, given the advice of advice.md | No error found. |
| Section 3.4 (a proof's trees) | A sketch, as marked | The arithmetic is right. |
| Section 3.5 (a selectable salt costs $S q^2 \cdot 2^{-256}$) | Correct as an upper bound | The same count applies to design S itself, which the note does not say. |
| Section 3.6, the prices | "Statement digest: nothing to pay" is wrong | The price is the term of section 3.5. The other prices are right as upper bounds. |
| Design S, theorem of section 4.2 with $\alpha_S$ | Not proved | The collision game has an input the adversary chooses without the salt. The repaired bound has $(12(S+512)+2)\,q^2 \cdot 2^{-256}$ for it. It also holds only for a program fixed before the salt, and lemma S2 needs a further argument because the hash key is an answer of the oracle. |
| Design S for the fixed Keccak (section 4.2) | Inherits the three defects of the earlier hypothesis | Repaired in section 7. |
| Costs in permutation calls (section 4.3) | Correct | Node 1, level-0 leaf 4, DA cell 16, two for the prefix state. I did not referee the line counts beyond the family totals, which agree with the files. |

## 1. The transfer theorem and lemma S1

**The note states [NUB18, Theorem 1, part 2] correctly and lemma S1 is correct. I could not break the lemma on any of the cases the brief lists.**

**The transfer.** The theorem is on printed page 9: for $N \ge 16$ and an unpredictability application that is $((S,T,p),\varepsilon')$-secure in the bit-fixing model with $P \ge 6(S + 2\log\gamma^{-1})\,T^{\mathrm{comb}}$, the application is secure with advice for $\varepsilon \le 2\varepsilon' + 2\gamma$. The models are on printed pages 7 and 8: the first stage hands the list of at most $P$ pairs to the oracle and outputs $S$ bits, and the challenger is an oracle algorithm of the second phase, so a salt drawn by the challenger is drawn after the list. The combined query complexity is defined on printed page 9 as the queries of the second stage and the challenger merged into one algorithm. It has to be a bound for every attacker, so each game needs a cap on what the challenger computes on the adversary's output, as the earlier report says.

**Lemma S1, the comparison.** Bad is defined in the isolated experiment. What is needed is that the two views are within $\Pr[\mathrm{Bad}]$ in statistical distance. The proof gives this in two parts. First, while no event has occurred, the two experiments classify every query the same way: a tainted forward query is not an input of $\pi'$ (first invariant), an untainted one is not an input of $\pi''$ (monotone taint), and an inverse query on a value of $Y_T$ is answered from the table in both. Second, a fresh answer is uniform outside a set in the isolated experiment and outside a larger set in the real one, and the difference of the two sets is event 3, 4 or 5. Events 1, 2 and 6 are needed for the first part only. They are events of the common view, so no inequality in the other direction is needed for them.

**The cases of the brief.**

- *Inverse queries.* An inverse query on a value $\pi''$ returned is answered by its input in both experiments. A value submitted to an inverse query first and returned by $\pi''$ later is event 3, because $Y_U$ contains it. A fresh inverse answer that is a root, or whose capacity is that of an earlier tainted answer, is event 6. A fresh inverse answer whose capacity a later tainted answer takes is event 2, because $X_U$ contains inverse answers. A fresh inverse answer that is an earlier tainted input is event 5. I found no case outside these.
- *Chains the adversary starts in the middle.* A forward query at a state of the adversary's choice is untainted and enters $X_U$. A tainted chain can reach it only if a fresh tainted answer has its capacity, which is event 2. A backward walk from a preset input reaches a tainted chain only through event 6 or event 2.
- *Calls whose rate part the adversary chooses.* A call with the capacity of a tainted answer is tainted whatever its rate, and is answered by $\pi''$. This is what the plain game allows as well, so nothing is lost.
- *The duplex.* It overwrites lanes 0 to 15 and keeps lanes 16 to 24, so it keeps lanes 17 to 24, and its calls are tainted by the definition. That the definition ignores lane 16 makes more calls tainted and does no harm.
- *A prefix that is not block-aligned.* In design A the first block holds $\rho$ and up to 104 bytes of the input. The root set is defined by lanes 0 to 3 and the capacity alone, so the first call is a root for every input.
- *An untainted answer that takes a tainted capacity.* The next call on that capacity is tainted by the definition and answered by $\pi''$ in both experiments. No event is needed for the comparison. It matters in section 5, where a chain of $\pi'$ has to stay in $\pi'$.

**The constants.** The six events sum to the stated bound: $p P_0$, then $2(P_0+q) \cdot 2^{-512}$, $2(P_0+q)/N$, $2q/N$ and $2q/N$ per query, and $2\eta + 2q \cdot 2^{-512}$ per inverse query. For design A, $p = 2 \cdot 2^{-256}$ and $\eta = 2^{-767}$ are right. In theorem S3 the step $8q^2 + 4q + q \cdot 2^{-252} \le 9q^2$ needs $q \ge 5$, which every game meets through the challenger's own calls. The values at $S = T = 2^{64}$ are right: $P_0 \approx 2^{130.6}$ and $\alpha_A \approx 2^{-123.4}$.

**The citations.** [NUB18, Theorem 5] is on printed page 16 with its proof on pages 16 and 17; the bit-fixing bound and the event "no prefixed supernode is reachable from IV" are as the note says, and the proof charges an inverse query $i \cdot 2^r/(2^{r+c} - (i-1+P))$, the counterpart of event 6. [RON18, Theorem 17] is on printed page 30 and gives $\varepsilon' + P/K$. The term $(q^2 + qP_0) \cdot 2^{-512}$ has the form of the known attack: [TSS22, abstract and Theorem 4.1, printed page 15] give collisions at a random capacity value with advantage of order $ST^2/2^c$.

## 2. Lemma S2 and what the Lean statements give

**The statements of the Lean theorems give what lemma S2 uses for design A, after one short argument about the seeds. None of them is a theorem about a salted protocol.**

- **`transfer2`** is stated for a padding, an initial state `iv`, an honest part `pre` with the hash only, an adversary with the hash and both directions of the permutation, an honest part `post` with the hash and direct calls that meet `Duplex iv NF`, a bound `q` on the cost of the whole game, and any predicate of the value `post` returns. `keccak256_transfer2` is its instance at the zero state with the term $q^2 \cdot 2^{-508}$. A direct call is admissible when its capacity, bytes 136 to 199, is that of the initial state or of an earlier direct answer, and the block it adds has the top bit of byte 135 clear (`Admissible`, `keccakNF`). A seed input with $\rho$ in lanes 8 to 11 has zero capacity and zero in lane 16, so design A meets the discipline. The salt is drawn in `pre` and handed to the adversary, which the statement allows.
- **The cost `q`** counts each hash call by the blocks of its padded input (`queryCost2`), each call by itself. So in design S the two prefix blocks count once per hash call in the term $2^{-508}$, although the guest computes them once. The effect is a constant of at most 9 in front of a term that does not matter.
- **The two-oracle theorem** `romSound` takes any program, certificate and seeding family (`Seeds`), with the conditions `cap0`, `refs` and `inj`. The repository's theorems (`coreEvents_rom`, `batching_rom`, `membership_rom`, the collision statements) are instances at the present seedings. A seed input with $\rho$ in lanes 8 to 11 is not the present seeding. Two repairs are available. Either the salted seeding is given as a new family, for which the three conditions hold by the same reasons. Or the duplex function is relabelled, $F'(s) = F(s \oplus \rho$ in lanes 8 to 11$)$ on states of zero capacity and $F' = F$ elsewhere, which is again a random function, and the salted protocol over $(H, F)$ is the present one over $(H', F')$ unless a duplex state has zero capacity. The note's sentence "seeds that still have zero capacity and still name the statement" is the first repair without the instance.
- **A win that reads the log.** `transfer2` is about a predicate of what `post` returns. The games of theorem S3 whose list is the adversary's log need the companion statement on paths (`pathsOf_ideal2`), which the repository's permutation-model theorems use (`rpmT_le_rom`). The note does not name it. It is stated for the same game shape, so I count this as an omission.
- **The simulation by an adversary with $H'$** is right: queries without the prefix are answered by coins, and the list of the two-oracle game is the set of inputs whose prefixed form was queried.

## 3. Theorem S3, the local bounds and the variants

**Theorem S3 follows for design A, with the qualifications the earlier report made for theorem 3 of the design note. The local bounds are as the note marks them.**

- **Theorem S3.** In design A every byte string the challenger hashes starts with $\rho$, whatever the adversary outputs, so the condition of the consequence of lemma S1 holds for all games, the collision games with adversarial seeds and programs included. The arithmetic of $\alpha_A$ is right for $q \ge 5$.
- **The qualifications that carry over.** The batching game is the acceptance game of `batching_rom`. The Keccak-f inside leanVM's doom stays the fixed function while the permutation that hashes is ideal. With a salt in the guest the program of the game depends on the salt.
- **Local bounds.** For CR the backward induction on two inputs with one digest is immediate in the two-oracle model, where a hash is one oracle call. For ZT-M the tree under a root is fixed when the root is first referenced in a seed input, by order, uniqueness and stability, and the cells are told from the nodes by their length. For ZT-P and ZT-B the note gives no argument beyond "the same with another link". I went through the argument of the design note with a 576-bit link for duplex calls and found no step that fails. Two points of the earlier report stay open and I did not close them: whether a group's opening of columns depends on its challenges, and whether the cells absorbed by the batching determine the child claims.
- **The density in ZT-P.** A group that opens no column is charged with the share of bad challenges on the larger list, which `BadChallengesDensity` bounds by $2^{-128}$ directly. A group over complete words is charged with the certificate's escape bound, whose supremum is `roundError`. The first is not bounded by `roundError` by any statement I found. So the local bound and the hypothesis have to use the larger of the two, which section 7 calls $\delta_P$.
- **Variants.** V1 needs `transfer2` at an initial state with $\rho$ in the capacity, for which it is stated, and a seeding family without `cap0`, as the note says. V2 is design A with a longer prefix.
- **A question the note leaves open for A, V1 and V2.** Sections 1 and 2 treat the protocol over oracles and do not say how the salt reaches the guest. If it is a constant, the bytecode depends on the salt. If it is a hint, it has to be bound to the public input, and section 5 applies.

## 4. What must be salted

**Proposition S4 is correct. Section 3.5 is correct as a count. One price of section 3.6 is wrong.**

- **Proposition S4.** The row space has dimension 256 over $\mathbb{F}_2$ and one Merkle root, the test at any $z$ is $\mathbb{F}_2$-linear into 192 bits, so the passing rows have dimension at least 64, and a nonzero one has weight at most 2176 against a distance of 16385. The adversary can compute the rule's output because all its inputs exist before the node runs. The existence probability $1 - e^{-64} - 2^{-43}$ is the count of advice.md with $8q_*^2/2^{1600}$ at $q_* < 2^{777}$. The step from a valid execution to an accepted proof is completeness, which the note states as an assumption.
- **Section 3.4** is a sketch and says so. The count of codewords under given leaf digests and the figure $2^{-11}$ are computed correctly from their inputs.
- **Section 3.5.** A fresh digest that the adversary can choose among $q$, against $P_0$ preset inputs, costs $q(P_0 + q) \cdot 2^{-256}$ per place where it is carried, and $24(S+512)\,q^2 \cdot 2^{-256} = 2^{-59.4}$ at $S = q = 2^{64}$ for two places. This is an upper bound from the transfer and the note says that it claims no attack of that size.
- **Section 3.6, the DA-claim digest.** The figure $2P_0 \cdot 2^{-192} = 2^{-60.4}$ is right although the adversary tries many roots: a preset input holds one root in its first 32 bytes, so each preset input can be met by one root only, and the union is over preset inputs.
- **Section 3.6, the claim-list digests.** Right, with one consequence the note should state: if they stay unkeyed, the theorem keeps an excluded event for collisions of the unkeyed Keccak-256, and the reduction to local games of section 7 does not cover them.
- **Section 3.6, the statement digest.** "Nothing to pay" is wrong. Section 5 gives the reason and the price.

## 5. Design S: the seed as the salt's carrier

### 5.1 The failing step

**The value that keys a node's Merkle, DA and claim-list hashing is the seed that the node's execution read as a hint. It equals $\sigma$ unless two different Keccak-256 inputs, one starting with $\sigma$ and one starting with a seed of the adversary's choice, have one digest. This is not a collision of the keyed hash, and the note's proof does not bound it.**

**What the Lean statements say.** The node relation takes the seed as an argument, and the guest's theorem returns a decoding with whatever seed the execution used, such that the digest of that seed and the decoded statement is the public input (`ExplainsPublicInput`). The tree proof then uses the binding of the statement digest: the decoded seed is the deployed one and the statements agree, or a candidate pair is a collision (`node_sound`, through `decoded_binds`). The parent, or the outer verifier, fixes the public input as $K(\sigma \,\|\, \cdots)$ with its own seed. The node's execution checks $K(s' \,\|\, \cdots)$ against it for its hint $s'$. Nothing else ties $s'$ to $\sigma$: a program cannot see the seed of the transcript of its own proof.

**What the note claims.** Section 3.1 says that every statement digest is a hash with a prefix that depends on the salt, so that statement-digest collisions have the bound of theorem S3, and section 4.2 says that every call of the challenger is tainted. Both hold for the pair of inputs of two statements under the seed $\sigma$. For the pair that matters when the decoded seed is not $\sigma$, the challenger hashes $s' \,\|\, \cdots$, whose first call is not in a root set. In the isolated experiment that chain is answered by $\pi'$, which contains the preset edges, and the adversary of the plain game cannot answer the challenger's calls. The consequence of lemma S1 does not apply.

**The adversary in the game with preset edges.**

- *Game.* The challenger draws $\rho$, computes $\sigma$ and hands both over. The adversary outputs $x$ and $x'$, and wins if $x$ starts with $\sigma$, $x'$ does not, and $K(x) = K(x')$.
- *First stage.* It fixes a seed $s^*$ and $P_0$ inputs $x'_i = s^* \,\|\, i$ of one block each, and presets the $P_0$ edges at their padded blocks to outputs with pairwise different first four lanes $d_i$.
- *Second stage.* It computes $K(\sigma \,\|\, j)$ for $j = 1, \dots, q$, one call each, and outputs $(\sigma \,\|\, j,\ x'_i)$ when the digest is $d_i$.
- *Success.* Each digest is uniform given the list, so the success is $1 - (1 - P_0 \cdot 2^{-256})^q$, about $q P_0 \cdot 2^{-256}$. With $P_0 = 6(S+512)\,q$ this is $6(S+512)\,q^2 \cdot 2^{-256}$, which is $2^{-61.4}$ at $S = q = 2^{64}$, above any bound of the form $\varepsilon^{\mathrm{plain}} + \Pr[\mathrm{Bad}]$ with the terms of $\alpha_S$.

So the bit-fixing bound that the transfer needs is false for this game with the note's terms, and the theorem of section 4.2 is not proved. This is the count of the note's own section 3.5: the public input is a fresh digest that the adversary chooses among $q$, and the execution's check of it is an unsalted hash that has to meet it.

**What the event gives the adversary.** Everything. A node whose execution runs under $s'$ needs no stored collision: its decoded statement can be an empty statement of a leaf, proved honestly, while the statement its parent holds for the same public input lists any claims. The extracted tree then shows the two preimages (`DigestCollisionAt`), so the event is visible, and it has to be charged.

**What the proof does give (new here, on paper).** In the isolated experiment, off Bad and off the event that a fresh answer of $\pi'$ takes the capacity of a tainted answer, the chain of $x'$ is answered by $\pi'$ throughout or it is tainted from some call on. In the first case the two digests are the first four lanes of a tainted answer and of an output of $\pi'$, and for each such pair the one sampled later is uniform over at least $N - P_0 - q$ states, so the pairs agree with probability at most $(q P_0 + q^2/4)(1 + 2^{-1000}) \cdot 2^{-256}$ in all. In the second case both digests are answers of $\pi''$ for different inputs, which costs $q^2 \cdot 2^{-257}$ and terms in $2^{-512}$. After the transfer, for $8 \le q$ and $q, S \le 2^{250}$:

```math
\Pr[\text{seed link}] \;\le\; \big(12(S+512) + 2\big)\,q^2 \cdot 2^{-256} + \alpha_S(S, q), \qquad \alpha_S(S,q) = \big(24(S+512)\,q + 6\big) \cdot 2^{-256} + \big(24(S+512) + 16\big)\,q^2 \cdot 2^{-512} .
```

At $S = q = 2^{64}$ this is $2^{-60.4}$, against a main term of $2^{-63}$. It is below the main term for $S \le 2^{61.4}$ bits at $q = 2^{64}$.

**Whether the stated bound is true.** I do not know. With $S$ bits of advice I found no better program than a table of about $S/2^{13}$ stored preimages with their digests, met by $T$ online digests, which wins with probability about $S\,T \cdot 2^{-269}$, and a search without advice at $T^2 \cdot 2^{-258}$. Both are below $\alpha_S$. A proof of a term linear in $S\,T$ would have to work in the model with advice directly, for a collision between a fresh row and the rest of a function known in advance. I did not find one in the papers I read and I have none.

### 5.2 The other points of the brief

- **A node proved under another seed, a child with another seed.** These are the event of section 5.1 at a node and at its child. The outer verifier uses $\sigma$, and an explained node passes its own seed to its children, so by induction every node of the tree has the seed $\sigma$ unless the event occurs at it. A node's own proof is always checked under its parent's seed; only what the node checks is under its hint.
- **The relation between the salt, the IV and the seed.** $\sigma = K(\rho \,\|\, \text{tag} \,\|\, \text{bytecode})$ is evaluated by the outer verifier alone, about $4.9 \cdot 10^5$ permutation calls, once per salt. The guest never sees $\rho$. The adversary cannot vary $\sigma$ for the guest. For another program it can: a program chosen after the salt gives a seed chosen among $q$, and section 3.5 applies to it. So the theorem of section 4.2 is a theorem for programs fixed before the salt, which is enough for the tree and should be in the statement. The repository's ideal games that range over programs do not carry over to design S as they are.
- **"Computed once per execution".** There is no gap if the two calls on the prefix are instructions of the guest on the cells of the seed that also enter the statement digest and the children's seed calls, so that the node relation says that every keyed hash of the node is $K(s \,\|\, 0^{240} \,\|\, x)$ for the decoded seed $s$. If the state after the prefix were a hint, the adversary would choose it, and a state whose capacity it prepared for brings back the stored pairs of collision-finder.md for every salt. The statement of section 7 fixes the first reading.
- **Lemma S2 for design S.** The sentence "$H_\sigma$ is Keccak-256 on prefixed inputs" is not enough. The key is the answer of the oracle at the seed's preimage, so the verifier is not the present one at a hash with a fixed prefix, and the two-oracle theorem has one oracle for the seeding and the run. The repair: for the guest's bytecode, let $H^*$ be $\sigma$ at the IV input and $H(\sigma \,\|\, 0^{240} \,\|\, x)$ at every other $x$. Given $\rho$, $H^*$ is a uniformly random function, because its arguments are different inputs of $H$ (the IV input starts with a nonzero byte, so $\rho \,\|\, \text{tag} \,\|\, \cdots$ is never $\sigma \,\|\, 0^{240} \,\|\, x$). The salted verifier is the present one over $H^*$, because it never hashes the IV input as data (the present proof uses the same fact, `ivInput_length_mod`), and an adversary with $H$ is simulated by one with $H^*$ and coins. This holds for a program fixed before the salt.
- **The three sponges.** The note seeds the batching with $\sigma$ and the label's digest and the DA challenge with "a value derived from $\sigma$". A derived value costs one more term $P_0 \cdot 2^{-256}$. Seeding with $\sigma$ in lanes 0 to 3 costs nothing more, and then a transcript, a batching and a DA challenge start at one state when the public input, the label's digest and the DA root agree. In the two-oracle model this does no harm to the local games, which charge a challenge at its first call whoever else uses the state. Section 7 fixes a seed input with the label's digest in lanes 8 to 11 for the DA challenge.
- **The prefix call and the transcript.** The first call on the prefix, $\pi(\sigma \,\|\, 0)$, is the seed call of a transcript with public input zero. A statement digest that is zero is a preimage of zero, and the next calls differ unless 1024 bits of an answer are given values. I see nothing to use here.
- **The padding blob.** Replacing the root of a padding row by a fixed digest makes a row whose blob root is that digest a second reading of one commitment. It is a preimage of a constant and costs one more value in the collision event. Section 7 takes the other option, the root computed under $H_\sigma$.

## 6. Programs against design S

**No program of the three notes wins against design S, and I constructed none that wins for a noticeable share of salts. The strongest I found is the seed link of section 5.**

| Program | Why it fails against design S |
|---|---|
| Four-way colliding DA cells (advice.md, section 3) | Cells are hashed from the state after the prefix, whose capacity is fresh. The stored equalities are for other states. |
| P1: two pairs of blocks with colliding capacities, 544 bytes (collision-finder.md) | The pairs exist for every state by pigeonhole, and they are stored for one capacity. The capacity after the prefix meets it with probability $2^{-512}$ per stored structure (event 2 of lemma S1). |
| P2 and P3: one structure per cell position, $N$ copies | The same. |
| P4 and P5: rare wins, plain pairs | The same. |
| A root that reaches the message through any 32-byte window; two tables of subtrees | The theorem of section 7 has no message, and DA nodes are keyed. |
| Two tables that steer a hash to one stored digest for a product set | The tables fix a capacity after the first block. Under $H_\sigma$ and in the statement digest the first block follows a fresh state or starts with $\sigma$. |
| A stored batching solution; a stored proof; a DA root fixed in advance | Each transcript starts at a call with $\sigma$ in lanes 0 to 3. |
| Whole stored words under one root (salted-prefix.md, section 3.4) | Leaves and nodes are keyed. |
| A table of answers for $n$ salts | It wins with probability $n \cdot 2^{-256}$, below the advice term. |
| A generator that prints the advised program | The printed program is fixed before the salt. |
| Listing one of two openings after the challenge | It needs a collision under $H_\sigma$, found after the salt, and then another program wins CR. |

**Programs I constructed.**

- *The seed link.* The program holds $M$ preimages $s_i \,\|\, a_i$ of statement digests of empty leaf statements under seeds of its choice, with their digests. On the salt it computes digests of root statements with false claims under $\sigma$ until one is a stored digest, and proves the stored leaf honestly for that public input. Resources: $M \cdot 2^{13}$ bits about, $T$ evaluations. Success in the ideal model: about $T M \cdot 2^{-256}$, and $T^2 \cdot 2^{-258}$ without a table. It wins the game SEED of section 7 and is within its bound.
- *A program chosen after the salt.* Outside the tree theorem, which fixes the guest.
- *Inputs of two kinds under one key.* A DA-claim preimage is 64 bytes, like a node, and a statement preimage starts with $\sigma$, like a keyed input. The first overlap exists today. The second needs two claim-list digests that are zero. I found nothing to use.
- *A node that hands down a claim to a child under another seed, an unkeyed claim list.* These reduce to the seed link or are excluded by keying the claim lists.

**What is not covered by any salt.** Signature verification inside the guest stays unsalted Keccak. The theorem's conclusion is that a signature verifies, so advice about the signature schemes is outside it.

## 7. Design S, repaired: games, hypothesis, reduction, bound

### 7.1 The objects

$K$ is Keccak-256 and $f$ is Keccak-f[1600]. The guest $G$ is one bytecode for all salts.

- **Salt and seed.** $\rho$ is uniform in $\{0,1\}^{256}$ and $\sigma = \sigma(\rho) = K(\rho \,\|\, \text{tag} \,\|\, \text{bytecode of } G)$.
- **Keyed hash.** $H_s(x) = K(s \,\|\, 0^{240\text{ bytes}} \,\|\, x)$ for a seed $s$.
- **Digests under a seed $s$.** Claim lists and DA claims are hashed with $H_s$. The statement digest is $D_s(\text{stmt}) = K(s \,\|\, d_1 \,\|\, d_2 \,\|\, d_{\mathrm{DA}} \,\|\, \text{cells})$ with $d_1, d_2$ the two claim-list digests under $H_s$, as `statementPreimage` has it today.
- **Sponges under a seed $s$.** A proof's transcript starts at $f(s \,\|\, \text{pub} \,\|\, 0)$, the batching at $f(s \,\|\, \lambda_B \,\|\, 0)$ and the DA challenge $z_s(R)$ at $f(s \,\|\, R \,\|\, \lambda_M \,\|\, 0)$ followed by one squeeze, where $\lambda_B$ and $\lambda_M$ are the unkeyed Keccak-256 digests of the two labels and each field is four lanes. The first two are the note's. The third is my choice where the note says "a value derived from $\sigma$".
- **Commitments under a seed $s$.** A proof's leaves and nodes and the DA cells and nodes are hashed with $H_s$, padding rows included.
- **The node relation** $\mathrm{NodeRelation}_S(\text{bytecode}, s, \text{stmt}, w)$ is the present one with every hash and sponge above taken under the seed $s$, and with each child verified by the deferring verifier with IV $s$, hash $H_s$ and public input $D_s$ of the child's statement.
- **The outer verifier** computes $\sigma$, verifies the root proof with IV $\sigma$ and hash $H_\sigma$ on the public input $D_\sigma(\text{stmt})$, checks the deferred claim against the bytecode, and checks that the statement's DA digest is $H_\sigma(R \,\|\, z_\sigma(R) \,\|\, 0^8)$ for the DA root $R$, or zero without one. This is $\mathrm{RootAccepted}_\rho$.
- **The tree extractor, the events of a proof, awareness and "held"** are the present definitions with the answers $H^*$ of section 5.2 for the hash, $f$ for the permutation, and $\sigma$ for the deployed seed. Signature verification is unchanged.

### 7.2 Players and resources

A player is a program $B$ of leanVM's cost machine, run on the input $(\rho, \sigma(\rho))$.

- **Length.** $\ell(B)$ is the length in bits of $B$ under a fixed injective binary encoding of programs, in which every number of the program (literals, tags, positions, function indices) is written out. `MachineProgram.size` is not such a length: it counts a tag or an index as one whatever its value.
- **Budget.** $t$ bounds the price of the run, as `treeOutput` does today.
- **Check cost.** For an output $o$ and a game $G$, $\mathrm{cost}_G(o)$ is the number of evaluations of $f$ in the game's check of $o$, counted as `queryCost2` counts: each Keccak-256 call by the blocks of its padded input, each sponge call as one, and the seed's own hash once. An output with $\mathrm{cost}_G(o) > w$ loses. The cap $w$ is a parameter of the game.

### 7.3 The five local games

Each is a predicate of the player's output at the fixed Keccak, for the salt $\rho$. The first two replace the one collision game of the design note.

- **CR.** Output a list of byte strings, each starting with $\sigma$ or equal to $\rho \,\|\, \text{tag} \,\|\, \text{bytecode}$. Win if two different ones have one Keccak-256 digest.
- **SEED.** Output pairs $(x, x')$. Win if for some pair $x$ starts with $\sigma$, $x'$ does not, and $K(x) = K(x')$.
- **ZT-P.** Output a list $L$ and pairs of a public input and a proof of $G$. Win if $L$ with the IV input has no collision under $H^*$ and some pair has a witness escape on $L$ (`WitnessEscape` at the answers $H^*$ and $f$, with the seeding at $\sigma$).
- **ZT-B.** Output pairs of the claims of fewer than 17 children and batching hints. Win if some pair has a bad batching challenge (`BatchBad`) at $f$ from the batching seed under $\sigma$.
- **ZT-M.** Output pairs of a root $R$ and a matrix. Win if some matrix opens $R$ at $z_\sigma(R)$ under $H_\sigma$ and has a row that is not a codeword.

$\mathrm{Adv}^G_B(t, w)$ is the probability over $\rho$ that $B$, run within $t$, gives an output of check cost at most $w$ that wins $G$.

### 7.4 The bounds

Three densities enter, each defined without the hash that computes the challenge and each with a proved bound.

- $\delta_P$: the supremum over public inputs and reachable boundaries of the larger of the certificate's escape bound and the share of bad challenges (`badShare`), each discounted by the proof of work before the group. $\delta_P \le 2^{-128}$ by `leanVmCert_bound` and `badChallengesDensity`.
- $\delta_B$: `batchingError` $= 17 \cdot 2^{-191}$.
- $\delta_M$: `membershipError` $\le (2^{14}-1) \cdot 2^{-192}$.

For $S$ bits and $e$ evaluations, with $\alpha_S$ as in section 5.1:

```math
\begin{aligned}
U_{\mathrm{CR}}(S,e) &= e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508} + \alpha_S(S,e), \\
U_{\mathrm{SEED}}(S,e) &= \big(12(S+512)+2\big)\,e^2 \cdot 2^{-256} + \alpha_S(S,e), \\
U_{X}(S,e) &= 2e\,\delta_X + 14\,e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508} + \alpha_S(S,e) \quad \text{for } X \in \{\mathrm{P}, \mathrm{B}, \mathrm{M}\}.
\end{aligned}
```

### 7.5 The hypothesis

**Hypothesis $\mathrm{LI}_S(\tau)$ (local ideality of the salted Keccak at $\tau$ steps per evaluation).** For every program $B$, every budget $t$, every cap $w$ and each of the five games,

```math
\mathrm{Adv}^G_B(t, w) \;\le\; U_G\big(\ell(B),\ \lfloor t/\tau \rfloor + w\big).
```

Every quantity is in the statement: the encoding behind $\ell$, the budget, the cap, the three densities, the constants of $U_G$ and the one parameter $\tau \ge 1$.

**How the three defects are removed.**

- *The constant.* There is no existential constant. The hypothesis is one statement for each $\tau$, and the theorem below holds for each $\tau$. It has no factor $\kappa$: a factor on the budget is a change of $\tau$, and the bounds carry the factor 2 of the transfer already.
- *The challenger's calls.* They are counted, through the cap $w$ on the check cost of the actual output. The player that writes a long list it never hashed is charged for the list.
- *The cost of an evaluation.* $\tau$ is not a property of an implementation. $\mathrm{LI}_S(\tau)$ gets weaker as $\tau$ decreases, and at $\tau = 1$ it says that $t$ steps buy at most $t$ attempts, which no program contradicts by computing Keccak-f cheaply. A larger $\tau$ is a claim that no program gets an attempt in fewer than $\tau$ steps. The price of leanVM's compiled Keccak-f, 335259, is an upper bound on one implementation and supports no such claim; by the machine's price rules (a word operation per 64-bit limb read or written) I expect a few thousand steps to be possible, which I did not work out.

**What the hypothesis still asserts about Keccak.** That the fixed permutation does no better than a random one on these five games for programs fixed before the salt, and, in ZT-P, that the Keccak-f evaluated inside doom has no relation to the Keccak-f that computes the challenges which a program can use. The second is the assumption of the present theorem and the salt does not change it; astra-diagonalization-boundary.md is the repository's treatment of it.

### 7.6 The reduction

**Taken as given.** None of these exists for a salted guest today; each is a theorem about the present system.

1. A guest $G$ with one bytecode and a decoder, with the guest's knowledge-soundness theorem for $\mathrm{NodeRelation}_S$ and every seed: on every valid execution the decoder outputs a seed $s$, a statement and a witness with $D_s(\text{stmt})$ equal to the public input, $\mathrm{NodeRelation}_S$ under $s$, and at most 16 children.
2. The statement about one proof (`singleProofCore`) for the verifier with IV $\sigma$ and hash $H_\sigma$, at the answers $H^*$ and $f$.
3. The step from a deferring run to a full run for a given IV, and with it the soundness of the children at an explained node outside a bad batching challenge (`verify_of_verifyDeferred`, `children_sound`).
4. The binding of the statement digest for two seeds (`StatementDigestBinds`), with the claim lists under their seeds.
5. The tree extractor as a program that computes $H_\sigma$ at the listed inputs, with its size $\ell_E$ in bits and its budget $t_E$ as a function of the list's length, the depth and the root statement's size.
6. Unchanged and stated for any answers and any program: `escapeInBadChallenges`, `badChallengesDensity`, `leanVmCert_bound`.

**Theorem R (reduction, design S).** Assume 1 to 5. Let $A$ be a program, $t$ a budget, $d$ a depth, and $\lambda$, $b$ bounds on the length of the output's list and on the sizes of its inputs and of the root statement. Let $B$ be the program that runs $A$ on $(\rho, \sigma)$, runs the tree extractor on the output, and writes the records below. Then $\ell(B) \le \ell(A) + \ell_E + \ell_W$, $B$ runs within $t' = t + t_E + t_W$, its records have check cost at most a number $w = w(d, \lambda, b)$, and

```math
\Pr_\rho\big[\,\mathrm{RootAccepted}_\rho \wedge \text{a claim of the root not held} \wedge \text{no awareness break}\,\big] \;\le\; \sum_{G} \mathrm{Adv}^G_B(t', w),
```

the event being about $A$'s output within $t$ and within the bounds $\lambda$, $b$, and the sum being over the five games.

**The records and the proof.** By the tree statement (`applicationSoundness` over the givens), an accepted root with a claim not held has, at some node of the extracted tree, an awareness break, a list collision, a witness escape, a bad batching challenge, a statement-digest collision, a DA-claim collision or a bad membership challenge.

- An awareness break is excluded by the event.
- A list collision gives two different strings among $\rho \,\|\, \text{IV input}$ and $\sigma \,\|\, 0^{240} \,\|\, x$ for listed $x$ with one digest: CR. $B$ writes the list in this form.
- A statement-digest collision at a node with decoded seed $s' \ne \sigma$ gives $x = $ the preimage under $\sigma$ of the statement the parent holds and $x' = $ the preimage under $s'$ of the decoded statement, with $K(x) = K(x')$ because both are the public input: SEED. $B$ writes this pair for every decoded node.
- A statement-digest collision at a node with decoded seed $\sigma$ is a collision between two statement preimages under $\sigma$ or between two claim lists under $H_\sigma$: CR. $B$ writes the candidates.
- A DA-claim collision is a collision under $H_\sigma$: CR. $B$ writes the two preimages, computing $z_\sigma(R)$ with three evaluations.
- A witness escape with no list collision is ZT-P on the list and the node's public input and proof; with a list collision it is CR.
- A bad batching challenge is ZT-B on the node's child claims and hints, and a bad membership challenge is ZT-M on the node's root and matrix.

A union bound gives the inequality. $w$ is the seed's hash, the blocks of the list, and per node the verifier's run, six digest candidates, one batching and one matrix. $\square$

**Corollary (the number).** Under $\mathrm{LI}_S(\tau)$, with $S = \ell(A) + \ell_E + \ell_W$ and $e = \lfloor t'/\tau \rfloor + w$,

```math
\Pr_\rho[\,\cdots\,] \;\le\; 2e\,\big(2^{-128} + 2^{-177}\big) + \big(12(S+512) + 45\big)\,e^2 \cdot 2^{-256} + 8\,e^2 \cdot 2^{-508} + 5\,\alpha_S(S, e).
```

**Reading.** The term in $S e^2$ is the seed link, and with the extractor's budget inside $e$ it is the larger term for programs of moderate size.

| $e$ | where it comes from | main term | seed-link term |
|---|---|---|---|
| $2^{90.1}$ | $\tau = 1$, depth 2, a list of $2^{20}$ inputs, the extractor's proved budget | $2^{-36.9}$ | $S \cdot 2^{-72.2}$: equal to the main term at $S = 2^{35.3}$ bits, $2^{-32.2}$ at $S = 2^{40}$ |
| $2^{71.7}$ | the same at $\tau = 335259$, which section 7.5 does not support | $2^{-55.3}$ | $S \cdot 2^{-109.0}$ |
| $2^{64}$ | no extractor in the budget (the tree form below) | $2^{-63}$ | $S \cdot 2^{-124.4}$: $2^{-60.4}$ at $S = 2^{64}$, equal to the main term at $S = 2^{61.4}$ |

**The tree form.** The same five bounds can be assumed for the events on $A$'s own extracted tree at $A$'s budget, as the theorem on `main` does. Then $e = \lfloor t/\tau \rfloor + w$ and the last row applies. This assumes more, namely that running the extractor does not help, and its statement contains the extractor.

**A change of design that removes the seed-link term.** If the seed is part of the public input, next to the statement digest, the guest reads it from there, hands the same value to each child's public input, and the outer verifier supplies $\sigma$ at the root. Then the node's seed is $\sigma$ by the single-proof statement, the game SEED and its term go, and the bound is the one the note states. The cost is a public input of four cells in place of two, in the verifier's seed call and in the guest's entry and child verifier. A statement digest of 512 bits in place of 256 has the same effect on the term and the same cost in cells. I did not size either against leanVM's per-function proofs.

### 7.7 Is the hypothesis a theorem in the random-permutation model with advice?

**Yes, in the form with queries in place of steps, with the constants of section 7.4, by the note's proofs and the two additions of section 5. Two of the five bounds rest on sketches.**

**Statement.** Let $\pi$ be uniform, let the first stage write $S$ bits, let the second stage make at most $T$ queries to $\pi^{\pm 1}$, and let the challenger of game $G$ draw $\rho$ after the first stage and check the output within $w$ calls. Then for $e = T + w \ge 8$, $S, e \le 2^{250}$ and the guest's bytecode fixed before $\pi$, the second stage wins $G$ with probability at most $U_G(S, e)$, where in ZT-P the Keccak-f inside doom is the fixed function.

**Proof, with the status of each step.**

1. The transfer to preset edges at $P_0 = \lceil 6(S+512)\,e \rceil$ doubles the bit-fixing bound and adds $2 \cdot 2^{-256}$. Checked against the paper.
2. Lemma S1 with the root sets $\{$lanes 0 to 3 are $\rho$, zero capacity$\}$ and $\{$lanes 0 to 3 are $\sigma$, zero capacity$\}$: every call of the challengers of CR, ZT-P, ZT-B and ZT-M is tainted, because every string hashed starts with $\rho$ or $\sigma$ and every sponge starts with $\sigma$. $\Pr[\mathrm{Bad}] \le 2P_0(1 + 2^{-1000}) \cdot 2^{-256} + (2eP_0 + 4e^2) \cdot 2^{-512}$ plus terms below $e \cdot 2^{-765}$. Checked, the second root set by the argument of the note's section 3.1, which is right for this use.
3. `transfer2` takes each of these four games to two random functions at $e^2 \cdot 2^{-508}$. From the Lean statement, which gives what is used.
4. In the model with two random functions: CR at $e^2 \cdot 2^{-257}$, checked; ZT-M at $e\,\delta_M + 7e^2 \cdot 2^{-256}$, checked; ZT-B and ZT-P at $e\,\delta_B$ and $e\,\delta_P$ plus the same term, by the argument of the design note for another link, which the earlier report found correct for design B and which is a sketch here. If a group's opening of columns can depend on its challenges, $2e\,\delta_P$ becomes $4e\,\delta_P$.
5. SEED is bounded in the isolated experiment directly, as in section 5.1. New here, on paper, not refereed.

So $\mathrm{LI}_S$ is true of the ideal family for adversaries with any $S$ bits about the permutation, and a program that holds collisions, proofs or tables computed before the salt does not refute it. What it adds for the fixed Keccak is section 7.5's last paragraph.

## 8. What I checked and what I did not

**Checked against the papers**, downloaded as ePrint PDFs: [NUB18] the models and Definition 1 (printed pages 7 and 8), the combined query complexity and Theorem 1 (page 9), Theorem 5 and its proof (pages 16 and 17); [RON18] Section 6.1, Theorem 17 with its proof (page 30) and Corollaries 18 and 19 (pages 30 and 31); [TSS22] the abstract and Theorem 4.1 (page 15). All agree with the note where it cites them.

**Checked against the Lean sources**, by reading statements and definitions: `transfer2`, `keccak256_transfer2`, `Duplex`, `Admissible`, `keccakNF`, `queryCost2` and the state layout; `Seeds` and `romSound`; `coreEvents_rom`, `coreEvents_rpm`, `batching_rom`, `membership_rom`, `digestCollision_rpm`, `listCollision_rpm` as stated; `seedInput`, `duplexInput`, `squeeze`, `fiatShamirIvWith`, `verifyDeferredWith`; `statementPreimage`, `statementDigest`, `daClaimDigest`, `NodeRelation` and its four parts, `ExplainsPublicInput`, `collisionCandidates`, `StatementDigestBinds`; the DA commitment and `membershipChallengeWith`; `node_sound` and `applicationSoundness`; the events of one proof, `BadChallenges`, `EscapeInBadChallenges`, `BadChallengesDensity`; the five games; the price rules of the cost machine.

**Not checked.**

- The guest's source and its proofs. What I say about the seed as a hint rests on the Lean statements and on salted-formal.md.
- The proofs of the Lean theorems, of which I read statements.
- The two points left open by the earlier report (column openings and challenges; the batching's cells and the child claims).
- The count of advice.md behind proposition S4, and the sketches of the note's section 3.4.
- The note's line counts below the level of a family, and its ranking of the variants.
- Whether a term linear in $S\,T$ can be proved for the seed link with advice. It is open.
- The price of a cheap Keccak-f on the cost machine.

## Sources

- [NUB18] *Non-Uniform Bounds in the Random-Permutation, Ideal-Cipher, and Generic-Group Models.* [ePrint 2018/226](https://eprint.iacr.org/2018/226).
- [RON18] *Random Oracles and Non-Uniformity.* [ePrint 2017/937](https://eprint.iacr.org/2017/937).
- [TSS22] *Time-Space Tradeoffs for Sponge Hashing: Attacks and Limitations for Short Collisions.* [ePrint 2022/1009](https://eprint.iacr.org/2022/1009).
- Notes of this repository: [salted-prefix.md](salted-prefix.md), [salted-design.md](salted-design.md), [salted-referee.md](salted-referee.md), [salted-formal.md](salted-formal.md), [advice.md](advice.md), [result-shapes.md](result-shapes.md), [collision-finder.md](collision-finder.md), [astra-diagonalization-boundary.md](astra-diagonalization-boundary.md).

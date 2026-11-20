# Referee report on the salted design's paper proofs

Research note, 2026-11-20. A referee report on [salted-design.md](salted-design.md), written to find what is wrong in it. It reads the repository at revision `77c3a9c` and leanVM's formalization at `8d96fc4`. Nothing here is checked by Lean, and no Lean was run. Section 9 lists what I checked against a source and what I did not.

## Verdicts in short

**No result of the note is wrong in a way I could not repair, and the errors I found are in the statements around the proofs: the simulator of lemma 2, the hypothesis of section 4.3, and what theorem 5 is conditional on.** The hypothesis as written fails for two reasons that have nothing to do with Keccak, both of them accounting, and it is trivially true under its own quantifiers. I found no generic strategy against the four games once the accounting is fixed.

| Result | Verdict | What is wrong, and the repair |
|---|---|---|
| Use of the transfer theorem [NUB18, Theorem 1] | Correct | The statement, the conditions and the constant $\alpha$ are right. A game whose win reads the adversary's query log is not an application in the paper's sense; the paper's proof covers it. The combined query count needs a cap on the size of the adversary's output. |
| Lemma 1 (salt isolation) | Correct | The four events are complete and the bound is right. "Identical conditional laws" has to be read with an inequality between the two experiments, which the proof supplies. |
| Lemma 2 (simulation) | Correct with repairs | The simulator as written is distinguishable with two queries: it answers a last block with nonzero bytes beyond its length through $H$. One event is missing from the list (two honest hash chains meeting). The constant $4Q_*^2$ survives both repairs for $Q_* \ge 2$. |
| Theorem 3 (five games with advice) | Correct given lemma 2 repaired | Its batching game is acceptance with a false child claim, not `BatchBad`. The ideal permutation is the one that hashes; the Keccak-f inside the proved statements stays the fixed function. |
| The event $\mathsf{Col}$ and facts (a), (b), (c) | Correct with a repair | $\mathsf{Col}$ must count the strings a call references in its own input. The stated bound already has room for it. |
| CR | Correct | No error found. |
| Lemma 4 (charging at the first call) | Correct with a restatement | It is stated for $k$ challenges starting at $u$; the uses need a set of answer sequences of variable length, and in one use the first answer carries no challenge. The proof is the same. |
| ZT-M | Correct | The challenge is the answer of the call after the seed call, not of the seed call. Immaterial. |
| ZT-B | Correct | `BatchBad` is the event bounded, and its density is per challenge. I did not check that the absorbed cells determine the child claims. |
| ZT-P | Correct, as far as I could break it | The reachability step taken on trust is a proved lemma. The proof of work is treated correctly. "Determined at the first call of the group" holds under four conditions listed in section 5. |
| Theorem 5 (the reduction) | The union bound is correct; "no hypothesis" is not | It is conditional on a guest program that does not exist and on its soundness proof, for every salt. The reduction's resources omit some work. |
| Hypothesis of section 4.3 | Defective as written | Trivially true because $\kappa$ is existentially quantified; at small $\kappa$ false in the ideal model for CR, by a player that outputs a long list it never hashed; and its number rests on $c_K$, an upper bound used as a lower bound. |
| Corollary 6 (the number) | Arithmetic correct | The sentence on the tree form states the implication the wrong way round. The number $2^{-55}$ depends on $c_K$ for 18 of its bits. |
| The design as a mode | Acceptable over an ideal permutation, with costs | It is the salt-and-counter iteration of [HAIFA07] over a truncated Keccak-f, and a duplex with 256 bits of carried state. The keyed-sponge literature does not support it, because the salt is public. |

## 1. The transfer theorem

**The note states [NUB18, Theorem 1, part 2] correctly, the games meet its conditions, and the constant is right.** The theorem is on printed page 9 and its proof in Appendix A.3, printed pages 33 and 34, from Lemma 16, printed page 30.

- **The statement.** For the random-permutation model as the one-key case of the ideal cipher, with $N \ge 16$: if an unpredictability application is $((S,T,p),\varepsilon')$-secure in the bit-fixing model for $P \ge 6(S + 2\log\gamma^{-1})\,T^{\mathrm{comb}}$, it is $((S,T,p),\varepsilon)$-secure with advice for $\varepsilon \le 2\varepsilon' + 2\gamma$. With $\gamma = 2^{-256}$ the condition is $P \ge 6(S+512)\,q$, as the note has it. The proof for the ideal cipher needs only $P \ge 2(S + 2\log\gamma^{-1})\,T^{\mathrm{comb}}$; the factor 6 comes from the generic-group case, so the note's $P_0$ is larger than needed by a factor 3 and $\alpha$ could have 4 in place of 12.
- **Who draws the salt and when.** The challenger is a single-stage oracle algorithm that interacts only with the second stage (Section 2, printed pages 7 and 8), so a salt drawn by the challenger is drawn after the advice. In the bit-fixing model the first stage fixes the list before the challenger runs. This is what lemma 1 needs.
- **Inverse queries.** The model's main interface answers forward and backward queries, and Lemma 16 is proved for distinguishers that make both.
- **What the second stage knows.** In the bit-fixing model of the paper the second stage receives only the $S$ advice bits, not the list. The note proves its bit-fixing bound for a second stage that knows the list, which is more than needed.
- **The challenger's queries.** $T^{\mathrm{comb}}$ counts the queries of the second stage and the challenger together, and the note's $q = Q_*$ is that count. It has to be a bound that holds for every attacker. The challenger hashes whatever the adversary outputs, so the games need a cap on the size of that output: the number of records, the length of each, and the total length of the list $L$ in CR and ZT-P. The note caps the records by $N$ and leaves the list uncapped. Section 7 shows that this is not a formality.
- **A win that reads the query log.** In theorem 3 the list of the awareness and witness games is read off the adversary's queries. The paper's challenger does not see the second stage's queries, so this is not an application as defined on printed page 8. It is still covered: the proof applies Lemma 16 to the combination of second stage and challenger as one distinguisher, and the output of that distinguisher may depend on its whole transcript. The same conclusion follows inside the paper's definitions by letting the challenger relay the adversary's queries, which leaves $T^{\mathrm{comb}}$ unchanged.

## 2. Lemma 1

**Correct as stated. I could not break it, and I checked the inverse queries case by case.**

- **The right reading of "identical until Bad".** Bad is defined in the isolated experiment. What the bound needs is that every transcript without Bad is at least as likely in the real experiment as in the isolated one; then the statistical distance is at most $\Pr[\mathrm{Bad}]$. The proof gives this. At each step the law of the answer conditioned on no bad event is the same in both experiments, and the probability of no bad event is at least as large in the real one: for event 2 because $(D/K - s)/(U - s) \le (D/K)/U$ when $s$ salted inputs are already used and $D/K \le U$, and for events 3 and 4 because the bad event has probability zero in the real experiment.
- **Inverse queries on values the random function returned.** A value $y = R(x)$ returned earlier is answered by $x$ in both experiments. A value submitted to an inverse query first and returned by $R$ later is event 3, which counts "a value submitted to an inverse query" among the values in use. A value returned by $R$ and later returned by $\pi'$ on an unsalted input is event 4. A fresh inverse answer that is a salted input, whether or not $R$ was already queried there, is event 2. A salted forward query at a preset input is event 1. I found no case outside the four.
- **The bound.** $P_0/K$, then $2/K$, $(P_0+q)/D$ and $2q/D$ per query, sum to the stated $(P_0+2q)/2^{256} + (3q^2 + qP_0)/2^{1600}$ under $P_0 + q \le D/2$.
- **The consequence.** The reduction to a random function without advice is right: the reduction draws the salt itself, samples $\pi'$ lazily around the list, and answers inverse queries on values of $R$ from its table. It needs every call of the challenger to be a salted forward call, which holds in design B. The arithmetic for $\alpha(S,q)$ is right for $q, S \le 2^{256}$.
- **The citation.** [RON18, Theorem 17] is on printed page 30 and gives $\varepsilon_0 + P/K$ for a salt prefixed to every oracle query, as the note says.
- **The remark on min-entropy in section 2** holds for a salt that is independent of the permutation and of the advice and has min-entropy $k$. "Given the advice" should read that way: a salt correlated with the advice is outside the model.

## 3. Lemma 2

**Correct after two repairs. The simulator as written is not sound, and the list of bad events misses one case.**

**Error 1: last blocks outside the image of the encoding.** The simulator answers a last block "with a uniform state whose lanes 0 to 3 are $H$ of the message that $p$, $B$ and the tag's length encode". The map from messages to sequences of (block, tag) pairs is injective, as the note says, but it is not onto, and the simulator inverts it on inputs outside its image.

- *Distinguisher.* Take the tag of a last block at index 0 with length 1, and two payloads that agree on their first byte and differ in a later byte. Query $R$ at both with chaining value 0. The simulator returns two states with the same lanes 0 to 3, the digest of the one-byte message. A random function returns two states that differ there except with probability $2^{-256}$. Two queries, advantage $1 - 2^{-256}$.
- *The same defect* arises for a last block with length above 128, for a last block of length 0 at an index above 0 (the simulator would read it as the message of the path, whose honest last call is one index earlier), for a block that is not the last with a nonzero length field, and for nonzero unused bits of the tag word.
- *Repair.* Answer through $H$ only when the call is in the image of the encoding: the unused tag bits are zero, a block that is not the last has length field zero, a last block has length between 1 and 128 or is the empty message at index 0, and its bytes beyond the length are zero. Every other call gets a uniform answer and records nothing. The honest part never makes such a call, so the rest of the proof is unchanged.

**Error 2: a missing event.** Event 1 covers a repeated key in the simulator's tables, which hold the adversary's calls. It does not cover two hash chains computed by the honest part, for messages the adversary did not complete, that reach the same chaining value at the same index. Then $H^R$ gives one digest to two messages and $H$ does not. The probability is at most $(Q_* - q_A)^2/2^{257}$. With it the sum of the events is at most $(1.5\,x^2 + 1)\,Q_*^2 + 2Q_*$ over $2^{256}$, for $x = q_A/Q_*$, which is at most $4Q_*^2/2^{256}$ for $Q_* \ge 2$. So the stated constant holds.

**What I tried and could not break.**

- *Calls out of order.* A call whose chaining value has no path or no lift gets a uniform answer, as a random function gives. It can matter only if that chaining value is produced later, by the simulator (event 2) or by the honest part (event 3).
- *Hash chains that share prefixes.* They share calls up to the first differing block, in both worlds. The block index in the key of the path table is needed and is there.
- *Duplex calls with chosen capacity.* In the model with $R$ the adversary supplies four chaining lanes, not nine capacity lanes. The simulator queries $F$ only at lifted capacities, so the adversary it defines is a restricted two-oracle adversary, which is enough. The map from calls with a lift to inputs of $F$ is injective because a lift contains its chaining value.
- *The adversary's view.* Every simulated answer is uniform and independent of the earlier ones, as for $R$, so the adversary cannot detect the simulation. The bad events are only about agreement with the honest part.
- *Whether 256 bits of chaining are enough.* For the claimed term, yes: every event is a coincidence of 256-bit values. The term $Q_*^2/2^{256}$ is then the limit of the design, where the present functions have $Q'^2/2^{508}$; the present bounds already have $9Q^2/2^{256}$.
- *The duplex discipline.* The seed inputs of the three transcripts have zero capacity (`seedInput`), and every later state keeps the capacity of the previous answer (`duplexInput`). An honest state whose chaining lanes are zero by chance is in event 4.

**Two limits the note does not state.** The block index has 32 bits, so the hash is defined for messages below $2^{39}$ bytes and longer inputs must be rejected. The lemma has no phase in which the honest part computes before the adversary; none of the games needs one.

## 4. Theorem 3

**The theorem follows from lemmas 1 and 2 and the transfer, and the values of $\varepsilon^{\mathrm{rom}}$ are the proved two-oracle bounds.** I read the statements `coreEvents_rom`, `batching_rom`, `membership_rom` and the three collision statements, and the numerical lemmas `coreBound_le` and `membershipBound_le`. The doubling and the term $8Q_*^2 \cdot 2^{-256}$ are computed correctly.

Three qualifications.

- **The batching game of theorem 3 is not the game of ZT-B.** `batching_rom` bounds the event that the bounded batching program accepts while a child claim is false. `BatchBad`, the event of the repository's batching game and of ZT-B, is bounded directly in section 3.5 and not by theorem 3. The note's "each game of the repository" hides this.
- **Which permutation is ideal.** In the two-oracle theorems the oracle hashes and derives challenges, while the statements proved, and leanVM's doom, are about programs that run the fixed Keccak-f. Theorem 3 inherits this: it is a theorem about proofs verified with the ideal permutation of programs whose `KECCAK` instruction is the real one. It is not the salted system with Keccak-f replaced everywhere.
- **The guest contains the salt.** With a deployment salt the guest program is a function of $\rho$. The two-oracle bounds and the density theorem hold for every program, so this does not hurt theorem 3, but the game's program is drawn with the salt and the statement should say so.

## 5. The four local games

### The event Col and the three facts

**Correct with one repair.** $\mathsf{Col}$ compares a fresh answer's link with the strings referenced by earlier calls. It must also compare it with the strings referenced by the call itself. Otherwise a node whose payload contains its own digest, or a hash block whose chaining value is its own link, is not excluded, and fact (a) fails for it. A call references at most five strings, so the count per fresh answer is at most $(Q_*-1) + 1 + 5Q_* = 6Q_*$, within the stated $6Q_* + 1$.

The count of five is right for the calls that matter: a 64-byte node (chaining value and two halves) and a duplex call (chaining value, three pairs of consecutive scalars inside it and one pair with the preceding call). A root is absorbed as two scalars of 128 bits each, in lanes $4i, 4i+1, 4i+4, 4i+5$ of the payload (`pendingLanes`, `digestFromHalves`), so "two consecutive scalars" is the right notion, and the pair that straddles two calls is needed. The first block of a statement preimage holds four digests at offsets 0, 32, 64 and 96 (`statementPreimage`), which $\mathsf{Col}$ does not list; none of the three zero-testing proofs uses a reference of that kind.

Facts (a), (b) and (c) follow as argued. For (c) I checked the induction from the root down: the call that outputs the root precedes the reference, each child's last call precedes its parent's, and each block's call precedes the next. So no opening under a root can be added after the root is first referenced.

### CR

**Correct.** The backward induction is right, and it uses the injectivity of the encoding at the right place: equal last calls have equal index, so equal block count. The bound $Q_*^2/2^{257}$ needs the challenger's hashing of the output inside $Q_*$.

### Lemma 4

**Correct, and it should be restated.** The conditional step is sound: at the first query of $u$ the answer is uniform, and if the next call of the chain had been made earlier, the fresh answer's link would equal a chaining value referenced by an earlier call, which is in $\mathsf{Col}$. The set $\mathcal{B}_u$ has to be a function of the log before $u$ and of $u$'s input alone, defined for every first query of a duplex call whether or not a win follows; the proofs below define it that way.

The statement is narrower than its uses in two respects. A group's length can depend on the challenges, because the verifier program branches on them, so the set is a set of sequences that the program reads one challenge at a time, as `esc` is defined, and not a set of $k$-tuples. And the first answer may carry no challenge of the group: the proof-of-work answer in ZT-P, and the seed call's answer in ZT-M. Stating the lemma for a set of sequences of answers of consecutive calls from $u$, with measure taken under uniform answers, covers both.

### ZT-M

**Correct.** The DA challenge is one squeeze after the seed call (`membershipChallengeWith`): two permutation calls, the challenge being lanes 0 to 2 of the second answer. So $u$ is the seed call with a set of pairs whose first entry is free, or $u$ is the squeeze call, whose chain behind it holds the root; both give the bound.

"It fixes one matrix" needs two details, and both hold. Matrices with different row counts under one root would make one digest the link of a cell's last call and of a node's call, which uniqueness excludes because the last block's length is in the tag. A matrix and the same matrix with padding rows appended have the same padded cells, and the first row that is not a codeword is the same row in both, so one accept set serves every winning matrix.

### ZT-B

**Correct. `BatchBad` is the event the note bounds, and the density is per challenge.** `BatchBad` is `LambdaBad` or a bad round. `LambdaBad` says that some gap is not zero and that the lambdas' combination of the gaps vanishes; the lambdas are the powers $\lambda^0, \dots, \lambda^{2n-1}$ of one challenge for $n \le 16$ children (`lambdaPowers`), so the bad challenges are roots of a nonzero polynomial of degree at most 31. `BadRound` $j$ says that the round's gap polynomial is not zero and vanishes at the round's own challenge. Each challenge has its own squeeze call, since the round's two values are read between two challenges, so lemma 4 with one challenge per call gives $Q_D$ times the largest density, and the number of challenges of one batching is not a factor. `batchε` at 17 is $34/2^{192}$, above both densities.

One step I did not check: that the cells absorbed before the first challenge (`cellsBeforeChallenge`) determine the child claims that `gapsB` reads. If two lists of child claims had the same cells, one call would carry two bad sets and the bound would double.

### ZT-P

**I could not break it. The two Lean theorems give what the note uses.**

- **`EscapeInBadChallenges`** is stated for every pair of answer functions and every $L \subseteq L'$ without a collision in $L'$, and gives a boundary $h'$ that is the prefix, of the same length as $h$, of the history read on $L'$, with the group's end a reachable history and the challenges bad on $h'$. I read its proof (`leavesDoom_badChallenges`): the witness reading with fewer columns is the history read on $L$ itself.
- **`BadChallengesDensity`** is stated for every program, every reachable boundary and the program after it, and bounds $2^{-\min(g,64)}$ times the share of bad challenges by $2^{-128}$. I read the statement and the docstrings of its proof, not the proof.
- **The reachability step is a proved lemma.** `reachable_of_prefix` (`Recursion/Escape.lean`) says that a prefix of an interactive run is one, and the proof of `EscapeInBadChallenges` uses it for the same purpose. The step the note took on trust is closed.
- **Proof of work.** The compiled verifier absorbs the nonce, squeezes once, and checks that the low $g$ bits of the first lane of that answer are zero (`run`, `powOk`); the history records only `Ev.grind g`, and the boundary of the following group ends with that event (`grindBits`). So the call that absorbs the nonce is the first call of lemma 4, its answer passes with probability $2^{-\min(g,64)}$, and the group's challenges are the answers of the next calls, which carry no waiting scalar. Each nonce is a new first call with the same $h'$, which is how the bound charges grinding. This matches the factor in `BadChallengesDensity`.
- **"The history read on the larger list is determined at the first call of the group."** It holds off $\mathsf{Col}$, under four conditions that the note uses without stating all of them. First, $\mathsf{Col}$ includes a call's own references, as repaired above. Second, $L'$ is the set of byte strings whose whole chains are in the final log, and the challenger hashes $L$ and the IV input, so that $L \subseteq L'$ and $L'$ has no collision. Third, every prover message before the group is absorbed: scalars, both halves of each root and the nonce are (`run`), so the chain behind $u$, together with $u$'s own payload for scalars still waiting, fixes the stream prefix, and the public input is the four lanes in the seed call. Fourth, the rows of earlier openings are fixed by the words and the positions, which holds because an accepted opening under a collision-free list returns the word's leaf. Given these, the words under the absorbed roots as $L'$ lists them are the words as the log before $u$ lists them, by fact (c).
- **The case with openings.** Whether a group opens columns is a matter of the program's position; I rely on the docstring of the density proof for this ("the query groups open columns") and did not check it. If it depended on the challenges, the two cases would give two sets at one call and a factor 2. In the case of complete words the history on $L$ equals the history on the log before $u$, the boundary is doomed, and `leanVmCert_bound` gives the measure with the same discount.

## 6. Theorem 5 and corollary 6

**`applicationSoundness` gives every disjunct the reduction needs.** Its conclusion is: the claims are held, or a `NodeEvent` at a node, or a DA claim collision, or a bad membership challenge at a node. `NodeEvent` is `Unaware`, `ListCollision`, `EscapeAt`, `BatchBadAt` or `DigestCollisionAt`. `Unaware` is excluded by the event. `ListCollision`, `DigestCollisionAt` and the DA claim collision are wins of CR on a list the reduction can write, the derived DA claim costing three permutation calls. `EscapeAt` without a list collision is a win of ZT-P, `BatchBadAt` of ZT-B with at most 16 children, and `MembershipBadAt` of ZT-M (`membershipBad_of_node`). The union bound is right.

**"With no hypothesis" is not right.** Theorem 5 is a theorem about a system that does not exist yet, and what it takes as given is most of the work.

1. **A salted guest and its soundness.** `applicationSoundness` rests on `compiledGuestKnowledgeSoundness`, a theorem about one pinned bytecode. A guest that computes $H_\rho$ and $F_\rho$ is a different bytecode for each $\rho$. A statement with a probability over $\rho$ needs the guest's soundness for every $\rho$, so for a family of programs or a program with a symbolic constant, which the present proof by generated kernel checks does not give. The note's sentence that this "has to be proved again" understates it. A salt read from the public input keeps one bytecode, at the cost the note gives for the epoch variant.
2. **Everything the node relation names at the deployed Keccak.** `statementDigest`, `claimListDigest`, `daClaimDigest`, `daClaimOf`, `RootAccepted`, `NodeRelation`, `BatchBadAt`, `MembershipBadAt`, `DaClaimCollisionIn` and `DaHeld` are written with `keccak256` and `keccakF1600`. They have to be restated at $(H_\rho, F_\rho)$ and the tree proof (`treeSoundness`) redone over them.
3. **The statement about one proof.** The events take the answers as parameters, but `singleProofCore` is stated at `keccakF1600`. It needs its form at the salted functions, through a bridge that the salted verifier is `Rom.verify` at $H_\rho$ and $F_\rho$.
4. **The extractor's program and its running time.** The compiled tree extractor computes Keccak-256 at the listed inputs; it has to compute $H_\rho$, and `treeExtractorRunningTime` changes with it.
5. **What does not change.** `EscapeInBadChallenges` and `BadChallengesDensity` are stated for any answers and any program. Signature verification stays at the unsalted Keccak, as the note says.

**The reduction's resources.** $B$ is said to be within $(s + s_E, t + t_E)$. It also writes out the records, among them a DA matrix per node, and computes the derived DA claim, and a program that runs $A$ and then the extractor needs a size for the composition. These are small next to $t_E$ and should be in the statement. $t_E$ depends on the length of $A$'s list, so the number holds for a stated bound on that length; the note takes $2^{20}$ inputs.

**A statement of section 2 and 5 that cannot be right as written.** The bytecode IV is listed among the constants "built into the guest". A program cannot contain the hash of its own bytecode. In the present system the guest takes its seed as a value bound through the statement's preimage and the deferred claim on the bytecode; the salted design has to keep that route for the IV.

**Corollary 6.** The sum of the four bounds is computed correctly: $34 \cdot 2^{-191} + (2^{15}-2) \cdot 2^{-192} < 2 \cdot 2^{-177}$, the quadratic terms add to 43, and the advice terms to $4\alpha$. The two numbers are right for the stated inputs: $2^{90.1}/335259 = 2^{71.7}$ and $2 \cdot 2^{71.7} \cdot 2^{-128} = 2^{-55.3}$; at depth 0, $2 \cdot 2^{63.6} \cdot 2^{-128} = 2^{-63.4}$.

**One sentence is the wrong way round.** "The local hypothesis at budget $t + t_E$ implies the tree form at budget $t$" is false if the tree form at budget $t$ means the bound at $Q_* = t/c_K + bN$. The reduction gives the tree event the bound at $Q_* = (t+t_E)/c_K + bN$, which is weaker. The conclusion drawn from it, that the tree form assumes more, is right.

## 7. Attempts to refute the hypothesis

**The hypothesis of section 4.3 is defective in three ways as written. None is a weakness of Keccak-f, and none survives a restatement. After the restatement I have no refutation.**

**Defect 1: it is true for a trivial reason.** It says "there are $\kappa \ge 1$ and $c_K \ge 1$ such that" every advantage is at most $\kappa \cdot U_G$. Every $U_G$ contains $\alpha(s, Q_*) \ge 5 \cdot 2^{-256}$, so $\kappa = 2^{254}$ makes the right-hand side at least 1. The statement with content is the one for a stated pair $(\kappa, c_K)$, and corollary 6 is then a theorem for each pair. The main term depends on the pair only through $\kappa/c_K$.

**Defect 2: at small $\kappa$ it is false in the ideal model for CR.** The bound is evaluated at $Q_* = t/c_K + b_G N$, with $b_G$ the calls of checking one record. In CR the output is a list of byte strings and the challenger hashes all of it. The hypothesis does not count those calls unless each string is a record, and theorem 5 uses it with $N$ the number of nodes.

- *The player.* It makes no permutation call and holds no advice. It writes $M$ distinct strings of at most 128 bytes, for instance a counter.
- *Its resources.* Size constant, budget $t = c_0 M$ for the price $c_0$ of writing one string, which I did not determine and which is far below $c_K$.
- *Its success.* The challenger makes $M$ calls and the player wins when two links agree: probability at least $1 - \exp(-M(M-1)/2^{257})$, about $M^2/2^{257}$, in the ideal family. For Keccak-f the same is expected of any function whose digests are spread evenly, so the reason is not Keccak.
- *The bound it beats.* $\kappa \cdot \big((c_0 M/c_K + b N)^2 \cdot 2^{-256} + \alpha\big)$. For large $M$ the ratio is about $(c_K/c_0)^2 / (2\kappa)$, which is above 1 for every $\kappa$ below about $2^{35}/c_0^2$ at $c_K = 335259$.
- *Consequence.* Section 4.8's sentence that section 3.5 proves the hypothesis with $\kappa = 1$ for a uniform permutation is not justified as the hypothesis is written, since section 3.5 counts all calls of the game.
- *Repair.* Evaluate each $U_G$ at $Q_* = t/c_K$ plus the permutation calls the challenger makes on the actual output, or bound the list's total length in the game. In theorem 5 the reduction hashes its list itself, so the challenger's calls on it are at most the calls the reduction already paid for, and the repaired $Q_*$ is at most twice the present one in the quadratic terms. The main term is unaffected if it is stated with duplex calls.

**Defect 3: $c_K$.** The number in corollary 6 takes $c_K = 335259$, the price of leanVM's compiled Keccak-f. That is an upper bound on the price of one implementation. The hypothesis needs a lower bound on the price of one attempt, for every program. A player that evaluates the salted duplex call at a lower price makes more attempts within the same budget and wins ZT-P more often than $\kappa \cdot U_{\mathrm{P}}$ at $\kappa = 1$, by the ratio of the two prices, with nothing wrong with Keccak. One round of Keccak-f is on the order of a few hundred word operations, so I expect a program written for the purpose to be several times cheaper than 13969 per round; this is an estimate and I did not study the machine's prices. The note lists the lower bound as open, but the two numbers it reports use the value. At $c_K = 1$ the bound at depth 2 is $2^{-37}$. The honest statement carries $\kappa/c_K$ as one constant.

**Strategies that do not work.**

- *Structure shared across salts.* Every call has the salt in its input, so the calls of two salts are disjoint sets of permutation inputs. Anything stored for other salts is a set of preset edges without the salt, which is lemma 1. A relation between the salted calls of many salts would be a property of Keccak-f.
- *Partial chains.* A stored chain prefix is for one salt. Within one salt the block index and the last-block flag fix the position of every call, so chains cannot be spliced, extended or cut.
- *Unsalted constants.* Design B keeps none in the protocol's hashing. Two unsalted uses of Keccak remain: signature verification, which is outside the games, and the Keccak-f that the proved statements compute. On the second see the next paragraph.
- *The tag and block layout.* The ambiguity of last blocks in section 3 is a defect of the simulator, not of the function: the two calls are different permutation inputs. A leaf of exactly 64 bytes has the same call shape as an inner node, as it has today; the verifier fixes the height, so this gives no second opening.
- *The reduced chaining width.* Two transcripts or two hash prefixes that meet in a 256-bit chaining value cost a birthday search of $2^{128}$ calls after the salt is known, and the bounds have the term. Multicollisions and herding on a 256-bit chain cost at least that much. I found no attack below $2^{128}$ that is generic.
- *Inverse calls.* An inverse call helps only if it lands on an input with the salt and a valid tag, 320 fixed bits. Generically this is event 2 of lemma 1. For Keccak-f it is a constrained-input problem, so a success would be a property of Keccak-f.
- *Choosing the list after the challenge.* A player that knows two openings of one position and lists one of them wins ZT-P without a collision in its list. It needs a collision under $H_\rho$, found after the salt, and then another program wins CR within the same resources.
- *Records the player never checked.* In ZT-B and ZT-M a player can output $N$ unchecked records and let the challenger try them. The challenger's calls are in $b_G N$, so the bound covers it. The list of CR is the one output that is not counted.

**A sentence that overstates.** Section 4.3 says that in each game "the set of bad challenges is defined without the hash". For ZT-B and ZT-M this is so. For ZT-P it holds only in the sense that leanVM's doom takes no hash as a parameter: doom evaluates Keccak-f, in two segments, on rows of the committed words, as the repository's own description of the witness game says. With the salted functions the same permutation computes the challenges. The ideal-model proof of ZT-P pairs a uniform permutation for the challenges with the real Keccak-f inside doom, so it cannot say anything about a relation between the two, and the hypothesis for the fixed Keccak asserts there is none that helps. This is the assumption the present theorem already makes, and the salt neither adds to it nor removes it. Section 4.8 should say it.

**One limit on the reading.** With a deployment salt, every attacker of the running system writes its program after the salt is known. The theorem covers it as a program fixed before the salt whose budget includes all work done since, by anyone. A collision under $H_\rho$ found once after deployment is usable for the life of the system. The note says $T$ is counted since deployment; the same holds for $t$ in the hypothesis.

## 8. The design as a mode

**Over an ideal permutation the mode is sound and its proof is short. A cryptographer would accept the generic argument and would still count three costs: it is not a standard function, the carried state has no margin above the digest size, and the literature that looks closest does not apply to it.**

**What the hash is.** $H_\rho$ is an iteration $c_i = C(c_{i-1}, B_i, i, \rho)$ with a salt and a position counter in every call and a flag on the last block. That is the framework of [HAIFA07, Section 3], which feeds the number of bits hashed so far and a salt to every compression call. The compression function is Keccak-f on an input with 320 fixed bits, truncated to four lanes. [HAIFA07, Sections 4.1 and 4.4] argue that the counter stops the attack by fixed points, and Section 4.2 that the salt turns precomputation into online work. The paper does not claim more than that for the other attacks on iterated hashes: Section 4.3 says that multicollisions cost what they cost for any iteration and only cannot be prepared before the salt, Section 4.4 says the same of expandable messages, and Section 4.5 of herding. With a salt that is public for the life of the system these attacks are online attacks. On a 256-bit chain each of them starts with collisions on the chain and costs at least $2^{128}$ calls, the level of the bounds.

**What the duplex is.** $F_\rho$ keeps the overwrite of the rate that the present duplex has. [DUP11, Section 6.2] treats overwriting known rate bits as equivalent to adding a known difference, and [DUP11, Lemma 3] reduces a duplex to a sponge, whose generic bound is $N^2/2^{c+1}$ ([DUP11, Section 3.2]). Design B also overwrites five of the nine capacity lanes with constants before each call, which those results do not cover. The effect is a carried state of 256 bits, and lemma 2's term $Q_*^2/2^{257}$ is the sponge bound at that capacity. So the duplex goes from 576 bits of carried state to 256, the digest size, with no margin.

**What the literature on keyed sponges says, and why it does not help.** [FSKD15, Theorems 1 and 2] and [FKD17, Section 2.2 and Theorem 1] are about a secret key and bound a distinguishing advantage; in [FKD17] the key enters once, in the initial state. A public salt is known to the adversary, so none of these bounds says anything here, and none treats advice about the permutation.

**What the literature on public salts says.** The results are for a random initial value in the capacity, used once. [NUB18, Theorem 5, printed page 16] proves collision resistance with advice for that sponge with full-rate output. [TSS22, Theorem 4.1] gives an attack with advice on it whose advantage has a term of order $STB/((c+2r)\,2^c)$ for collisions of $B$ blocks, and [TSS22, Theorem 5.2] the bound $(2(S+c)T+1)/2^c + T^2/2^r$ for one block. So a salt at the start only is weaker against advice for long messages, by a factor that is negligible at 512 bits of capacity. Putting the salt in every call is the conservative choice and it is what makes lemma 1 a short reduction. I found no prior analysis of a salt repeated in the capacity at every call.

**A tag in the capacity.** [SAFE23, Sections 3.3 and 3.4] writes a tag into the inner part of the state once, at the start, and states its security in Theorem 1 of Section 3.2 with the proof deferred to a separate report. It is a precedent for a tag in capacity lanes, not for a tag rewritten at each call.

**What a cryptographer would object to.**

- *It replaces Keccak-256 by a new function.* Analysis of Keccak-256 as a function does not transfer formally, though the permutation is unchanged at its full 24 rounds and the attacker's control is similar: 16 payload lanes in place of 17 rate lanes. Compatibility with existing implementations of Keccak-256 is lost. I did not check where the outer verifier runs.
- *It narrows the pipe.* The sponge's 512 bits and the duplex's 576 become 256. The proved bound at the 128-bit level does not change, but the distance between the digest size and the state size, which the sponge was chosen to provide, is gone.
- *The salted alternative closer to the literature has no proof for these games.* A sponge with the salt and a tag as the initial capacity value keeps the standard shape and the wide state. Its collision bound with advice exists; its zero-testing bounds would need the argument the note leaves open for design A.

**My judgment.** The mode is defensible as a construction over an ideal permutation, and the note's proofs for it hold after the repairs above. Whether to adopt it is a choice between a short proof for a new function and an open proof for a standard one. The second deserves an attempt before the first is fixed in a deployed system.

## 9. What I checked and what I did not

**Checked against the papers**, downloaded as ePrint PDFs: [NUB18] the models (printed pages 7 and 8), Theorem 1 (page 9) and its proof (Lemma 16 and Appendix A.3), Theorem 5 (page 16); [RON18] Section 6.1 and Theorem 17 (page 30); [ZT26] Definition 11, Remarks 4 and 5 (page 11), Theorem 3 with the square root (page 13); [SLE23] the places of Theorem 5.1, Theorem 6.5, Construction 6.8 and the sentence on conjecturing (page 14); [FRA19] the three quotations and the places of the definition and of Theorem 11.5. All agree with the note.

**Checked against the Lean sources**, by reading: the duplex, the seed input and the compiled verifier's run; `Ev`, `Reachable`, `Boundary`, `grindBits`, `esc`, `Cert`; `powOk`; `BadChallenges`, `badShare`, both statements and the proof of `EscapeInBadChallenges`; `reachable_of_prefix`; `leanVmCert_bound`; `BatchBad`, `LambdaBad`, `BadRound`, `lambdaPowers`, `runBatching`, `batchε_eq_pow`; the DA commitment and `membershipChallengeWith`; the two-oracle statements and their numerical forms; `NodeEvent`, the five games, `applicationSoundness` and `singleProofCore` as stated; `statementPreimage`.

**Not checked.**

- The proof of `BadChallengesDensity`, of which I read the statement and docstrings.
- That a group's opening of columns is fixed by the program's position, and that the batching's absorbed cells determine the child claims.
- The note's reading of the DA proof in result-shapes.md, which is outside my brief.
- [RC12], [ACC20], [NOVA21], [REL24] and [ZT24]: the download failed after the first papers and I did not obtain them. They are used in the survey of section 4.1 and in no proof.
- The prices of the cost machine, on which the estimate under defect 3 depends.
- Design A, which the note marks as a guess.

## Sources

- [NUB18] *Non-Uniform Bounds in the Random-Permutation, Ideal-Cipher, and Generic-Group Models.* [ePrint 2018/226](https://eprint.iacr.org/2018/226).
- [RON18] *Random Oracles and Non-Uniformity.* [ePrint 2017/937](https://eprint.iacr.org/2017/937).
- [ZT26] *Plonk Without Random Oracles.* [ePrint 2026/200](https://eprint.iacr.org/2026/200).
- [SLE23] *Security Bounds for Proof-Carrying Data from Straightline Extractors.* [ePrint 2023/1646](https://eprint.iacr.org/2023/1646).
- [FRA19] *Fractal: Post-Quantum and Transparent Recursive Proofs from Holography.* [ePrint 2019/1076](https://eprint.iacr.org/2019/1076).
- [HAIFA07] *A Framework for Iterative Hash Functions — HAIFA.* [ePrint 2007/278](https://eprint.iacr.org/2007/278). Sections 3 and 4.1 to 4.5.
- [DUP11] *Duplexing the sponge: single-pass authenticated encryption and other applications.* [ePrint 2011/499](https://eprint.iacr.org/2011/499). Section 3.2, Lemma 3, Section 6.2.
- [FSKD15] *Security of Full-State Keyed Sponge and Duplex: Applications to Authenticated Encryption.* [ePrint 2015/541](https://eprint.iacr.org/2015/541). Theorems 1 and 2.
- [FKD17] *Full-State Keyed Duplex With Built-In Multi-User Support.* [ePrint 2017/498](https://eprint.iacr.org/2017/498). Section 2.2, Theorem 1.
- [TSS22] *Time-Space Tradeoffs for Sponge Hashing: Attacks and Limitations for Short Collisions.* [ePrint 2022/1009](https://eprint.iacr.org/2022/1009). Definition 3.1, Theorems 4.1 and 5.2.
- [SAFE23] *SAFE: Sponge API for Field Elements.* [ePrint 2023/522](https://eprint.iacr.org/2023/522). Sections 3.2 to 3.4.

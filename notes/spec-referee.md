# Referee report on the unrefereed parts of the salted specification

Research note, 2026-11-20. A referee report on the parts of [salted-spec.md](salted-spec.md) that its status table marks as not refereed, written to find what is wrong in them. It reads the repository at revision `7ce6ec4` and leanVM's formalization at `8d96fc4`. Nothing here is checked by Lean, and no Lean was run. Section 8 lists what I checked against a source and what I did not.

## Verdicts in short

**One result is wrong as stated, the bound for the batching game ZT-B in the two-oracle model, and one definition is incomplete, tree awareness. Both have short repairs that leave the main bound unchanged. I could not break lemma S1, the simulation, lemma 4, the bound for ZT-P, lemma 1, lemma 2 or lemma PI.**

| Item | Result | Verdict | What is wrong, and the repair |
|---|---|---|---|
| 1 | Lemma S1 with the root set $J_\sigma$ and event 2 | Correct | Not broken. The last term of the bound needs a range for $P_0$ and $e$ that the lemma does not state and theorem I has. The freshness step of event 3 has to be read at the first repeated call of the chain. |
| 1 | The simulation without advice, with the recomputed seed chain | Correct | Not broken. It uses that the two label digests are literal constants and not values of the ideal permutation, which section 1.3 says and the formalization has to keep. |
| 2 | Lemma 4 for readers | Correct | Not broken. |
| 3 | ZT-B in the two-oracle model | Wrong as stated | The game puts no condition on the number of rounds in the hints, and the gap polynomial of a round depends on that number. One call then carries up to $2(n_B+1)$ bad challenges, 48 for the present bytecode, against the 34 of $\delta_B$. Repair: the game asks for hints of $n_B = \log_2|\text{bytecode}|$ rounds, which holds at every node the reduction uses. |
| 3 | ZT-P in the two-oracle model | Correct, as far as I could break it | Not broken. The three Lean statements give what the proof uses. They are about the present verifier program with two public words. |
| 3 | Fact (Q) | Correct | True of the verifier program by its text. Section 3 gives the Lean statement and the route of a proof. |
| 4 | Lemma 1 (the seed) and lemma 2 (the tree) | Correct, given G1 to G4 | Not broken. G1 has to give the shape of the decoded statement, as the present node relation does. |
| 4 | Lemma PI | Correct | Not broken. |
| 4 | The four-word public-input phase | Sound as specified, with one condition missing | The memory must have at least four words. The present layout check asks for two. The list of what has to be proved again in section 4.8 leaves out four things, named in section 4. |
| 5 | Tree awareness | Not well defined as written | A report record holds a decoded statement and witness, so a node without a decoding cannot be in a report, and the nodes with an event of the proof are of that kind. Repair: a record holds a decoding or the mark that there is none. |
| 5 | Theorem R′ and its corollary | Correct with the repair above | The reduction also has to drop reported records over the size bounds. The hypothesis on the local games is the one of form L and stays a theorem in the ideal model with advice, at the stated number. |
| 6 | Programs against the final design | None found above its bound | The player of item 3 beats the two-oracle statement of ZT-B by a factor 1.41 in the ideal model. It stays below $U_{\mathrm{B}}$. |

**One claim about a paper is looser than the paper.** Section 3.1 says that the three zero-testing games are zero-testing in the sense of [ZT26, Definition 11, p. 11] with a key. That holds for ZT-M. In ZT-B and ZT-P the polynomial of a later challenge depends on earlier challenges of the same transcript, so the map from messages to polynomials evaluates the hash, which [ZT26, Remark 5, p. 11] excludes. The other claims about papers that my items use agree with the papers (section 8).

## 1. Lemma S1 and the simulation

**I could not break lemma S1 with the two root sets, nor the simulation. Three small points follow the checks.**

**The comparison of the two experiments.** I went through every kind of query in both experiments.

- *A fresh tainted forward query.* Its input is not an input of $\pi'$ by the first invariant. The answer is uniform outside $Y_T \cup Y_U$ in the real experiment and outside $Y_T$ in the isolated one, so every value outside $Y_U$ is at least as likely in the real one. The difference is event 5.
- *A fresh untainted forward query.* Its input is not in $X_T$ because taint is monotone. The difference of the two answer sets is event 6.
- *A fresh inverse query.* The difference is event 7.
- *Stored answers.* A repeated query, a forward query at a preset input, an inverse query at a preset output and an inverse query on a value of $Y_T$ return the same stored value in both. For the inverse query at a preset output this uses the second invariant.
- *The first invariant.* An element of $X_U$ is a preset input, an untainted forward query or an inverse answer. For each kind I checked the three ways it could become tainted: it is a root (events 1, 3, 8 and the definition), it has the capacity of an earlier tainted answer (event 8, the definition, and for a preset input nothing is earlier), a later tainted answer takes its capacity (event 4, which counts all of $X_U$).

**The second root set.** A forward query in $J_\sigma$ is tainted by definition once $\sigma$ is defined. Before that the only queries are the challenger's calls on the chain of $\sigma$, which are tainted through $I_\rho$ and the capacity rule. So the only elements of $X_U$ that can lie in $J_\sigma$ are preset inputs (event 3) and inverse answers (event 8). The count $|I_\rho \cup J_\sigma| \le 2 \cdot 2^{832}$ is right: 256 bits of rate and 512 bits of capacity are fixed.

**Event 2 and the freshness of the last call.** Event 3 needs $\sigma$ to be lanes 0 to 3 of a fresh answer of $\pi''$. The note argues that a repeated call on the chain would have the capacity of an earlier tainted answer or zero. Read at the last call this is not enough: if call $n$ repeats call $j$ and call $n-1$ repeats call $j-1$, the two capacities belong to one answer. Read at the first repeated call of the chain it is right: the call before it is fresh, and its answer has the capacity of an earlier tainted answer or, if the repeated call is the first of the chain, capacity zero. So off event 2 no call of the chain repeats. The probability $2(e+1) \cdot 2^{-512}$ per query is right.

**The bound.** Events 2, 4 and 8 sum to $(2e(e+1) + 2e(P_0+e) + 2e^2) \cdot 2^{-512} \le (2eP_0 + 7e^2) \cdot 2^{-512}$ for $e \ge 2$, as stated. The remaining terms are $e\,(2P_0 + 6e)/N + 4e \cdot 2^{-768}$.

- **Repair 1.** The note says that these remaining terms are below $e \cdot 2^{-760}$ under the lemma's condition $P_0 + e \le N/2$. That condition allows $P_0$ near $2^{1599}$, where $2eP_0/N$ is near $e$. The lemma needs a range, for instance $P_0 + e \le 2^{800}$. Theorem I has $S, e \le 2^{250}$, so $P_0 < 2^{504}$ and the term is far below the stated one. The same range gives the factor $1 + 2^{-1000}$ of event 3.
- **A remark of theorem I.** The proof says that the 2 in $4e + 14e^2 + 2 \le 16e^2$ covers the terms below $2^{-512}$. In units of $2^{-512}$ these terms are about $2e \cdot 2^{-248}$, which is up to 8 at $e = 2^{250}$. The inequality holds with 8 in place of 2 for $e \ge 4$, so the constant of $\alpha_S$ stands.

**The simulation.** The adversary without advice has to classify each query of the second stage as tainted or not, in the order the queries are made. For that it needs the capacities of all earlier tainted answers. These are the answers on the chain of $\sigma$, which the challenger computed, and the answers to the second stage's own tainted queries, which it forwarded. The challenger's later calls come after the second stage has stopped. So recomputing the chain of $\sigma$ is what is missing from the earlier notes and it is enough. The accounting is right: the simulator and the challenger of the plain game together make the chain twice, the second stage's tainted queries and the check, at most $e$ with the seed's hash counted twice in $w$; and the real experiment makes fewer, so $P_0$ is large enough for the transfer.

**That every call of the challenger is tainted** holds by the definition of taint and needs no event: each chain starts in $I_\rho \cup J_\sigma$ and each later call has the capacity of the answer before it. I checked the calls of the four challengers against section 1.3: the hash of the seed, the keyed hashes, the statement preimages, the three seed calls and the duplex calls. None of the four games verifies a signature.

- **A condition to keep.** The seed calls of the batching and of the membership challenge contain the digests $\lambda_B$ and $\lambda_M$ of two labels. Section 1.3 makes them constants, so the challenger does not hash the labels. The present Lean seedings compute a label's digest through the hash oracle. If the salted instance did the same in the permutation model, the challenger would make a chain that starts at the zero state with a fixed block, which is not tainted, preset edges could fix its answer, and the simulation would not apply to it. The bounds would survive, because the seed call still lies in $J_\sigma$, by stating the two-oracle bounds for every value of the two constants. The formal definitions should take the two digests as literals.

## 2. Lemma 4

**Correct. I could not break it.**

**The coupling.** Fix the position $i$ of a query. If the $i$-th query is not a fresh query to $F$ there is nothing to bound. Otherwise the reader is a function of the log before it and of its input. Let $t_0 < t_1 < \dots$ be the times at which $u^{(0)}, u^{(1)}, \dots$ are first queried, as long as each is first queried after the one before it was answered. At time $t_j$ the answer is a fresh value of a random function, so it is uniform and independent of the whole view before $t_j$, which contains the log before $u$ and the earlier answers $Y_0, \dots, Y_{j-1}$. From the first index at which this order fails, or at which the continuation is never queried, the note takes new independent states. So $(Y_j)$ is a sequence of independent uniform states and is independent of the reader, and the reader outputs 1 on it with probability at most $\delta$.

**Why the answers the reader reads are the $Y_j$ off $\mathsf{Col}$.** If $u^{(j)}$ was queried before $u^{(j-1)}$ was answered, the fresh answer of $u^{(j-1)}$ has a link equal to the back of an earlier query. This covers three cases I checked one by one: $u^{(j)}$ queried before $u$; $u^{(j)}$ queried between two earlier continuations; and a cycle, $u^{(j)} = u^{(i)}$ for some $i < j$, where the case $i = 0$, $j = 1$ is the link of an answer equal to the back of its own query, which $\mathsf{Col}$ counts.

**What the uses have to respect.** The reader is the one assigned at the first query of $u$, with the log before that query. All three uses determine their reader from the chain behind $u$, which by fact (d) lies before the first query of $u$. The continuations are squeezes with no waiting scalar. That is what the membership challenge and a group of challenges do after their first call, and the batching readers read one state only.

## 3. ZT-B, ZT-P and fact (Q)

### 3.1 ZT-B

**The bound $e\,\delta_B + 7e^2 \cdot 2^{-256}$ is false for the game as section 3.1 states it. The failing step is "the round's gap polynomial is fixed" at the call $u_j$.**

**The dependence.** `BatchBad` asks for a bad round of a sumcheck whose number of rounds $n$ is the length of the hints' message list. The gap of round $j$ is the round polynomial less the sum of the batched polynomial over the cube of the $n - j - 1$ later coordinates (`roundGap`, `cubeSum`). So it depends on $n$. The call $u_j$ carries the two values of round $j$ and its chain holds the earlier rounds. It does not hold $n$: hints of any length $n > j$ with the same first $j+1$ rounds make the same call $u_j$.

**What the polynomial is for each length.** Let $n_B = \log_2|\text{bytecode}|$ and let $f$ be the batched polynomial.

- For $n > n_B$ the bytecode's extension at a point of $n$ coordinates is zero by its definition (the table is folded to one entry after $n_B$ coordinates and to none after one more), so the sum is zero and the gap is the round polynomial $R_j(x) = g_\infty x^2 + (c_j + g_\infty)\,x + c_j + g_1$ itself.
- For $n = n_B$ the gap is $R_j$ less the sum of $f$, the one the note has in mind.
- For $j < n < n_B$ the extension reads the first $2^n$ entries of the table and the equality weights are cut to $n$ coordinates, and the gap is $R_j$ less another quadratic.

So one call $u_j$ carries up to $n_B - j + 1$ gap polynomials, each of degree at most 2, and the reader that the proof needs has measure up to $2(n_B - j + 1) \cdot 2^{-192}$.

**The player.** It makes the batching's calls for any children of the bytecode's shape, up to the challenge $\lambda$. At round 0 it computes the $n_B$ sums and chooses $(g_1, g_\infty)$ such that all $n_B + 1$ gap polynomials have two roots each and the roots are different. For fixed $g_\infty$ each condition is one affine equation over $\mathbb{F}_2$ on $g_1$, a trace condition, so linear algebra finds the values. It queries $u_0$. If the challenge is one of the roots, it outputs hints of the length $n$ that belongs to the root, the later rounds being arbitrary. Each new pair $(g_1, g_\infty)$ is one new query. The success is about $2(n_B+1) \cdot 2^{-192}$ per query. The bytecode has $2^{23}$ words by the note's count of $4.9 \cdot 10^5$ permutation calls for its hash, so this is $48 \cdot 2^{-192}$ per query against $\delta_B = 34 \cdot 2^{-192}$, and with $Q$ queries the stated bound is exceeded for $Q < 2^{65}$.

**Consequences.**

- The two-oracle bound for the game as stated is $e \cdot \max(31,\ 2(n_B+1)) \cdot 2^{-192} + 7e^2 \cdot 2^{-256}$ by the note's own argument with the union of the gap polynomials at each call.
- Theorem I for ZT-B is then proved with $2e \cdot 48 \cdot 2^{-192}$ in place of $2e\,\delta_B$. The player above does not exceed $U_{\mathrm{B}}$, which has the factor 2 of the transfer: 48 is below 68.
- The sum $\delta_B + \delta_M < 2^{-177}$ and the number of corollary L do not change in either reading, because $16383 + 48 < 2^{15}$.

**Repair.** ZT-B asks, next to children of the bytecode's shape, for hints whose message list has $n_B$ rounds. Then $n$ is fixed, the gap polynomial of round $j$ is a function of the chain behind $u_j$ and of its input, and the proof of section 4.6 is correct as written. The reduction keeps its step: at an explained node whose deferred claim holds with the bytecode's shape, the batching defers that claim, so its point has $n_B$ coordinates and the hints have $n_B$ rounds. The repository's present proof takes the same step (`boundedBatchFalse_of_node`, through `batch_point_length`). Theorem R has to say it where it says that the children have the bytecode's shape.

**What I checked of the rest of the proof and found correct.**

- *The children are fixed at $u_\lambda$.* The count's cell is $g^n$ and decides $n$ below the generator's order. A child of the bytecode's shape has $2 n_B + 4$ words padded to a multiple of four, and `parseChild_childCells` reads the child back from its cells. So the cells before the challenge decide the children.
- *One role per call.* The count is in the first four cells, so the place of $u_\lambda$ in the chain is decided, and the calls after it carry two scalars each.
- *The degrees.* The lambdas are the powers $\lambda^0, \dots, \lambda^{2n-1}$ of one challenge (`lambdaPowers`), so the polynomial of the gaps has degree at most 31 for 16 children. $\delta_B = 34 \cdot 2^{-192}$ by `batchε_eq_pow`.
- *A win gives $W$.* `BatchBad` is `LambdaBad` or a bad round, and the batched polynomial of a round reads $\lambda$ from the answer of $u_\lambda$, which lies in the log before $u_j$.

### 3.2 ZT-P

**I could not break it. I read the statements of `escapeInBadChallenges`, `badChallengesDensity` and `leanVmCert_bound`, the definitions they use, the compiled run and the extraction of words.**

**The two cases cover a win.** `WitnessEscape` is an accepted run with a group that leaves doom, opening no column or over complete words. Case A is the first and case B the second.

- *Case A.* `EscapeInBadChallenges` is stated for every pair of answer functions, every $L \subseteq L'$ and no collision in $L'$ with the IV input. It gives $h'$ and $h'_e$ with $h'_e$ a prefix of the history read on $L'$, $h'$ a boundary of the same length as $h$, the group's end at $h'_e$, $h'_e$ reachable, and the challenges bad on $h'$. This is what the note uses.
- *Case B.* I checked the step that the note states without proof, that the history read on $L'$ has the prefix $h_e$. A group has no commitment, so the commitments of $h_e$ are those of $h$, and they are complete on $L$. The word extracted at a position is the leaf of some accepted opening there. An opening accepted on $L$ is accepted on $L'$, and with no collision in $L'$ two accepted openings at one position have one leaf (`extract_eq_of_openOne`). A position above $2^{\text{height}}$ is read modulo it. So the words agree at every position. The sponge, the proof and the permutation answers are the same on both lists, and a run that reaches a verdict on $L$ reaches it on $L'$. That the run on $L$ reaches a verdict follows from the escape: the history of a run that stops is empty, and the empty history is not both doomed and not doomed.

**The reader's measure is the quantity the two theorems bound.** The share of bad challenges is defined as an escape probability with the predicate "not bad" (`badShare`), and an escape counts the runs that reach the next prover move or the accepting verdict. The reader does the same: samples from the states, openings from the words of $h'$, output 1 at a prover move with a bad end. `leanVmCert_bound` bounds the certificate's escape bound with the same discount $2^{-\min(g,64)}$, and the certificate's group rule applies to a reachable doomed boundary. The proof of work is as the note reads it: the compiled run absorbs the nonce, squeezes once, and tests the low bits of the first lane of that answer.

**The boundary is fixed at the anchor call.** I checked the four points this rests on.

- *The stream.* A read leaves its scalar waiting, so the first challenge call after a read carries a scalar, and after a proof of work the queue is empty. A call with an empty queue is a continuation. So the role of a call, absorbing, proof of work or first challenge, is decided by running the program along its chain.
- *The roots.* The two halves of a root are absorbed one after the other with no challenge between them. They lie in one call at places $i$ and $i+1$, or the first is the fourth scalar of a call and the second the first scalar of the next. Both are among the five strings a call names. A root still waiting at the boundary is named by the anchor call.
- *The words.* By fact (c) the word under a named root is the same on the log before the anchor call as on $L'$.
- *The rows.* With no collision an accepted phase returns the rows of the extracted word (`answer_of_openPhase`).

**Two limits, both stated in the note.** The Lean statements are about the present verifier program with two public words (section 4 below). And the proof pairs a random function for the challenges with the fixed Keccak-f inside doom.

### 3.3 Fact (Q)

**(Q) is true of leanVM's verifier program, and the note's argument for it is right.**

**The text of the program.** The program has one opening step, in a level of the WHIR opening. That level reads its commitment or its residual, then makes the proof of work of 17 bits, then draws the query positions and one more challenge, then opens, then reads the next round polynomial. The number of position challenges is a function of the level's depth and query count and not of the challenges. There is no check between the proof of work and the opening. The program has no other proof of work and no other opening. So a group that starts at a proof of work reaches its end only through the opening, and a group that starts anywhere else ends at the proof of work or earlier, before any opening.

**A Lean statement.** For the verifier program $P$, every reachable $h_e$ and every boundary $h$ with the group from $h$ ending at $h_e$: the group opens a column if and only if $h$ ends with a proof of work.

**A route to its proof.** It is a property of runs of the program and needs no probability.

- A predicate "no opening is reachable" on programs, with a rule for sequencing, proved for every fragment other than the query fragment by unfolding. The density proof has the same kind of predicate for "no challenge".
- `mustOpen_queryFrag` for the query fragment: every return of it comes after an opening.
- The decomposition of a level into "…, proof of work, query fragment, a read, …", which the density proof already walks (`midTailSpec_ok`, `finTailSpec_ok`).
- From these, by induction along the program: every opening event of a run is preceded by a proof-of-work event with only samples between, and after a proof-of-work event the next prover move comes after an opening.

**(Q) can also be avoided.** Without it the note has $\delta_P \le 2^{-127}$ and the main term doubles. With it one of the two kinds of bad end is empty at each boundary.

## 4. The seed in the public input

### 4.1 Lemma 1 and lemma 2

**Both are correct deductions from G1 to G4. I compared them with the present proofs of the node and tree statements.**

- *Lemma 1.* The present proof takes a valid execution, the guest's theorem, and the binding of the statement digest for two seeds. The lemma replaces the third by the validity of the execution for a public input whose second half is the seed, and uses the binding at one seed. The binding needs both statements to have the bytecode's shape. The node's statement has it because the node is sound. The decoded statement has it only if G1 gives it; the present node relation does, and the proof uses it. G1 should say so.
- *Lemma 2.* The induction is the present one. The step from an explained sound node to its children is G3. The DA part differs from the present statement in one place, which the note states: the zero digest of the derived claim is today a way for the claim to be held and is here an event charged to CR.
- *What the lemma does not prove.* That a guest exists that reads its seed from memory words 2 and 3 and keys every hash of section 1.3 with it. That is G1.

### 4.2 Lemma PI

**Correct.** The four weights at the point $(r, r^2)$ are $(1+r)(1+r^2)$, $r(1+r^2)$, $(1+r)r^2$ and $r^3$, with the first coordinate the low bit of the word's index, as the verifier's multilinear evaluation has it. Their coefficient rows are as stated and are independent. A column of the memory holds one limb of each word, and a candidate with a wrong public word differs in some limb, so the lemma applies in that limb's column. The number 7 for the group today is leanVM's (`pubLead_le`: one for the public challenge and six for the challenges of the Keccak reduction that follow it with no prover move between), so 9 is right.

### 4.3 The phase and what has to be proved again

**The phase is sound as specified under one condition that the specification does not state.**

- **The condition.** The claim is at the point $(r, r^2, 0, \dots, 0)$ of a memory column, which needs a memory of at least four words. The layout check of the present verifier asks for a memory of at least two (`buildLayout`: $1 \le$ the memory's log size). The salted verifier has to ask for at least four, or the point has more coordinates than the column.
- **The point is correlated.** Its second coordinate is the square of the first. This does no harm: a claim of the stacked opening may be at any point fixed before the opening's batching challenge.

**I find the sketch of section 4.8 plausible. Its list of what has to be proved again is incomplete.** leanVM's bound for this challenge is not a count in the verifier calculus. It comes from the round-by-round knowledge soundness of a typed public-input phase over the machine's instance, through `pub_escape`. So the change reaches:

1. the typed phase and its soundness, which today pools the value of a line through two cells and has the error $1/|E|$ per candidate;
2. the instance's public input, two words today, and with it the relation "valid for the public input" that the extractor's theorem and G2 conclude;
3. the layout hypothesis that ties the program's claims at the public point to the instance's claims, at the new point;
4. the condition on the memory's size above.

**The density theorem for partial lists stays provable by the same route.** The rule for a single challenge counts the challenges that are bad for some reading with fewer listed columns. A reading with fewer columns has a list that is part of the larger reading's (`iListOn_subset_of_agree`), as the note says. A bad challenge is then a root of the polynomial of lemma PI for a candidate of the larger reading with a wrong public word, so the count is $3 L_0$ where it is $L_0$ today.

**The numbers stay below $2^{-128}$** with a margin of more than 40 bits: $9 \cdot 2^{12} \cdot 2^{-192}$.

**Not checked:** completeness of the changed phase, and the sizes of section 8.

## 5. Theorem R′ and the third form

**Tree awareness is not well defined as written. With the repair below the theorem and its corollary are correct, and the hypothesis is form L unchanged.**

**The defect.** A node record is "a statement, a proof and a decoded statement and witness", and tree awareness is broken when a node of the extracted tree is missing from the report. A node of the extracted tree has a decoding only if the extractor returns a valid execution. At a node with a witness escape or a list collision it returns none. Such a node has no record of the stated form, so it is missing from every report. Read literally, "no tree-awareness break" then excludes every tree that has such a node, and the bound says nothing about the events of ZT-P.

**Repair.** A record is a statement, a proof and either a decoded statement and witness or the mark "no decoding". Tree awareness holds when for every node of the extracted tree the report has the record with the node's statement, its proof and its decoding or the mark. With this the proof of theorem R′ goes through: the node at which lemma 2 gives an event is in the report with its decoding status, and each record of theorem R at that node is computed from the report's record. The public input of a node and the child claims need a few hash calls, which belong to $t_W$.

**A second repair.** The report is the adversary's and may hold records that are not nodes of the tree. Their number is capped. Their size is not, and one oversized record would push the check cost over $w$ so that the output loses. The reduction has to drop reported records over the size bounds $\lambda$, $b$. A node of the extracted tree is within them.

**The hypothesis in the ideal model.** The corollary uses $\mathrm{LI}(\tau)$, the hypothesis of form L, for the program $B'$. Theorem I bounds every second stage on the four games, so it bounds $B'$ at $e = T + w$ with $T$ the queries of the adversary and of the writer. At $T = 2^{64}$ this is $2e \cdot 2^{-128} \approx 2^{-63}$, as stated.

**What the clause asserts, beyond what the note says.**

- At a node without a decoding the report asserts a negative fact, that the extractor's list decoding finds no valid execution, which the adversary does not compute.
- An adversary whose listed words are complete can write a true report by running the decoder on its own executions, with no list decoding, because the extracted word is then the committed one. An adversary that lists words in part cannot know its extracted tree without the extractor's work, and then the bound that applies to it is corollary L.
- In the ideal model the clause is not needed: the extractor makes few permutation calls, so form L gives the same number without a report.

## 6. Programs against the final design

**I constructed no program fixed before the salt that wins a local game above its bound $U_G$. One player beats an intermediate statement.**

**The round-count player of section 3.1.** It wins ZT-B with about $48 \cdot 2^{-192}$ per query in the ideal model, where the two-oracle statement has $34 \cdot 2^{-192}$. It needs no advice and no property of the permutation. It stays below $U_{\mathrm{B}}$ because of the factor 2 of the transfer. For the fixed Keccak at $\tau = 1$ it is far below: an attempt costs an evaluation of Keccak-f, which is more than one step. A check by the challenger gives it nothing, because a record has one length.

**What I tried for the final design and why each fails.**

| Program | Why it fails |
|---|---|
| Stored edges at the batching's or the membership's seed call | The call has $\sigma$ in lanes 0 to 3; event 3 of lemma S1. |
| A public input chosen so that a proof transcript starts at the batching's seed call, the membership's seed call or the first call of the keyed prefix (second halves $0$, $\lambda_M$, $0$) | Possible in ZT-P, where the public input is free. Inside one game it does no harm: the proof of ZT-P gives a call one role by running the verifier's program along its chain, and the game has no batching and no membership challenge. In the tree the second half of every public input is $\sigma$. |
| A statement whose preimage is also a keyed-hash input (three zero digests) | It is one string with one digest, not a collision. It needs claim-list digests equal to zero, which CR counts. |
| A wrong public word that survives the four-word phase | At most 3 of $2^{192}$ challenges per candidate, inside $\delta_P$. |
| A node run under another seed | The seed is two memory words bound by the node's own proof; lemma 1. |
| A proof whose committed trace contains its own transcript states, so that doom's Keccak-f predicts a challenge | The state of the first challenge after a commitment contains the root of that commitment. It is the assumption of section 6 of the specification, and I found no way around the fixed point that is generic. |
| Free evaluations in the challenger's check | Counted in $w$; a record gives the challenger one attempt per call. |
| Unsalted remainder: signature checks, the `KECCAK` instruction, the label digests | None is a call of a challenger of the four games. |

**What I did not try:** properties of Keccak-f, which the brief excludes, and the signature schemes.

## 7. Smaller points

- **Section 1.5.** "The number of challenges, and so the verifier's count of 12674 oracle queries, does not change" is right for the one-challenge form: the seed call stays one call with twelve lanes of rate.
- **Section 3.2.** The second half of (Q) has no Lean statement; my search agrees with the note's.
- **Section 4.3.** The duplex condition of `keccak256_transfer2` is as the note reads it: a direct call keeps byte 135 and the capacity of an earlier direct answer, or starts from the zero state with byte 135 zero. A seed call with twelve lanes of rate meets it.
- **Section 4.6, CR and ZT-M.** Refereed before; I did not repeat them. The number of rows in ZT-M is the counterpart of the round count in ZT-B, and there the note handles it.

## 8. What I checked and what I did not

**Checked against the papers,** downloaded as ePrint PDFs, printed page numbers.

- [NUB18] The oracles and the two-stage attackers, pp. 7–8; Definitions 1 and 2, p. 8; the combined query complexity and Theorem 1, p. 9, part 2 with $P \ge 6(S + 2\log\gamma^{-1})\,T^{\mathrm{comb}}$ and $\varepsilon \le 2\varepsilon' + 2\gamma$; Section 4.4 and Theorem 5, p. 16, for a sponge with a uniform IV of $c$ bits; its proof, pp. 16–17, with the event that no prefixed supernode is reachable from the IV, the bit-fixing bound $O\big((T+\ell)^2/2^r + ((T+\ell)^2 + (T+\ell)P)/2^c\big)$ and an inverse query charged $i \cdot 2^r/(2^{r+c} - (i-1+P))$. All as the specification says.
- [RON18] Section 6.1 and Theorem 17, p. 30: a salt prefixed to every oracle query, $\varepsilon = \varepsilon' + P/K$. As the specification says.
- [ZT26] Definition 11 and Remarks 4 and 5, p. 11. The definition and Remark 5 are as quoted. The claim that ZT-B and ZT-P are instances is looser than the definition, as said at the top.

**Checked against the Lean sources,** by reading statements and definitions, and proofs where named: the verifier language, the compiled run with the proof-of-work step, the duplex and the seed input; histories, boundaries, reachability, the escape probability and the certificate; `EscapeInBadChallenges`, `BadChallengesDensity`, `badShare`, `BadChallenges`, `leanVmCert_bound`, `reachable_of_prefix`; the events of one proof; word extraction and `answer_of_openPhase`; the WHIR level loop and the query sampling; `MustOpen` and `mustOpen_queryFrag` with their uses; the batching program, `BatchBad`, `LambdaBad`, `BadRound`, `roundGap`, `cubeSum`, the batched polynomial, the multilinear evaluation and the equality weight on points of other lengths, `parseChild_childCells`, `batchε_eq_pow`, `boundedBatchFalse_of_node`; the public-input phase, its specification's header, `pubLead_le` and the layout check; `StatementDigestBinds`; the proofs of the node, tree and application statements; the duplex condition and the statement of `keccak256_transfer2`.

**Not checked.**

- The proofs of `badChallengesDensity` and `leanVmCert_bound`.
- G1 to G5, which are taken as given, and whether a salted guest of the stated form can be written.
- The typed public-input phase and its soundness proof, of which I read the description in the specification file.
- Completeness of the changed phase.
- Lemma S2 and its instance for the salted games, facts (a) to (d), CR and ZT-M, which were refereed before.
- The awareness sketch of section 4.7.
- The numbers of sections 5.4 to 5.6 beyond the one the third form uses, and the sizes of section 8.
- That the trace conditions of the round-count player can be met for all $n_B + 1$ polynomials at once in every case. With two polynomials, the lengths $n_B$ and $n_B + 1$, the step already fails.

## Sources

- [NUB18] *Non-Uniform Bounds in the Random-Permutation, Ideal-Cipher, and Generic-Group Models.* [ePrint 2018/226](https://eprint.iacr.org/2018/226).
- [RON18] *Random Oracles and Non-Uniformity.* [ePrint 2017/937](https://eprint.iacr.org/2017/937).
- [ZT26] *Plonk Without Random Oracles.* [ePrint 2026/200](https://eprint.iacr.org/2026/200).
- Notes of this repository: [salted-spec.md](salted-spec.md), [salted-referee.md](salted-referee.md), [prefix-referee.md](prefix-referee.md).

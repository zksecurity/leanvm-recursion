# Referee report on R1 of "Opening a partial Merkle word before the first half of a duplex call"

Refereed: [astra-duplex-lemma.md](astra-duplex-lemma.md), section R1 (experiment, Theorem 1 with its six steps, the class of group tests, Theorem 2, "Boundary of the result"). Checked by hand against the Lean sources; nothing was built or run except an exact-rational recomputation of the error terms.

## Verdict

**Theorem 1: correct after repairs.** The repairs are specifications, not new ideas: one rule in step 4 is left open in a way that admits a wrong reading (F1), and three conventions need to be written down (F2–F4). No repair changes $e_{\rm ord}$. Confidence that the repaired statement is true: about 85%.

**Theorem 2: correct given Theorem 1**, once "consistent feature view" is defined (F5). The conditional-uniformity claims, the coupling over $g$ squeezes and the sum over $t$ indices all hold as written. Confidence: about 85% conditional on Theorem 1, about 75–80% jointly.

**Error terms and numbers: confirmed.** $e_{\rm ord}=2^{-125.0}$ and the coupling term is $2^{-434.4}$ at $Q=2^{64}$, $w=2^{37}$, maximal $k$.

**Class and Boundary: the class is well defined up to F5 and F6; the Boundary example violates the one-batch condition and no other clause.**

I found no counterexample to either theorem. The attacks I tried are listed at the end.

## Agreement with the sources

The description of the primitives is accurate. Checked: rate 136 bytes and lanes 0–16, `padBlock` always sets the high bit of byte 135 (`0x80`, or `0x81` when 135 bytes remain), digest is lanes 0–3 (Keccak.lean:123–147); slots of three limbs and a tag in lanes 0–15, lanes 16–24 kept, flush before the fifth scalar, squeeze returns lanes 0–2 (Field.lean:150–191); a root is two tag-1 scalars, a nonce is one tag-4 scalar followed by a squeeze, openings do not touch the sponge (LeanVmVerifier.lean:358–390); IV is the hash of the 9-byte tag and the bytecode, seed input is IV, public input, 17 zero lanes (LeanVmVerifier.lean:2057–2064, Field.lean:167).

The seven stored pointers of step 4 are exactly the references of `BadH` for leanVM (`offs = []`): chunks at 0 and 32, `laneDigest`, three `pairRoot`, one `straddleRoot` (Log.lean:363–386). Flag 2 is `BadF` with the own-input comparison (Log.lean:389). The path replay matches `TranscriptReplay.step` (capacity match on lanes 17–24, XOR of lanes 0–16, inverse edges extend nothing; Extractor.lean:816). The decoder of step 6 matches `consume`, `decodeAt`, `stepF` case by case (Decode.lean:190–292). The listed run, its empty history on an aborted run, and the eligibility of `WitnessEscape` match Events.lean:126–198.

Two differences from the sources that the report does not hide but that should be stated as scope. First, leanVM's own argument is for two independent random functions plus a transfer (`rpmError`); R1 is a direct argument on sponge paths of a split permutation, so none of it is inherited from the Lean proofs, only the definitions. Second, `Events.lean` lets the adversary output the list $L$; R1 fixes $L$ to the replay of the prover's log. Theorem 2 says nothing about an adversary-chosen sublist, as the Boundary paragraph admits.

## Theorem 1, step by step

**Step 1 (middle collisions): correct.** A fresh forward $U$ answer is uniform on at most $D-n$ unused images and the $V$ domain has at most $n$ entries; symmetrically for a fresh inverse $V$ answer. The count $2n^2$ is twice what is needed ($n^2$).

**Step 2 (capacity flags): correct.** Each fresh answer is of one kind, so $2n^2+n$ comparisons suffice; $3n^2+2n$ adds the two kinds. The decision not to compare a fresh forward $V$ answer with chosen inverse-$V$ inputs is right for step 3 but is what makes F1 possible.

**Step 3 (order along a path): correct.** I checked every way an edge $(x,m,y)$ with $c(x)=c(y_{\rm prev})$, $y_{\rm prev}$ a forward $V$ answer at time $T$, can enter the log. $U$ edge first learned inverse after $T$: flag 2 at the inverse-$U$ answer. Inverse before $T$: flag 2 at $T$ ($x$ is an earlier $U$ domain). $U$ forward before $T$: flag 2 at $T$. $U$ forward after $T$ with $m$ already a $V$ domain entry in either direction: flag 1. $V$ edge later learned by $V^{-1}$: flag 1. What remains is $U$ forward, then $V$ forward, both after $T$. Base case $c(x)=0$ learned inverse: flag 2. Self-loops and repeated edges reduce to $c(y)=c(\text{own }x)$ or $c(y)=0$, both flagged. So the order is $U_1<V_1<U_2<V_2<\dots$ and predecessors among forward $V$ answers are unique.

**(a) The $V^{-1}$-then-$U^{-1}$ attack.** Choose $y^*$ freely, query $m^*=V^{-1}(y^*)$, then $x^*=U^{-1}(m^*)$. This gives a full-permutation edge whose *output* has any capacity, digest and challenge the adversary wants, with probability one and no flag. It does not give a path: $x^*$ is a fresh inverse-$U$ answer, so it lies on a path from zero only if $c(x^*)=0$ or $c(x^*)$ equals the capacity of a forward $V$ answer, earlier (flag 2 now) or later (flag 2 then). The edge is therefore never listed and never decoded. Its only effect is that a genuine forward output $y$ and the planted $y^*$ can carry the same capacity. That is harmless for the replay (it searches stored paths only) and for the decoder (it follows decoded outputs only), and harmful for step 4 as written. See F1.

**Step 4 (pointers and digest flag): correct after F1.** The count $8n^2+n$ is right as an upper bound (optimising over the split between $U$ and $V$ queries gives about $2.04\,n^2$). The comparison with zero is not used anywhere. The claim that a final hash block and a duplex step from one predecessor differ in byte 135 is correct, also for the seed input from zero. Slot pairs $(i,i+1)$, $i<3$, and the straddle pair are the only places two consecutive scalars can sit, so the pointer list is complete.

**F1 (step 4, gap, repairable).** "Take at most one predecessor. On ambiguous histories define the algorithm to stop or use a fixed first match." Smallest instance: run a transcript to a forced flush $x'$ whose slot 3 holds the first half of a root that has no preimage yet, obtain $y'=V(U(x'))$, and query $V^{-1}(y^*)$ for some $y^*\neq y'$ with lanes 16–24 equal to those of $y'$. One query, probability one, no flag. Two $V$ outputs now carry the nine-lane capacity of the next input $x$. Under "stop" no straddle pointer is stored when $U(x)$ is issued, so a later hash answer equal to the root raises no flag, and step 5's "otherwise flag 4 fires, including when the root straddles a flush" does not follow. Under "first match" over all $V$ outputs in log order, the planted output can come first only if a later forward answer hits its capacity, which step 2 deliberately does not flag. The event being accounted for (a preimage found after the root was absorbed) still has probability about $n2^{-256}$ per query, so the theorem is not in danger; the accounting is. Repair: define the predecessor as the completed edge whose $V$ answer was learned forward and whose nine-lane capacity matches. Off flag 2 it is unique and, by step 3, known when $U(x)$ is issued. Pointer count and $e_{\rm ord}$ are unchanged. (Keeping "first match over all outputs" plus one more comparison per forward $V$ answer also fits inside the stated $3n^2+2n$.)

**Step 5 (words are fixed at root completion): correct after F1, with F2.** I checked the descent. The top node's last $V$ answer precedes the issue of the consuming $U$, else flag 4 on the root pointer. A node input is 64 bytes, one block from zero, so its two child pointers are stored at that block's $U$ issue, and each child's listed preimage must be complete before that, else flag 4; down to the leaf digest, which is a child pointer of the lowest node. So no accepted opening, at any position, can be added after completion, and listed ones persist: the word, including which rows are empty, is frozen. Injectivity of listed digests follows from the forward-$V$ digest comparison and unique byte paths. A pointer is stored when $U(x)$ is issued whether or not the edge is ever completed, which is what the split setting needs: the prover may issue $U(x)$, never query $V$, and keep hashing.

**(b) Cases asked about.** Root guessed and tree computed afterwards: the first later hash answer that equals a stored pointer is flagged; nodes built below a guessed child are caught at the child pointer. Root absorbed only by the referee: the prover's dictionary is complete before the consuming issue, nothing to prove. Root straddling a flush: see F2. Knowing a digest without listing it: impossible off flags, since the last block's $V$ answer is the digest and learning it forward after its $U$ edge is what "listed" means; advice is independent of the tables. Mixed edges ($U$ by the prover, $V$ by the referee) never enter the prover's dictionary and the listed referee makes no Merkle queries. Leaf-versus-node confusion on untagged bytes (a width-8 leaf is 64 bytes): harmless at fixed height and width, which is how `extract` is indexed.

**F2 (step 5, wording).** "Before the consuming $U$ was issued" is false for a straddled root if read as the input holding the first half. Between the flush $x'$ and the next input $x$ the prover sees $V(U(x'))$ and may still build the tree and choose the second half, legitimately. The proof's later sentence "applied at each root completion" is the right reading and matches `consume`, which attaches the word at the second half. The flush output is not a challenge, and every later state depends on the second half, so nothing leaks. State the claim at the input holding the second half.

**F3 (step 5, remark).** The IV clause is vacuous. The IV input has length $9+8L\equiv 1 \pmod 8$, a leaf has $8w$ bytes and a node 64, so the IV input is never part of an opening. The argument given is not wrong, only unnecessary.

**Step 6 (decoder): correct, with F4.** (c) The record is unique by construction: the decoder is a function of the log prefix and the address, so "at most one record per issued query" needs no proof. The content is that this function agrees with `run` on genuine inputs, and that holds. The duplex input is not injective in four ways, none of which matters. A four-scalar squeeze and a four-scalar forced flush have the same input; the program node after `consume` decides, and the program is fixed. A zero-pending squeeze carries only the capacity; the history comes from the unique forward predecessor. The history as a whole is not a function of $x$, only of $x$ and the chain behind it, which is in the prefix. `parsePending` ignores lanes after a zero tag, so non-canonical inputs get "ghost" records; this over-counts trials and never loses a genuine one. Two statements cannot share a seed input since the program is fixed and the public input is lanes 4–7 verbatim. I also checked that a zero-pending first squeeze can only follow the seed, a nonce squeeze or a squeeze, so every sampled group after an ordinary move has an `.sq` call with waiting scalars, and that a nonce squeeze cannot also be the first squeeze of another sampled group.

**F4 (step 6, convention).** The record is produced when $U(x)$ is issued and the continuation is stored when $V$ answers; the dictionary can grow in between. Say that both use the dictionary at the issue of $U(x)$. Off flags the choice does not matter, but the trial in Theorem 2 needs the record to be a function of the past of the $U$ query.

## The class of group tests

Well defined, with two points to pin down.

**F5.** "Every consistent feature view" is not defined. Take the supremum over all answer tuples compatible with two permutations, ignoring what the record implies about the tables. That is a superset of what can occur, so the proof goes through unchanged.

**F6.** Say whether the test sees full tape states or only challenge projections and the work bit. The coupling is on full states, so either works; the sentence about ignoring unused coordinates applies to the leanVM test only and reads as if it were part of the class. Also say that the issuing address is available for `.st` records as well.

The requirement that a zero-draw group never hits (for $\delta<1$) is an extra hypothesis on the test, correctly flagged, and is what replaces a charged query for opening-only groups after an ordinary move.

## Theorem 2

**Conditional uniformity (d): correct.** The batch is fixed before any answer, so the order "all $V$-side requests, then $m=U(x)$, then all $U$-side requests" is one valid lazy sampling of a fixed function of the tables. $x$ is fresh in $U$ and the $V$-side requests do not touch $U$, so $m$ is uniform on unused $U$ images and lies in the $V$ domain with probability at most $M/(D-M)$. Cases I checked: the batch contains $(U,\rightarrow,x)$, so the test knows $m$: $V(m)$ is still fresh. The batch contains $(U,\leftarrow,m^\circ)$ and $(V,\rightarrow,m^\circ)$ hoping $U^{-1}(m^\circ)=x$: this is the event $m\in\operatorname{dom}V$, already counted. The batch contains $(V,\leftarrow,y^*)$: the real first state avoids $y^*$, the ideal one hits it with probability $1/D$, inside the $M/D$ coupling cost. The batch contains $(U,\rightarrow,0\,\|\,c)$ for many $c$, or inverse-$U$ answers that happen to be a later group input: counted in $M2^{-576}$, and in fact not even a disagreement since $V$ at the resulting middle is still fresh. Addresses cannot be derived from the pending $U(x)$; they can be derived from middles of *other* pending trials that the prover wrote into its messages or committed words, which reveals another group's state to this test and is irrelevant to this group. The committed-middle addresses of R2 are of this kind: a row with middle $U(x)$ would have to be committed before $x$ exists.

**Coupling over the group: correct.** Within a group the next input is sixteen zero lanes and the previous state's nine-lane capacity; the $U$ domain is fixed before that state is drawn, so the ideal alias probability is exactly at most $M2^{-576}$. Middle alias at most $M/(D-M)$, output coupling at most $M/D$. The alias term for the first state is not needed. $M$ over-counts.

**Sum over indices: legitimate.** No hybrid is involved. For each index $i$, the record event $R_i$ and the hit $H_i$ of the privately continued group are events of the one real experiment (tables and coins). $\Pr[R_i\wedge H_i]=\mathbb E[1_{R_i}\Pr[H_i\mid\text{past}_i]]$, and given the past the tables are uniform on consistent completions, which is all the private computation uses. What the prover does later, including queries at addresses the private computation read, does not enter. The inclusion "hit and no flag implies some $R_i\wedge H_i$" needs flags on the whole main transcript and determinism of the group given $x$ and the frozen words, both of which hold. The ideal-mass version follows the same way.

**Index set: correct.** A genuine group's charged query cannot be one of the referee's IV queries, by the order IV chain, seed, later duplex calls. One trial per grinding nonce is counted, with the work bit inside $\delta$.

**The two-phase relaxation** (adaptive $V^{\pm1}$ first, adaptive $U^{\pm1}$ second) is also correct; the second phase can compute $P^{-1}$ of chosen outputs, which only matters through the alias events already counted.

## Boundary of the result

The example is right and violates only the one-batch condition. The test reads $m=U(x)$ and then $V(m)$: two requests, evaluator fixed in advance, addresses independent of the trial challenge, mass exactly $2^{-192}$ for every feature view (the challenge of a uniform state is uniform on $E$), and it holds with probability one on every reached `.sq` group. The only clause it breaks is that the second address depends on the first answer. It also sits exactly on the edge of the two-phase relaxation: $V$ after a new $U$ answer is the single forbidden pattern. Two remarks. Without the issuing address the same test needs about $2k$ plus twice the number of duplex calls in serial reads to recompute the chain from the public input, so "when $x$ is available" is doing work. For `.st` groups the minimal example needs four serial reads.

The last sentence on $1-(1-p)^k$ is a heuristic about tightness, not a proved lower bound, and should be labelled so.

## Error terms

Exact rational arithmetic, $D=2^{1600}$, $v=12674$, $g=12675$, $k=2^{30}$, $Q=2^{64}$, $w=2^{37}$. $n-Q=2\,147\,508\,996$ as claimed; the largest admissible bytecode gives $k=1\,010\,580\,541<2^{30}$.

| term | formula | $\log_2$ |
|---|---|---|
| flag 1 | $2n^2/(D-n)$ | $-1471.0$ |
| flag 2 | $\frac{D}{D-n}(3n^2+2n)2^{-512}$ | $-382.4$ |
| flag 4 | $\frac{D}{D-n}(8n^2+n)2^{-256}$ | $-125.0$ |
| $e_{\rm ord}$ | sum | $-125.0$ |
| coupling, middle and output | $tg\cdot 2M/(D-M)$ | $-1457.4$ |
| coupling, input alias | $tg\cdot M2^{-576}$ | $-434.4$ |
| coupling | sum | $-434.4$ |

Both claims ("less than $2^{-124}$", "less than $2^{-434}$") hold. The full-log variant ($n=t=Q+2v2^{30}$) gives the same two numbers to the first decimal. With the tight counts ($n^2$, $2n^2+n$, about $2.04n^2$) $e_{\rm ord}$ is about $2^{-127}$. $e_{\rm ord}$ exceeds $t\delta$ once $\delta<2^{-189}$; at leanVM's per-call $2^{-128}$ the leading term $t\delta\approx 2^{-64}$ dominates everything else.

## Attacks tried

1. Full-permutation preimage with chosen output capacity or digest by $V^{-1}$ then $U^{-1}$, to splice into a path, to forge a second preimage of a listed digest or an absorbed root, and to duplicate a capacity (only the last has an effect: F1).
2. Challenge first: choose $m$, read $V(m)$, then look for $x$ by $U^{-1}(m)$; and many $U(x_a)$ issued before any $V$, completed selectively.
3. Out-of-order paths: every combination of direction and order for the two half edges of a path edge, self-loops, cycles, zero capacity learned inverse.
4. Late listing: root guessed; child guessed; column left unlisted and filled later; digest known without a listed edge; $U$ issued and $V$ withheld while hashing continues; edges completed by the referee.
5. Straddled root with the tree built between flush and completion.
6. Shared edges on untagged bytes: a leaf whose blocks are the seed input and duplex inputs of a transcript, including one that would absorb its own root; duplex outputs as digests; width-8 leaves as nodes; the IV input as a leaf or node.
7. Decoder ambiguity: squeeze versus flush on four scalars, zero-pending squeezes, garbage after a zero tag, seed form before the IV is answered, nonce squeeze doubling as a first squeeze.
8. Feature batches with inverse requests, with $x$ itself, with guessed middles, with guessed later inputs, with middles of other pending trials passed through the record; grinding nonces as repeated trials; later prover queries at addresses the private run read.
9. Serial reads in each order ($U\to V$ breaks the theorem, the other three do not).

## Repairs

1. Step 4: predecessor is the completed edge with forward-learned $V$ answer and matching nine-lane capacity; delete "stop or use a fixed first match" (F1).
2. Step 5: state the claim at the input that holds the root's second half (F2); drop or shorten the IV clause (F3).
3. Step 6: fix the dictionary to the time $U(x)$ is issued (F4).
4. Class: define "consistent feature view" as all permutation-compatible answer tuples (F5); state what of the tape the test sees and that $x$ is available for `.st` records (F6).
5. Statement of Theorem 2: say that $L$ is the replay of the prover's log, not an adversary-chosen list.

## What I did not check

R2's instantiation (that leanVM's doom test with table features lies in the class and with which $\delta$), R3, and the top-of-file claim about the deployed certificate. The agreement of the decoder with `run` was checked by reading the cases of `consume` and `decodeAt` against steps 3–5, not mechanically.

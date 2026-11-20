# The salted leanVM: specification and soundness theorems

Research note, 2026-11-20. It is the one specification of the salted variant of leanVM and of the theorems proposed for it. It replaces five earlier notes, [salted-design.md](salted-design.md), [salted-referee.md](salted-referee.md), [salted-formal.md](salted-formal.md), [salted-prefix.md](salted-prefix.md) and [prefix-referee.md](prefix-referee.md), and applies the repairs of the two referee reports among them. It is written to be read without them. It reads this repository at revision `fed66b3`, leanVM's formalization at `8d96fc4` and the guest source that formalization transcribes. Nothing here is checked by Lean, and no Lean was run. Section 7 says for every result whether it is proved here, a sketch, taken from a Lean theorem or taken as given.

## Answers in short

1. **The design.** A uniform 256-bit salt $\rho$ is published once, after the adversary's program is fixed. The outer verifier derives the seed $\sigma = \text{Keccak-256}(\rho \,\|\, \text{tag} \,\|\, \text{bytecode})$. The seed is the IV of every proof transcript, the first 32 bytes of every statement digest, and the key of every other hash call on data the adversary chooses: these hash $\sigma \,\|\, 0^{240\text{ bytes}} \,\|\, x$ with the present Keccak-256. The seed is the second half of a public input of 512 bits, so the guest reads it from memory and passes it to its children. The guest has one bytecode for all salts.
2. **Every node runs under the published seed.** With the seed in the public input this is a fact about one proof: the extracted execution is valid for its public input, so two memory words hold $\sigma$, and the guest reads its seed from those words. No hash collision is involved, the seed-link game of the last referee report is not needed, and its term $(12(S+512)+2)\,e^2 \cdot 2^{-256}$ goes. The price is a change of the proof system itself: the public-input phase binds four memory words where it binds two, and leanVM's two density theorems have to be proved again in that phase.
3. **The theorem in the ideal model.** In the random-permutation model with $S$ bits of advice about the permutation, each of four local games (collision, and zero-testing for a proof's challenge groups, for the batching and for DA membership) is won with probability at most $2e\,\delta + 14\,e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508} + \alpha_S(S,e)$, with $e$ the permutation calls of the adversary and of the check, $\delta$ the density of the game's bad challenges, and $\alpha_S(S,e) \approx 24\,(S+512)\,e \cdot 2^{-256}$. The two bounds that were sketches for this design, the proof's challenge groups and the batching, are written out in section 4.
4. **The theorem for the fixed Keccak.** A reduction with a stated program and stated resources: an accepted root with a claim not held and no awareness break is a win of one of the four local games for the adversary followed by the tree extractor. Under the hypothesis that the salted Keccak is no better for a program of $\ell$ bits and $t$ steps than the ideal bound at $e = \lfloor t/\tau \rfloor + w$ evaluations, the probability is at most $2e\,(2^{-128} + 2^{-177}) + 43\,e^2 \cdot 2^{-256} + 8\,e^2 \cdot 2^{-508} + 4\,\alpha_S(\ell, e)$.
5. **The number, in the two forms of the hypothesis.** At depth 2, a list of $2^{20}$ inputs and $\tau = 1$: about $2^{-36.9}$ when the hypothesis is stated on the local games and the extractor's running time is inside the budget; about $2^{-63}$ for an adversary of $2^{64}$ steps when the hypothesis is stated on the adversary's own extracted tree. Both forms are theorems in the ideal model with advice, with the same number, because that model counts permutation calls and the extractor makes few. A third form reaches $2^{-63}$ with the hypothesis on the local games: the adversary reports its tree, and a node it does not report counts as a break of awareness (section 5.7).
6. **Still a sketch or given.** A sketch: the public-input phase for four words, and awareness as a theorem of the ideal model. Taken as given: the salted guest with its soundness theorem, the single-proof and tree statements at the salted functions, and the extractor program for the keyed hash. Assumed and not touched by the salt: awareness, the independence of the Keccak-f inside doom from the Keccak-f that computes challenges, and signature verification at the unsalted Keccak.

## 0. Background and notation

**What the theorem on the main branch is and why it fails.** It bounds the probability that a root proof is accepted while a claim on a uniformly random message is not held by the tree extracted from the adversary's output. Its hypothesis bounds three kinds of bad challenge for every program. A program with Keccak-256 collisions written into it violates the hypothesis: Merkle and DA hashing absorb nothing that is drawn after the program is fixed, so stored collisions work for every message ([advice.md](advice.md), [collision-finder.md](collision-finder.md)). A salt that enters every hash call on data the adversary chooses removes this: a collision stored before the salt is a collision for other inputs.

**Notation.**

- $f$ is Keccak-f[1600], a permutation of states of 25 lanes of 64 bits. $N = 2^{1600}$.
- $K$ is Keccak-256 as leanVM computes it: blocks of 136 bytes are XORed into lanes 0 to 16 and $f$ is applied; the padding is `0x01`, zeros, `0x80`; the digest is lanes 0 to 3 of the last state. For a state $s$, $\mathrm{cap}(s)$ is its lanes 17 to 24, 512 bits, which hashing never writes.
- The duplex of a transcript keeps up to four waiting scalars. A call writes scalar $i$ into lanes $4i$ to $4i+3$ (three limbs and a tag, 1 for a prover scalar and 4 for a proof-of-work nonce), zeros into the rest of lanes 0 to 15, keeps lanes 16 to 24 of the previous answer, and applies $f$. A challenge is lanes 0 to 2 of an answer. A Merkle root is absorbed as two scalars.
- $E$ is the challenge field of $2^{192}$ elements.
- The guest is leanVM's aggregation program. A node of the tree has a statement (signature claims, a DA digest, a deferred claim on the bytecode) and a witness (raw signatures, a DA matrix, at most 16 children with their proofs, batching hints).
- $\rho$ is the salt and $\sigma$ the seed, both 256 bits.

**Where leanVM hashes today.** A proof's Merkle leaves and inner nodes; the transcript, seeded with the IV $K(\text{tag} \,\|\, \text{bytecode})$ and the public input; the statement digest, which is the public input, with its two claim-list digests and the DA-claim digest; the batching transcript inside the guest, seeded from a label; the DA cells and nodes and the membership challenge, seeded from a label and the DA root; and signature verification.

## 1. The protocol change

The design is design S of the earlier notes with the seed in the public input. Each item says what an implementer changes.

### 1.1 Salt and seed

- **The salt** $\rho$ is a uniform 256-bit string, published once by a public process whose output cannot be known before, at a time after which the adversary's program counts as fixed. All work after the publication is online work and is counted in the budget.
- **The seed** is $\sigma = K(\rho \,\|\, \text{tag} \,\|\, \text{bytecode})$, with the tag and the bytecode as bytes exactly as in today's IV input. It is computed outside the guest, by the prover and the outer verifier, once per salt: about $4.9 \cdot 10^5$ permutation calls for the present bytecode.
- **The guest never sees $\rho$.** It reads $\sigma$ from its public input (1.5). So the bytecode does not depend on the salt.

### 1.2 The keyed hash

For a 256-bit key $s$,

```math
H_s(x) \;=\; K\big(s \,\|\, 0^{240\text{ bytes}} \,\|\, x\big).
```

The prefix is 272 bytes, two blocks. The state after it, $P_s = f(f(s \,\|\, 0))$ with $s$ in lanes 0 to 3 of the zero state, is computed once per execution, with two permutation calls, and every keyed hash continues the sponge from $P_s$. A keyed hash of $n$ bytes then costs $\lfloor n/136 \rfloor + 1$ calls, as $K$ does now: one for a 64-byte node, four for a 512-byte leaf, sixteen for a 2048-byte DA cell. In the guest its first block is XORed into $P_s$, one XOR instruction per message cell, where it is now written into a zero state. A prefix of two blocks keeps every later block at the cell positions it has today.

$P_s$ must be computed by instructions of the guest from the cells that hold the seed. If it were a hint, the adversary would choose it, and stored collisions for a chosen state would return.

### 1.3 Which calls change

With $s$ the seed of the node or the verifier that makes the call:

| Call | Today | Salted |
|---|---|---|
| Leaf and inner node of a proof's Merkle trees | $K(x)$ | $H_s(x)$ |
| DA cell, DA node, root of a padding row | $K(x)$ | $H_s(x)$ |
| Claim-list digest | $K(\text{claims})$ | $H_s(\text{claims})$ |
| DA-claim digest | $K(R \,\Vert\, z \,\Vert\, 0^8)$ | $H_s(R \,\Vert\, z \,\Vert\, 0^8)$ |
| Statement digest | $K(\text{seed} \,\Vert\, d_1 \,\Vert\, d_2 \,\Vert\, d_{\mathrm{DA}} \,\Vert\, \text{cells})$ | $D_s(\text{stmt}) = K(s \,\Vert\, d_1 \,\Vert\, d_2 \,\Vert\, d_{\mathrm{DA}} \,\Vert\, \text{cells})$, unchanged code |
| Seed call of a proof transcript | $f(\text{IV} \,\Vert\, \text{pub} \,\Vert\, 0)$ | $f(s \,\Vert\, \text{pub} \,\Vert\, 0)$ with a public input of eight lanes |
| Seed call of the batching | $f(K(\text{label}) \,\Vert\, 0)$, a constant of the bytecode | $f(s \,\Vert\, \lambda_B \,\Vert\, 0)$, one call in the guest |
| DA membership challenge | $f(K(\text{label}) \,\Vert\, R \,\Vert\, 0)$, one squeeze | $z_s(R)$: $f(s \,\Vert\, R \,\Vert\, \lambda_M \,\Vert\, 0)$, one squeeze |
| Later duplex calls | unchanged | unchanged |
| Signature verification, the `KECCAK` instruction | unchanged | unchanged |

Here $\lambda_B$ and $\lambda_M$ are the unkeyed digests of the two labels, constants as now, and each field of a seed call is four lanes. The root of a padding row of the DA matrix is today a constant of the bytecode. Under $H_s$ it is computed in the guest: the padding row is the zero row, its 128 cells are equal, so its root costs 16 calls for the cell and one for each of the seven levels.

Every string hashed by the salted protocol starts with $\rho$ or with $\sigma$, and every sponge starts at a call with $\sigma$ in lanes 0 to 3 and zero capacity. Section 4.2 uses exactly this.

### 1.4 What stays unsalted, and at what price

- **Signature verification** inside the guest. No price in the theorem: its conclusion is that a signature verifies under the unsalted Keccak. Advice about the signature schemes is outside it.
- **The two label digests.** No price: the adversary does not choose their inputs.
- **The `KECCAK` instruction and its table.** The guest calls the same permutation on other inputs.
- **Options not taken**, with their prices as upper bounds from the same proof technique, at $S = e = 2^{64}$. Each count is from the earlier notes and was confirmed by their referee as a count; none is claimed to be an attack of that size.
  - Claim-list digests unkeyed: their collisions are collisions of the unkeyed Keccak-256. They are visible in the extracted tree and stay an excluded event with no number.
  - DA-claim digest unkeyed: a term $2P_0 \cdot 2^{-192}$ before the transfer, about $2^{-60.4}$.
  - Batching seed left a constant: a term of order $24(S+512)\,e^2 \cdot 2^{-256}$ on the batching game, about $2^{-59.4}$.
  - The seed as a hint of the guest and not in the public input: one more game and the term $(12(S+512)+2)\,e^2 \cdot 2^{-256}$ (section 2.3).
- **What cannot stay.** The guest's hash calls on a proof's Merkle trees and on the DA tree must take the key. For DA this is a counterexample for every salt and every rule for the challenge: with the cell hash unkeyed, the four-way colliding cells of [advice.md](advice.md) give one root a space of rows of dimension 256, and for every challenge a nonzero row of it passes the linear test. For a proof's trees there is no counterexample of that strength and no proof either: the transfer of section 4.1 gives no bound when preset edges can put many words under one root.

### 1.5 The public input

**Today** the public input is one digest, held in memory words 0 and 1, and the public-input phase of the verifier binds these two words: it draws a challenge $r$ and claims, for each of the three limb columns of the memory, the value at the point $(r, 0, \dots, 0)$ of the line through that limb of the two words.

**Salted.** The public input is two digests $(p_0, p_1)$, 512 bits. Memory words 0 and 1 hold $p_0$ and words 2 and 3 hold $p_1$. The seed call of a transcript is $f(s \,\|\, p_0 \,\|\, p_1 \,\|\, 0)$, twelve lanes of rate. The public-input phase draws one challenge $r$ and claims, for each limb column, the value at the point $(r, r^2, 0, \dots, 0)$ of the multilinear extension of that limb of the four words. The number of challenges, and so the verifier's count of 12674 oracle queries, does not change.

- **A node's public input** is $(D_s(\text{stmt}), s)$: its statement digest and its seed.
- **The guest** reads its seed from words 2 and 3. Today it reads it as a hint. It checks its own statement digest against words 0 and 1 as now.
- **A child** is verified with IV $s$, hash $H_s$ and public input $(D_s(\text{child statement}), s)$, where $s$ is the parent's own seed.
- **The outer verifier** verifies the root with IV $\sigma$, hash $H_\sigma$ and public input $(D_\sigma(\text{stmt}), \sigma)$.

An equivalent formulation keeps a public input of one digest and lets the proof system write its own IV into words 2 and 3. Then the seed call is today's. The two differ only in who is said to supply the seed.

**Lemma PI (the phase's error; proved here).** Let $m_0, \dots, m_3$ and $w_0, \dots, w_3$ be elements of $E$ with $m \ne w$. Then at most 3 values of $r$ satisfy $\sum_b \mathrm{eq}((r, r^2), b)\,(m_b - w_b) = 0$. Proof: with $d = m - w$ the sum is $d_0 (1+r)(1+r^2) + d_1\, r(1+r^2) + d_2 (1+r) r^2 + d_3\, r^3$ in characteristic two. In the basis $1, r, r^2, r^3$ the four polynomials have the coefficient rows $(1,1,1,1)$, $(0,1,0,1)$, $(0,0,1,1)$, $(0,0,0,1)$, which are independent. So the sum is a nonzero polynomial of degree at most 3. $\square$

So a candidate whose first four memory words are not the public words survives the phase's challenge with probability at most $3/|E|$, where today's phase has $1/|E|$. As I read the statement of leanVM's assembly, the group that contains this challenge has the error $L_0 \cdot 7/|E|$ today, with $L_0$ the number of candidates, at most $2^{12}$ by the repository's notes; it becomes $L_0 \cdot 9/|E|$, far below $2^{-128}$. With two independent challenges the lemma's bound is $2/|E|$ and a proof costs one more permutation call.

### 1.6 The guest, function by function

- **Entry (`main`).** Read the seed from memory words 2 and 3 in place of the hint. Compute $P_s$. Compute the DA-claim digest under $H_s$.
- **Claim lists** (`claim_list_digest` and the child variants). Continue from $P_s$ in place of the zero state.
- **Child verifier (`verify_sub`).** The seed call takes six cells: the seed, the child's statement digest, the seed again. It passes $P_s$ to the opening code and the four public words to the table code.
- **Tables (`verify_tables`).** The public-input claim is the four-word form of 1.5, a few multiplications more.
- **Openings** (`opening_query`, `walk_path` and `walk_window`, `verify_merkle_cap`). Leaf and node hashes under $H_s$.
- **DA** (`da_verify_cell`, `da_levels`, `da_verify`). Cell and node hashes under $H_s$; the padding root computed.
- **Batching (`aggregate_claims`).** The seed call $f(s \,\|\, \lambda_B \,\|\, 0)$ in place of the constant capacity. The cells it absorbs are unchanged: the count, then for each child its statement digest and its two claims.
- **Untouched.** Every function that drives a transcript after the seed call (sumcheck, GKR, the Keccak reduction, WHIR folding, the terminal check), the statement digest, and the signature checks.

**Cost in permutation calls.** Two per execution for $P_s$, one per batching, 23 in an execution that opens a matrix with padding rows, and none per hash.

### 1.7 The outer verifier

It computes $\sigma$ from $\rho$ and the bytecode. It accepts a root statement, a root proof and a DA root $R$ (or none) when three things hold: the verifier with IV $\sigma$ and hash $H_\sigma$ accepts the proof for the public input $(D_\sigma(\text{stmt}), \sigma)$; the statement's deferred claim holds of the bytecode; and the statement's DA digest is $H_\sigma(R \,\|\, z_\sigma(R) \,\|\, 0^8)$, or the zero digest without a DA root. This is $\mathrm{RootAccepted}_\rho$.

### 1.8 The programs the design must withstand

No program of the earlier notes wins against this design in the ideal model, by section 4. The reasons, program by program:

| Program | Why it fails |
|---|---|
| Four-way colliding DA cells (advice.md) | Cells are hashed from $P_\sigma$, whose capacity is fresh. The stored equalities are for the zero state. |
| Two pairs of blocks with colliding capacities, 544 bytes; one such structure per cell position; $N$ copies (collision-finder.md) | Such pairs exist for every state by pigeonhole, and they are stored for one capacity. The capacity of $P_\sigma$ meets a stored one with probability $2^{-512}$ per structure. |
| Tables that steer a hash to one stored digest for a product set of inputs | The tables fix a capacity after the first block. Under $H_\sigma$ and in the statement digest the first block starts with $\sigma$. |
| A root that reaches a message through any 32-byte window of a listed input | The theorem has no message, and every hash on the path is keyed. |
| Whole stored words under one Merkle root | Leaves and nodes are keyed. |
| A stored batching solution, a stored proof, a DA root fixed in advance | Every transcript starts at a call with $\sigma$ in lanes 0 to 3. |
| A node proved under a seed of the adversary's choice | The node's seed is two memory words that the node's proof binds to $\sigma$ (section 2). |
| A table of answers for $n$ salts | It wins with probability $n \cdot 2^{-256}$, below the advice term. |
| A generator that prints the advised program | The printed program is fixed before the salt. |
| Listing one of two openings after the challenge | It needs a collision under $H_\sigma$ found after the salt, and then the collision game is won. |
| The adversary chooses the salt, or the program after the salt | Outside the theorem. With $n$ candidate salts every bound is multiplied by $n$. |

## 2. Every node runs under the published seed

### 2.1 What is taken as given

The theorems of this section and of section 5 are about a system that does not exist yet. They take four statements as given. Each is a theorem about the present system, and the Lean name is the present one.

- **G1, the guest.** One bytecode and a decoder program such that, on every valid execution of the guest on a public input $(p_0, p_1)$, the decoder outputs a statement and a witness with $D_{p_1}(\text{stmt}) = p_0$, at most 16 children, and the node relation $\mathrm{NodeRelation}_S$ under the seed $p_1$. $\mathrm{NodeRelation}_S(\text{bytecode}, s, \text{stmt}, w)$ is the present `NodeRelation` with every hash and sponge of 1.3 taken under $s$ and every child verified as in 1.5. (Present: `compiledGuestKnowledgeSoundness`, where the seed is an output of the decoder.)
- **G2, one proof.** For the verifier with IV $\sigma$, hash $H_\sigma$ and a public input of eight lanes: if it accepts a proof and leanVM's extractor on a list $L$ returns no execution that is valid for that public input, then the run has an unlisted input, a list collision, an escape at a column query over an incomplete word, or a witness escape. The events are the present definitions at the hash answers $H^*$ and the permutation $f$, where $H^*$ answers $\sigma$ at the IV input and $H_\sigma(x)$ at every other $x$. (Present: `singleProofCore`.)
- **G3, the children.** If a node satisfies $\mathrm{NodeRelation}_S$ under $s$ and its deferred claim holds of the bytecode, then every child's proof is accepted by the full verifier with IV $s$ for the public input $(D_s(\text{child statement}), s)$ and the child's deferred claim holds, or a batching challenge of the node is bad. (Present: `children_sound`, with `verify_of_verifyDeferred` for a given IV.)
- **G4, binding at one seed.** Two statements of the bytecode's shape with $D_s(\text{stmt}) = D_s(\text{stmt}')$ are equal, or two different strings among the statement preimages under $s$ and the claim-list inputs under $H_s$ have one Keccak-256 digest. (Present: `StatementDigestBinds`, used at two equal seeds.)

### 2.2 The seed lemma and the tree statement

The tree extractor is the present one with $\sigma$ in place of the deployed seed: at a node with statement $\text{stmt}$ and proof $\pi$ it runs leanVM's extractor on the list for the public input $(D_\sigma(\text{stmt}), \sigma)$, runs the decoder on the execution, and continues with the children of the decoded witness, down to depth $d$.

Call a node *sound* when the full verifier with IV $\sigma$ accepts its proof for $(D_\sigma(\text{stmt}), \sigma)$ and its deferred claim holds of the bytecode. Call it *explained* when its decoding exists, the decoded statement is the node's statement, and $\mathrm{NodeRelation}_S$ holds under $\sigma$.

**Lemma 1 (the seed; proved here from G1, G2, G4).** A sound node is explained, or it has an event of G2, or two different strings that start with $\sigma$ have one Keccak-256 digest.

*Proof.* If the node has no event of G2, the extractor returns an execution $t$ that is valid for the public input $(D_\sigma(\text{stmt}), \sigma)$. A valid execution holds its public input in memory words 0 to 3, so words 2 and 3 of $t$ hold $\sigma$. By G1 the decoder outputs a statement $\text{stmt}'$ and a witness with $D_\sigma(\text{stmt}') = D_\sigma(\text{stmt})$ and $\mathrm{NodeRelation}_S$ under $\sigma$: the seed in both is the second half of the public input, and that half is $\sigma$. By G4, $\text{stmt}' = \text{stmt}$, or two different statement preimages under $\sigma$, or two different claim-list inputs under $H_\sigma$, have one digest. All of these strings start with $\sigma$. $\square$

**Which statement about one proof gives it.** The conclusion of G2 that the extracted execution is valid *for the public input*. Today that conclusion pins two memory words to the statement digest. Here it pins four, and two of them are the seed. The seed of a node is then not something the decoder outputs and a digest has to bind. It is read off the execution.

**Lemma 2 (the tree; proved here from G1 to G4).** If $\mathrm{RootAccepted}_\rho$ holds, then the claims of the root statement are held by the extracted tree, or some node of the tree has one of: an unlisted input; a list collision; an escape at a column query over an incomplete word; a witness escape; a bad batching challenge; two different strings starting with $\sigma$ with one digest; a matrix that opens the DA claim derived from the DA root with a row that is not a codeword; or the derived DA claim has the zero digest under $H_\sigma$.

*Proof.* The root is sound by $\mathrm{RootAccepted}_\rho$. By lemma 1 a sound node is explained or has an event. By G3 the children of an explained sound node are sound, or the node has a bad batching challenge. So by induction on the level every node of the tree is sound and explained, or an event of the list occurs at a node. In a tree whose nodes are all explained, follow a claim down. A signature claim of an explained node is a raw signature's claim, which verifies, or is in a child's list; so it is backed at some node or reaches depth $d$. The DA digest of an explained node is that of a matrix the node opens, or zero, or a child's. If a node opens a matrix with a claim $c$ whose digest is the root statement's DA digest, then $c$ is the claim $(R, z_\sigma(R))$ that the outer verifier derives, or two different 64-byte strings have one digest under $H_\sigma$. If $c$ is the derived claim, the rows are codewords or the node has the membership event. If the digest is zero, the derived claim has the zero digest. $\square$

The proof follows the present Lean proof of `applicationSoundness` step for step. The one difference is lemma 1, where the present proof compares two seeds through the digest.

**"Held"** is as on the main branch, for all claims of the root statement and not only those on one message: every signature claim has a raw signature in the tree that verifies or reaches a node at depth $d$; and for a DA root, some node's matrix opens the derived claim with codeword rows, or the digest reaches depth $d$. The case "the derived claim has the zero digest" is not part of "held" here. It is charged to the collision game (section 3.1).

### 2.3 The seed as a hint, for comparison

If the public input stays one digest and the guest reads its seed as a hint, lemma 1 fails at one step: the decoded seed $s'$ is an output of the decoder, tied to $\sigma$ only by $K(s' \,\|\, \cdots) = K(\sigma \,\|\, \cdots)$. A node whose execution ran under $s' \ne \sigma$ is a collision between a string that starts with $\sigma$ and one that does not, and everything the node hashed is keyed with $s'$, for which stored collisions may exist. This needs a fifth game.

- **SEED.** Output pairs $(x, x')$. Win if for some pair $x$ starts with $\sigma$, $x'$ does not, and $K(x) = K(x')$.
- **Its bound** in the ideal model with advice is $U_{\mathrm{SEED}}(S,e) = (12(S+512)+2)\,e^2 \cdot 2^{-256} + \alpha_S(S,e)$. Proof, in the experiment of lemma S1 below: the chain of $x$ is answered by the fresh permutation. The chain of $x'$ is answered by the permutation that holds the preset edges throughout, or it joins the fresh one. In the first case the two digests are lanes 0 to 3 of a fresh answer and of an output of the other permutation, and for each such pair the one sampled later is uniform over at least $N - P_0 - e$ states, so some pair agrees with probability at most $(eP_0 + e^2/4)(1 + 2^{-1000}) \cdot 2^{-256}$. In the second case two different calls of the fresh permutation agree on 256 bits, at most $e^2 \cdot 2^{-257}$. Doubling and $P_0 \le 6(S+512)e + 1$ give the bound. This proof is from the last referee report and has not been refereed.
- **The term is a product of the transfer.** The best program I know holds a table of about $S/2^{13}$ preimages and wins with probability about $S\,e \cdot 2^{-269}$. Whether a term linear in $S\,e$ can be proved is open. It would be a bound for inverting, at one of $e$ fresh digests, a function known in advance.

**Comparison.**

| | Seed as a hint | Seed in the public input |
|---|---|---|
| Games in the hypothesis | five | four |
| Extra term | $(12(S+512)+2)\,e^2 \cdot 2^{-256}$: $S \cdot 2^{-124.4}$ at $e = 2^{64}$, $S \cdot 2^{-72.2}$ at $e = 2^{90.1}$ | none |
| A node's seed is $\sigma$ | unless a collision with one free input | by the validity of the extracted execution |
| Change of the proof system | none | the public input is four memory words; the public-input phase, its soundness and its completeness change |
| leanVM's density theorems | reused as they are | proved again in the public-input phase |
| Guest functions beyond 1.6 | none | the entry, the child's seed call, the public-input claim |

**Judgment.** The change is right and I specify it, as the brief asks. It removes a game, a term and the only place where the tree's binding rests on an unkeyed collision. Its numbers matter when the extractor's time is in the budget: there the seed-link term exceeds the main term for programs above $2^{35.3}$ bits. With $e$ near $2^{64}$ the term is below the main term for programs up to $2^{61.4}$ bits, so there the change buys a simpler statement and no better number. Its cost is of another kind than the rest of the design: it is the one part that changes the verifier program, the object leanVM's round-by-round analysis is about. If that change is not wanted, the hint variant is the fallback, with the bound of section 5 plus $U_{\mathrm{SEED}}$. Section 8 orders the formalization so that the hint variant comes first and the public input second.

## 3. The local games

All games are played for a salt $\rho$ and its seed $\sigma$. A player receives $(\rho, \sigma)$ and outputs records. A challenger checks them. The games contain no tree, no extractor and no recursion.

### 3.1 The four games

- **CR.** Output a list of byte strings, each starting with $\sigma$ or equal to $\rho \,\|\, \text{tag} \,\|\, \text{bytecode}$. Win if two different ones have one Keccak-256 digest, or one has the zero digest.
- **ZT-P (a proof's challenge groups).** Output a list $L$ of byte strings and pairs of a public input of eight lanes and a proof of the guest. Win if $L$ with the IV input has no collision under $H^*$ and some pair has a witness escape on $L$: the verifier with IV $\sigma$ accepts, and on the history read through $L$ a group of challenges leaves leanVM's doom, opening no column or over committed words that $L$ holds completely (`WitnessEscape` at the answers $H^*$ and $f$).
- **ZT-B (batching).** Output pairs of the claims of at most 16 children, each of the bytecode's shape, and batching hints whose message list has $n_B = \log_2|\text{bytecode}|$ rounds. Win if some pair has a bad batching challenge (`BatchBad`) in the batching transcript seeded with $f(\sigma \,\|\, \lambda_B \,\|\, 0)$.
- **ZT-M (membership).** Output pairs of a root $R$ and a matrix of 1 to 1024 rows of $2^{15}$ symbols. Win if some matrix commits to $R$ under $H_\sigma$, every row passes leanDA's test at $z_\sigma(R)$, and a row is not a codeword.

The last three are modelled on zero-testing in the sense of [ZT26, Definition 11, p. 11] with a key; ZT-M is an instance, while in ZT-B and ZT-P the polynomial of a later challenge depends on earlier challenges, which [ZT26, Remark 5] excludes. The definition: a hash and a commitment have the property for a map from messages to polynomials if it is hard to find a message whose polynomial is not zero and vanishes at the hash of the commitment. [ZT26, Remark 5, p. 11] says that the map must not be able to call the hash. Here the data is in the clear in ZT-B, under a Merkle root in ZT-M, and under Merkle roots read through a list in ZT-P.

**Two changes against the earlier statement of these games.** ZT-B asks for children of the bytecode's shape, which closes a point the first referee left open (section 4.6), and for hints of $n_B$ rounds: a round's gap polynomial depends on the number of rounds, and without the condition one call carries up to $2(n_B+1)$ bad challenges ([spec-referee.md](spec-referee.md), section 3.1). At an explained node whose deferred claim has the bytecode's shape the hints have $n_B$ rounds, so the reduction is unaffected. CR counts a zero digest, so that the case "the derived DA claim has the zero digest" of lemma 2 is charged.

### 3.2 The three densities

Each is defined without the hash that computes the challenge.

- $\delta_P$: the supremum, over public inputs and reachable boundaries $h$ of the verifier's program, of $2^{-\min(g,64)}$ times the probability, over the uniform challenges of the group after $h$, that the group's end $h_e$ is *bad*. Here $g$ is the proof-of-work bits of the move that ends $h$. The end is bad when the group opens no column and the challenges are bad on $h$ (`BadChallenges`: some reachable history that lists fewer columns than $h$ is doomed at $h$ and not after the challenges), or when the group opens columns, $h$ is doomed and $h_e$ is not.
- $\delta_B = 17 \cdot 2^{-191}$, leanVM's `batchε` at 17 (`batchε_eq_pow`).
- $\delta_M$: `membershipError`, the largest share of the challenges at which a row that is not a codeword passes. $\delta_M \le (2^{14}-1) \cdot 2^{-192}$ (`card_acceptSet_le`).

**What is proved of $\delta_P$.** The first kind of bad end has probability at most $2^{-128}$ after the discount (`badChallengesDensity`), and the second at most the certificate's escape bound, also at most $2^{-128}$ after the discount (`leanVmCert_bound`). So $\delta_P \le 2^{-127}$. If at every reachable boundary the group either always or never opens a column, one of the two kinds is empty and $\delta_P \le 2^{-128}$. Call this fact (Q). It holds by the text of the verifier's program: the program opens columns at one place, the query step of a level of the WHIR opening, and that step starts with a proof of work of 17 bits, which is a prover move, and reaches the opening through challenges only, with no branch. So the group after that proof of work always opens, and no other group contains an opening. The repository's density proof has the first half as a lemma (`mustOpen_queryFrag`); I found no Lean statement of the second half. The numbers below use $2^{-128}$. Both Lean theorems are about the present verifier program; for the public-input phase of 1.5 see section 4.8.

$\delta_B + \delta_M \le 16417 \cdot 2^{-192} < 2^{-177}$.

### 3.3 The bounds

For $S$ bits and $e$ evaluations:

```math
\begin{aligned}
\alpha_S(S,e) &= \big(24(S+512)\,e + 6\big) \cdot 2^{-256} + \big(24(S+512) + 16\big)\,e^2 \cdot 2^{-512}, \\
U_{\mathrm{CR}}(S,e) &= e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508} + \alpha_S(S,e), \\
U_{X}(S,e) &= 2e\,\delta_X + 14\,e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508} + \alpha_S(S,e) \quad \text{for } X \in \{\mathrm{P}, \mathrm{B}, \mathrm{M}\}.
\end{aligned}
```

At $S = e = 2^{64}$ the advice term $\alpha_S$ is $2^{-123.4}$.

## 4. The ideal model with advice

### 4.1 The model, and the transfer to preset edges

**The model** is that of [NUB18, pp. 7–8]. A permutation $\pi$ of the states is drawn uniformly. A first stage, unbounded, sees all of $\pi$ and writes $S$ bits. A second stage receives these bits and makes at most $T$ queries to $\pi$ and $\pi^{-1}$. A challenger, with its own queries, interacts with the second stage and outputs a bit. Here the challenger draws $\rho$, computes $\sigma$, hands both to the second stage, receives the records and checks them. The salt is drawn after the first stage.

**The bit-fixing model.** The first stage hands over a list of at most $P$ input–output pairs without collisions, and $\pi$ is uniform among the permutations that contain the list.

**The transfer** [NUB18, Theorem 1, part 2, p. 9]: if a game with a win probability is $\varepsilon'$-secure in the bit-fixing model with $P \ge 6(S + 2\log_2 \gamma^{-1}) \cdot T^{\mathrm{comb}}$, then it is secure with advice for $\varepsilon \le 2\varepsilon' + 2\gamma$. $T^{\mathrm{comb}}$ is the number of queries of the second stage and the challenger merged into one algorithm, and it has to be a bound for every attacker. So each game needs a cap on what the challenger computes on the output: an output whose check costs more than $w$ calls loses.

I take $\gamma = 2^{-256}$ and $P_0 = \lceil 6(S+512)\,e \rceil$, where $e$ bounds $T^{\mathrm{comb}}$.

**How $e$ is counted.** $e = T + w$. The check cost $w$ of an output counts every Keccak-256 call by the blocks of its padded input, the two prefix blocks of a keyed hash included at every call, every sponge call as one, and the hash of the seed twice. The first rule is how the Lean transfer theorem of 4.3 counts. The last is used in 4.2. Both only enlarge $e$.

**In the ideal model the Keccak-f inside leanVM's doom stays the fixed function.** The ideal permutation hashes and derives challenges. The statements proved, and doom, are about programs whose `KECCAK` instruction is the real one. The model cannot say anything about a relation between the two; section 6 lists this as an assumption.

### 4.2 Lemma S1: chains from the salt do not meet preset edges

**The root sets.** $I_\rho$ is the set of states with $\rho$ in lanes 0 to 3 and zero capacity. $J_\sigma$ is the set of states with $\sigma$ in lanes 0 to 3 and zero capacity. By 1.3 every chain of calls of the challenger starts in $I_\rho \cup J_\sigma$, and each later call of a chain has the capacity of the answer before it: Keccak-256 and the duplex both keep lanes 17 to 24.

**Setting.** Fix a consistent list $E_0$ of at most $P_0$ edges, and let $\pi$ be uniform among the permutations that contain it. The challenger draws $\rho$, computes $\sigma$ with forward queries, and hands $(\rho, \sigma)$ to an algorithm that knows $E_0$ and makes forward and inverse queries. Then the challenger makes further forward queries. There are at most $e$ queries in all, and $P_0 + e \le N/2$.

A forward query $s$ is *tainted* if $s \in I_\rho$, or $\sigma$ is defined and $s \in J_\sigma$, or $\mathrm{cap}(s) = \mathrm{cap}(y)$ for the answer $y$ of an earlier tainted forward query. Taint is monotone: a query that is tainted once is tainted later.

**The isolated experiment.** A tainted forward query is answered by a uniform permutation $\pi''$, sampled lazily and independent of everything else. An inverse query on a value that $\pi''$ returned earlier is answered by the input that produced it. Every other query is answered by a permutation $\pi'$ that is uniform among those containing $E_0$ and independent of $\pi''$.

**Statement.** For every event $A$ of the view (the queries, the answers and the challenger's verdict), $\Pr_{\text{real}}[A] \le \Pr_{\text{isolated}}[A] + \Pr_{\text{isolated}}[\mathrm{Bad}]$, with

```math
\Pr[\mathrm{Bad}] \;\le\; 2P_0\,(1 + 2^{-1000}) \cdot 2^{-256} \;+\; (2eP_0 + 7e^2) \cdot 2^{-512} \;+\; e \cdot 2^{-760}.
```

**Proof.** Run the isolated experiment and keep four sets: $X_T, Y_T$, the inputs and answers of the tainted forward queries so far, and $X_U, Y_U$, the inputs and outputs of the edges of $\pi'$ revealed so far, which contain those of $E_0$ from the start. Bad is the union of eight events.

1. *An input of $E_0$ lies in $I_\rho$.* $E_0$ is fixed before $\rho$ is drawn, so the probability is at most $P_0 \cdot 2^{-256}$.
2. *Two tainted answers have one capacity, or a tainted answer has capacity zero.* A fresh tainted answer is uniform over at least $N - e$ states, and $2^{1088}$ states share a capacity, so the probability is at most $2(e+1) \cdot 2^{-512}$ per query.
3. *An input of $E_0$ lies in $J_\sigma$.* Off event 2 the last call of the chain of $\sigma$ is a fresh tainted query: a repeated call would have the capacity of an earlier tainted answer or zero. So $\sigma$ is lanes 0 to 3 of an answer that is uniform over at least $N - e$ states, and at that time the only edges of $\pi'$ are those of $E_0$. The probability is at most $P_0 \cdot 2^{1344}/(N - e) \le P_0 (1 + 2^{-1000}) \cdot 2^{-256}$.
4. *A fresh tainted answer $y$ has $\mathrm{cap}(y) = \mathrm{cap}(x)$ for some $x \in X_U$.* At most $2(P_0 + e) \cdot 2^{-512}$ per query.
5. *A fresh tainted answer lies in $Y_U$.* At most $2(P_0+e)/N$ per query.
6. *A fresh forward answer of $\pi'$ lies in $Y_T$.* At most $2e/N$ per query.
7. *A fresh inverse answer of $\pi'$ lies in $X_T$.* At most $2e/N$ per query.
8. *A fresh inverse answer $x$ of $\pi'$ lies in $I_\rho \cup J_\sigma$, or $\mathrm{cap}(x)$ is the capacity of an earlier tainted answer.* The answer is uniform over at least $N - P_0 - e$ states, $|I_\rho \cup J_\sigma| \le 2 \cdot 2^{832}$, so the probability is at most $4 \cdot 2^{-768} + 2e \cdot 2^{-512}$ per query. No inverse query is made before $\sigma$ is defined.

Off these events two invariants hold. First, $X_T \cap X_U = \emptyset$. An element of $X_U$ is a preset input, an untainted forward query or an inverse answer. It is not a root (events 1, 3 and 8, and the definition of untainted). Its capacity was not that of an earlier tainted answer (event 8 and the definition; a preset input is there before any tainted answer). No later tainted answer took its capacity (event 4). So it is never tainted, and every element of $X_T$ is. Second, $Y_T \cap Y_U = \emptyset$, by events 5 and 6 and because an inverse query on a value of $Y_T$ creates no edge of $\pi'$.

Now compare the experiments query by query. While no event has occurred, both classify every query the same way, because taint is a function of the view. A fresh tainted query is not in $X_U$ by the first invariant. In the real experiment its answer is uniform outside $Y_T \cup Y_U$, and in the isolated one outside $Y_T$; the difference is event 5. A fresh untainted forward query is not in $X_T$ by monotone taint, and the same holds with event 6. A fresh inverse query has, in the real experiment, an answer uniform outside $X_T \cup X_U$, and in the isolated one outside $X_U$; the difference is event 7. Repeated queries, queries on preset points and inverse queries on values of $Y_T$ return stored values in both. So at every step an answer that is not bad is at least as likely in the real experiment as in the isolated one, and events 1 to 4 and 8 are events of the common view. Hence every view without Bad is at least as likely in the real experiment, and $\Pr_{\text{real}}[A] = 1 - \Pr_{\text{real}}[\neg A] \le 1 - \Pr_{\text{isolated}}[\neg A \wedge \neg\mathrm{Bad}] \le \Pr_{\text{isolated}}[A] + \Pr_{\text{isolated}}[\mathrm{Bad}]$.

Summing over at most $e$ queries: events 1 and 3 give the first term; events 2, 4 and 8 give $(2e(e+1) + 2e(P_0+e) + 2e^2) \cdot 2^{-512} \le (2eP_0 + 7e^2) \cdot 2^{-512}$ for $e \ge 2$; the rest is below $e \cdot 2^{-760}$. $\square$

**Consequence: the game without advice.** In the isolated experiment the challenger's calls are all tainted, so they are answered by $\pi''$, and $\pi'$ with $E_0$ is independent of $\pi''$. So an adversary without advice, in the plain random-permutation model with the permutation $\pi''$, simulates the second stage. It has $E_0$ built in and samples $\pi'$ itself. It first recomputes the hash of the seed, to know the capacities on that chain. Then it forwards tainted forward queries to its oracle, answers inverse queries on earlier answers from its table, and answers every other query from $\pi'$. It makes no inverse query, and with the challenger it makes at most $e$ queries, the hash of the seed being counted twice in $e$. Its view is that of the isolated experiment. So if every adversary without advice wins a game with probability at most $\varepsilon^{\mathrm{plain}}(e)$, the bit-fixing bound is $\varepsilon^{\mathrm{plain}}(e) + \Pr[\mathrm{Bad}]$.

The recomputation of the seed's chain is a repair made here. The earlier notes let the simulation recognise tainted queries without saying how it knows the capacities on a chain that the challenger computed.

**Relation to the literature.** This is the argument of [NUB18, Theorem 5, p. 16], which proves collision resistance with advice of a sponge with a uniform capacity IV. Its proof, on pp. 16–17, follows the event that no preset supernode is reachable from the IV and has the bit-fixing bound $O\big((T+\ell)^2/2^r + ((T+\ell)^2 + (T+\ell)P)/2^c\big)$, the form of the term in $2^{-512}$ above. The lemma differs in three ways: the roots carry the salt in the rate; the duplex chains of the transcripts run over the same permutation; and the conclusion is the whole game without advice and not one property. The simulation is that of [RON18, Section 6.1 and Theorem 17, p. 30] for a salt prefixed to every query of a random function, where it costs $P/K$ for $K$ salts.

### 4.3 From one permutation to two random functions

In the *two-oracle model* the hash is a random function $H$ from byte strings to digests, and the duplex's permutation call is an independent random function $F$ on states. The adversary queries both.

**Lemma S2 (taken from a Lean theorem).** For each of the four games, the win probability of an adversary without advice in the plain random-permutation model is at most its win probability in the two-oracle model, for an adversary with at most as many queries, plus $e^2 \cdot 2^{-508}$.

This is leanVM's `keccak256_transfer2`. I read its statement: it is for an honest part before the adversary that only hashes, an adversary with the hash and both directions of the permutation, an honest part after it that hashes and calls the permutation in a duplex, a bound on the cost of the whole game, and any predicate of what the last part returns. The salted games have that shape. The challenger computes $\sigma$ by a hash before the adversary. Its check hashes strings and makes direct calls that keep lanes 16 to 24 of an earlier direct answer or start from zero capacity with lane 16 zero, which is the theorem's duplex condition. The instance for the salted games has not been written in Lean.

In the two-oracle model the salted protocol hashes $\rho \,\|\, \text{tag} \,\|\, \text{bytecode}$ to get $\sigma$, hashes $\sigma \,\|\, 0^{240} \,\|\, x$ for $H_\sigma(x)$, and hashes statement preimages that start with $\sigma$. For a string $u = \sigma \,\|\, 0^{240} \,\|\, x$ call $x$ its *payload*.

### 4.4 Structure in the two-oracle model

Let $Q \le e$ be the number of oracle queries of the adversary and the challenger. A query is *fresh* if its input was not queried before; a fresh answer is uniform and independent of everything before it.

- The *link* of an answer of $F$ is its lanes 16 to 24, 576 bits. The *back* of a query to $F$ is lanes 16 to 24 of its input.
- The *predecessor* of a query $u$ to $F$ is an earlier query to $F$ whose answer has the link $\mathrm{back}(u)$.
- A query *names* 256-bit strings. A hash query with a payload of 64 bytes names the two halves of the payload. A query $u$ to $F$ names five strings: for $i = 0, 1, 2$ the string of lanes $4i$, $4i+1$, $4i+4$, $4i+5$ of its input, which is the digest that waiting scalars $i$ and $i+1$ form; the string of lanes 12 and 13 of its predecessor's input and lanes 0 and 1 of its own, which is the digest formed by the predecessor's last scalar and its own first; and its lanes 4 to 7, the second field of a seed call.

**The event $\mathsf{Col}$.** Some fresh answer is one of the following.

- A digest that equals an earlier digest, or a string named by an earlier query or by the query itself.
- An answer of $F$ whose link equals the link of an earlier answer, the back of an earlier query or of the query itself, or zero.

A fresh digest is compared with at most $Q + 5Q$ strings of 256 bits, and a fresh link with at most $2Q + 1$ strings of 576 bits. So

```math
\Pr[\mathsf{Col}] \;\le\; 6\,Q^2 \cdot 2^{-256} + 3\,Q^2 \cdot 2^{-576} \;\le\; 7\,Q^2 \cdot 2^{-256}.
```

Counting the strings a query names in its own input is a repair of the first referee report: without it a node whose payload contains its own digest is not excluded.

**Facts off $\mathsf{Col}$.**

- **(a) Order.** If a query names a string that is the digest of a hash query, that hash query was made earlier. If a query to $F$ has a predecessor at the end of the game, it had it when it was made. Otherwise a later fresh answer would equal a named string or a back.
- **(b) Uniqueness.** Two different hash queries have different digests. Two different queries to $F$ have different links, and no link is zero. So a query to $F$ has at most one predecessor, and a query with back zero has none.
- **(c) Stability.** Let a query made at time $\tau$ name the string $r$. Then every Merkle opening against $r$ that the hash answers of the whole game accept has all its hash inputs queried before $\tau$. Proof: an accepted opening hashes a leaf to $d_0$, then for each level a 64-byte payload that contains $d_{j-1}$ to $d_j$, ending at $r$. The query with digest $r$ precedes $\tau$ by (a). Its payload names $d_{j-1}$, so the query with that digest precedes it, and so on down to the leaf. So the word under $r$, as the hash inputs of the whole game list it, is the word as the inputs before $\tau$ list it, and by (b) every position holds at most one leaf.
- **(d) Chains.** For a query $u$ to $F$ follow predecessors back until a query without one. This chain is unique, and all of it was made before $u$. If it ends at a query with back zero, that is a seed call. The chain is a function of the log before $u$ and of the input of $u$.

### 4.5 The charging lemma

The *continuations* of a query $u$ to $F$ are $u^{(0)} = u$ and $u^{(j+1)}$, the state with zeros in lanes 0 to 15 and the link of the answer of $u^{(j)}$ in lanes 16 to 24. These are the calls of a duplex that squeezes repeatedly with no waiting scalar.

A *reader* is a deterministic procedure that reads states $y_0, y_1, \dots$ one at a time, decides after each whether to read another, and outputs 0 or 1. Its *measure* is the probability that it outputs 1 on independent uniform states.

**Lemma 4.** Let a rule assign to every pair of a log and an input of $F$ a reader of measure at most $\delta$. Let $W$ be the event that, for some query $u$ to $F$ that is fresh when made, the reader assigned to the log before $u$ and the input of $u$ outputs 1 on the answers of $u^{(0)}, u^{(1)}, \dots$ in the game, all the answers it reads having been queried. Then $\Pr[W \wedge \neg\mathsf{Col}] \le Q\,\delta$.

*Proof.* Fix the position of $u$ among the queries. The reader is fixed by the log before $u$. The answer of $u$ is uniform and independent of that log. If the reader asks for another state, $u^{(1)}$ must be queried. Had it been queried before $u$, the fresh answer of $u$ would have a link equal to the back of an earlier query, which is $\mathsf{Col}$. So it is first queried after $u$, and its answer is then uniform and independent of everything before, the answer of $u$ included. The same holds for each further continuation. Define $Y_j$ as the answer of $u^{(j)}$ if it is first queried after $u^{(j-1)}$ was answered, and as a new independent uniform state otherwise. The $Y_j$ are independent and uniform, and off $\mathsf{Col}$ they are the answers the reader reads. So the reader outputs 1 off $\mathsf{Col}$ with probability at most $\delta$, and a union over at most $Q$ positions gives the bound. $\square$

The lemma is stated for a reader and not for a set of $k$ challenges starting at $u$. This is the restatement the first referee asked for: a group's length can depend on its challenges, and the first answer may carry no challenge of the group.

### 4.6 The four bounds in the two-oracle model

**CR: at most $e^2 \cdot 2^{-256}$. Proved here.** Every string of the list is one input of $H$. Two different ones have one digest with probability at most $Q^2 \cdot 2^{-257}$, and one of at most $Q$ has the zero digest with probability at most $Q \cdot 2^{-256}$.

**ZT-M: at most $e\,\delta_M + 7e^2 \cdot 2^{-256}$. Proved here.** The challenger hashes the matrix, compares the root with $R$, makes the seed call $u = F(\sigma \,\|\, R \,\|\, \lambda_M \,\|\, 0)$ and its first continuation, and reads $z$ from lanes 0 to 2 of the continuation's answer. The seed call names $R$ in its lanes 4 to 7.

- *The matrix is fixed at $u$.* Off $\mathsf{Col}$, by (b), every digest under $R$ has one preimage, which is a 64-byte payload (an inner node) or a 2048-byte payload (a cell). So $R$ determines one tree and one padded matrix. By (c) all of it is in the log before the first query of $u$. A matrix that commits to $R$ is the padded matrix without some of its last rows, and the rows left out are zero rows, which are codewords.
- *The reader at $u$.* If the log before $u$ holds a padded matrix under the string in lanes 4 to 7 and it has a row that is not a codeword, let $i^*$ be the first such row. The reader reads $y_0$ and $y_1$ and outputs 1 if lanes 0 to 2 of $y_1$ are a challenge at which row $i^*$ passes the test. Otherwise it outputs 0. Its measure is at most $\delta_M$.
- *A win gives $W$.* A winning matrix has a row that is not a codeword, so it contains row $i^*$, and every row passes at $z$.

Lemma 4 gives the bound.

**ZT-B: at most $e\,\delta_B + 7e^2 \cdot 2^{-256}$. Proved here; a sketch in the earlier notes.** The batching transcript makes the seed call, absorbs the cells before the challenge (the count as a power of the generator, padded to four cells, then each child's statement digest and two claims, padded to a multiple of four), squeezes $\lambda$, and for each sumcheck round absorbs the round's two values and squeezes that round's challenge. Absorbing is lazy: a call carries the four cells waiting before it. So the call $u_\lambda$ that produces $\lambda$ carries the last four cells, and the call $u_j$ that produces the challenge of round $j$ carries that round's two values.

- *The children are fixed at $u_\lambda$.* By (d) the chain behind $u_\lambda$ is unique and earlier. Its inputs hold all cells absorbed, with their tags, in order; a tag is not zero, so the number of waiting scalars of a call is read off its input. For children of the bytecode's shape every child has the same number of cells, so the cells determine the count and each child's digest and claims (`parseChild_childCells` in leanVM's formalization). This is the point the first referee did not check; it holds because the game asks for the shape, and the shape holds at every node the reduction of section 5 uses.
- *The reader at $u_\lambda$.* The gaps of the children's claims, claimed value less true value of the bytecode's extension, are fixed. If a gap is not zero, the reader reads $y_0$ and outputs 1 if the challenge in its lanes 0 to 2 is a root of the polynomial whose coefficients are the gaps. The polynomial has degree at most 31 for at most 16 children. Measure at most $31 \cdot 2^{-192}$.
- *The reader at $u_j$.* The chain behind $u_j$ fixes the children, $\lambda$ (in the answer of $u_\lambda$, which is in the log before $u_j$), the earlier rounds' values and challenges, and this round's values (in the input of $u_j$). So the round's gap polynomial, of degree at most 2, is fixed. If it is not zero, the reader outputs 1 if the challenge of $y_0$ is a root. Measure at most $2 \cdot 2^{-192}$.
- *One role per call.* A query to $F$ has one chain, and its place in the chain says whether it is an absorbing call, $u_\lambda$ or some $u_j$. So the rule assigns one reader to a call, of measure at most $34 \cdot 2^{-192} = \delta_B$. The number of challenges of one batching is not a factor.
- *A win gives $W$.* `BatchBad` says that the lambdas are bad for the gaps or that some round is bad, which is the reader's condition at $u_\lambda$ or at $u_j$.

Lemma 4 gives the bound.

**ZT-P: at most $e\,\delta_P + 7e^2 \cdot 2^{-256}$. Proved here from three Lean theorems; a sketch in the earlier notes.** The challenger hashes the IV input and the list $L$, runs the verifier on each pair, and evaluates the event. Let $L'$ be the set of all hash payloads queried in the game. Then $L \subseteq L'$, and off $\mathsf{Col}$ no two strings of $L'$ with the IV input have one digest.

Take a winning pair with its group, from the boundary $h$ to the end $h_e$ of the history read on $L$.

- *Case A: the group opens no column.* `escapeInBadChallenges`, stated for any hash answers, any permutation answers and any lists $L \subseteq L'$ without a collision in $L'$, gives a boundary $h'$ and an end $h'_e$ of the history read on $L'$, with the same events as $h$ and $h_e$ up to the words, $h'_e$ reachable, and the challenges bad on $h'$.
- *Case B: the group opens columns, and the committed words at $h$ are complete on $L$.* A complete word has a leaf at every position, and by (b) $L'$ lists the same leaf there. An opening accepted through $L$ is accepted through $L'$ with the same rows. So the history read on $L'$ has the prefix $h_e$ with the same events, and with $h' = h$ and $h'_e = h_e$: $h'$ is doomed, $h'_e$ is not, and the group opens columns.

In both cases the end $h'_e$ is bad at the boundary $h'$ in the sense of 3.2, and $h'$ is reachable, a prefix of a reachable history being reachable (`reachable_of_prefix`).

- *The anchor call.* A group consists of challenges and openings; a prover scalar, a commitment or a proof of work ends it. If $h'$ ends with a proof of work of $g$ bits, the compiled verifier absorbs the nonce, squeezes once and requires the low $g$ bits of the first lane of the answer to be zero; let $u$ be that squeeze. Then the group's challenges are the answers of $u^{(1)}, u^{(2)}, \dots$. Otherwise let $u$ be the call of the group's first challenge, which carries the scalars still waiting; the challenges are the answers of $u^{(0)}, u^{(1)}, \dots$. A group with no challenge has no bad end: its bad probability is 0 or 1, and the density theorems bound it by $2^{-64}$.
- *The boundary is fixed at $u$.* By (d) the chain behind $u$ is unique and earlier. Its seed call holds the IV and the public input. The inputs of the chain, with the input of $u$, hold every prover scalar, both halves of every root and every nonce absorbed before the group, in order. The answers of the chain before $u$ hold every earlier challenge and proof-of-work outcome. Every root absorbed is named by a call of the chain or by $u$: by the call that carries both halves, or by the later of two calls that carry one half each. So by (c) the words under these roots, as $L'$ lists them, are the words as the hash inputs before $u$ list them. The rows of earlier openings are the leaves of these words at positions computed from earlier challenges. The verifier's program is deterministic given all this. So $h'$ is the result of running the program on data read off the log before $u$ and the input of $u$.
- *The reader at $u$.* It reconstructs $h'$ as above; if the reconstruction fails or $h'$ is not a reachable boundary it outputs 0. In the proof-of-work case it reads $y_0$ and outputs 0 unless the low $g$ bits of its first lane are zero. Then it runs the group: for each challenge the program asks, it reads the next state and takes its lanes 0 to 2; openings are answered from the words of $h'$. At the group's end it outputs 1 if the end is bad at $h'$. On uniform states the proof of work passes with probability $2^{-g}$, with $g \le 64$ on a reachable history, independently of the later states, and the challenges are uniform in $E$. So the measure is $2^{-\min(g,64)}$ times the probability of a bad end, at most $\delta_P$.
- *A win gives $W$.* The accepted run passed the proof of work, and the group's challenges are the answers of the continuations of $u$.

Lemma 4 gives the bound. The reading of the compiled verifier's proof-of-work step and of the duplex is mine, from leanVM's statement files; I did not read the proofs of the three Lean theorems.

### 4.7 Theorem I: the local bounds hold in the ideal model with advice

**Statement.** Let $\pi$ be uniform, let the first stage write $S$ bits, let the second stage make at most $T$ queries to $\pi^{\pm 1}$, and let the challenger of a game $G$ of section 3 draw $\rho$ after the first stage and check outputs of check cost at most $w$. Let $e = T + w \ge 8$, let $S, e \le 2^{250}$, and let the guest's bytecode be fixed before $\pi$. Then the second stage wins $G$ with probability at most $U_G(S, e)$. In ZT-P the Keccak-f inside doom is the fixed function.

**Proof.** In the two-oracle model the bounds are those of 4.6. By lemma S2 the bound without advice in the plain permutation model is that plus $e^2 \cdot 2^{-508}$. Every call of the four challengers is tainted, so by the consequence of lemma S1 the bit-fixing bound is that plus $\Pr[\mathrm{Bad}]$. The transfer of 4.1 doubles the sum and adds $2 \cdot 2^{-256}$. With $P_0 \le 6(S+512)e + 1$,

```math
4P_0(1 + 2^{-1000}) \cdot 2^{-256} + 2(2eP_0 + 7e^2) \cdot 2^{-512} + 2e \cdot 2^{-760} + 2 \cdot 2^{-256} \;\le\; \alpha_S(S, e),
```

using $4e + 14e^2 + 2 \le 16e^2$ for $e \ge 8$, the 2 covering the terms below $2^{-512}$. $\square$

**What it says.** A program that holds collisions, proofs or tables computed before the salt does not win the local games more often than these bounds, in the ideal family. So the hypothesis of section 5 is not false for a reason that has nothing to do with Keccak.

**Awareness in the ideal model (sketch).** The repository bounds awareness and the witness game together in the two-oracle model, with the list read off the adversary's queries, by $Q \cdot 2^{-128} + 9Q^2 \cdot 2^{-256}$ (`coreEvents_rom`). The same three steps carry it to the salted protocol with advice: $2(e \cdot 2^{-128} + 9e^2 \cdot 2^{-256}) + 2e^2 \cdot 2^{-508} + \alpha_S(S,e)$, the list being the payloads whose whole chains are in the second stage's queries. This needs three things I did not write out: the salted seeding as an instance of the Lean theorem's seeding family; the companion of the transfer theorem for games whose win reads the query log; and, for the public input of 1.5, the changed phase of 4.8. The earlier notes state it for the prefix design and their referee found it correct given these repairs. It is the reason awareness is a theorem in the ideal model and an assumption for the fixed Keccak.

### 4.8 The public-input phase with four words (sketch)

The three Lean theorems used in ZT-P are about leanVM's present verifier program. With the public input of 1.5 one phase of that program changes, and with it the certificate. What has to be proved again:

- the phase's specification: from a boundary where no candidate satisfies the earlier claims and the public lines, the challenge leads to a boundary where a candidate satisfies the earlier claims with the public claims appended, with probability at most $L_0 \cdot 3/|E|$, by lemma PI at each candidate;
- the certificate's bound for the group that contains this challenge, $L_0 \cdot 9/|E|$ in place of $L_0 \cdot 7/|E|$;
- the same phase in the repository's density proof for partial lists, where a reading with fewer listed columns has fewer candidates and the bound is taken over the candidates of the larger reading;
- completeness of the phase, for the honest prover.

Lemma PI is proved. The rest is a sketch: I did not write the phase's specification in leanVM's calculus. Everything else in the three theorems is untouched by the change.

## 5. The fixed Keccak: hypothesis and main theorem

### 5.1 Players and resources

A player is a program $B$ of leanVM's cost machine, run on $(\rho, \sigma(\rho))$.

- **Length.** $\ell(B)$ is the length in bits of $B$ under a fixed injective binary encoding of programs, in which every number of the program is written out: literals, tags, positions, function indices. The machine's `size` is not such a length; it counts a tag or an index as one whatever its value.
- **Budget.** $t$ bounds the price of the run.
- **Check cost.** For an output $o$ and a game $G$, $\mathrm{cost}_G(o)$ is the number of evaluations of $f$ in the game's check of $o$, counted as in 4.1. An output with cost above the cap $w$ loses.
- **Advantage.** $\mathrm{Adv}^G_B(t, w)$ is the probability over $\rho$ that $B$, run within $t$, gives an output of check cost at most $w$ that wins $G$.

### 5.2 The hypothesis, form L: on the local games

**Hypothesis $\mathrm{LI}(\tau)$, local ideality of the salted Keccak at $\tau$ steps per evaluation.** For every program $B$, every budget $t$, every cap $w$ and each of the four games,

```math
\mathrm{Adv}^G_B(t, w) \;\le\; U_G\big(\ell(B),\ \lfloor t/\tau \rfloor + w\big).
```

Every quantity is in the statement: the encoding behind $\ell$, the budget, the cap, the three densities, the constants of $U_G$, and the parameter $\tau \ge 1$.

**The three defects of the first hypothesis, and how each is removed.**

- *An existential constant.* The first version said "there are $\kappa$ and $c_K$ such that", which a large $\kappa$ makes true. Here there is no constant to choose: one statement for each $\tau$, and the theorem below holds for each $\tau$.
- *The challenger's calls.* The first version did not count them, and a player that writes a long list it never hashed beat the collision bound in the ideal family. Here the cap $w$ on the check cost of the output is in $e$.
- *The cost of an evaluation.* The first version used the price of leanVM's compiled Keccak-f, 335259 steps, which is an upper bound on one implementation, as if it were a lower bound for every program. Here $\tau$ is a stated parameter. $\mathrm{LI}(\tau)$ gets weaker as $\tau$ decreases. At $\tau = 1$ it says that $t$ steps buy at most $t$ attempts, which no program contradicts by computing Keccak-f cheaply. A larger $\tau$ is a claim that no program gets an attempt in fewer than $\tau$ steps; nothing here supports one.

**What the hypothesis asserts about Keccak.** That the fixed permutation is no better than a random one on these four games, for programs fixed before the salt. And, in ZT-P, that a program cannot use a relation between the Keccak-f evaluated inside doom and the Keccak-f that computes the challenges.

**It is a theorem in the ideal model with advice,** with queries in place of $\lfloor t/\tau \rfloor$: theorem I.

### 5.3 Theorem R: the reduction

**Taken as given:** G1 to G4 of section 2.1, and

- **G5, the extractor as a program.** The tree extractor as a program of the cost machine that computes $H_\sigma$ at the listed inputs, with its length $\ell_E$ in bits and its budget $t_E$ as a function of the list's length, the depth and the root statement's size. (Present: `treeExtractorRunningTime`.)

**Statement.** Let $A$ be a program, $t$ a budget, $d$ a depth, and $\lambda$, $b$ bounds on the length of the output's list and on the sizes of its inputs and of the root statement. Let $B$ be the program that runs $A$ on $(\rho, \sigma)$, runs the tree extractor on the output, and writes the records below. Then $\ell(B) \le \ell(A) + \ell_E + \ell_W$, $B$ runs within $t' = t + t_E + t_W$, its records have check cost at most a number $w = w(d, \lambda, b)$, and

```math
\Pr_\rho\big[\,\mathrm{RootAccepted}_\rho \,\wedge\, \text{a claim of the root not held} \,\wedge\, \text{no awareness break}\,\big] \;\le\; \sum_{G} \mathrm{Adv}^G_B(t', w),
```

where the event is about $A$'s output within $t$ and within the bounds $\lambda$, $b$, and the sum is over the four games. $\ell_W$ and $t_W$ are the length and the price of writing the records.

**The records.**

- For CR: the string $\rho \,\|\, \text{tag} \,\|\, \text{bytecode}$; $\sigma \,\|\, 0^{240} \,\|\, x$ for every listed $x$; at every decoded node the statement preimages under $\sigma$ of the node's statement and of the decoded statement, and their claim lists in the form $\sigma \,\|\, 0^{240} \,\|\, \cdot$; and for the DA root the preimages, in that form, of the derived claim and of every claim a node opens. $B$ computes $z_\sigma(R)$ with two evaluations.
- For ZT-P: the list, and each node's public input and proof.
- For ZT-B: each decoded node's child claims and hints.
- For ZT-M: each decoded node's DA root and matrix.

**Proof.** By lemma 2 an accepted root with a claim not held has one of the listed events at a node of the extracted tree. An unlisted input and an escape at a column query over an incomplete word are the awareness break, which the event excludes. A list collision, two different strings starting with $\sigma$ with one digest, and a zero digest of the derived claim are wins of CR on $B$'s list. A witness escape with no list collision is a win of ZT-P; with one it is a win of CR. A bad batching challenge is a win of ZT-B: the node is explained, so it has at most 16 children, and their claims have the bytecode's shape, the carried ones by the node relation and the fresh ones because the deferring verifier accepted them. A matrix that opens the derived claim with a row that is not a codeword is a win of ZT-M. A union bound gives the inequality. $\square$

**The check cost.** $w$ is twice the hash of the seed, the blocks of the list, and for each of at most $(16^{d+1}-1)/15$ nodes one run of the verifier, six digest candidates, one batching and one matrix. At depth 2 it is below $2^{31}$, most of it the matrices at about $2.2 \cdot 10^6$ calls each.

**The theorem has no hypothesis on Keccak.** It is conditional on the givens, which are most of the formal work (section 8).

### 5.4 Corollary L: the number, with the extractor in the budget

Under $\mathrm{LI}(\tau)$, with $S = \ell(A) + \ell_E + \ell_W$ and $e = \lfloor (t + t_E + t_W)/\tau \rfloor + w$,

```math
\Pr_\rho[\,\cdots\,] \;\le\; 2e\,\big(\delta_P + \delta_B + \delta_M\big) + 43\,e^2 \cdot 2^{-256} + 8\,e^2 \cdot 2^{-508} + 4\,\alpha_S(S, e) \;\le\; 2e\,\big(2^{-128} + 2^{-177}\big) + 43\,e^2 \cdot 2^{-256} + 8\,e^2 \cdot 2^{-508} + 4\,\alpha_S(S, e).
```

The hypothesis is stated with the three densities and the conclusion with their proved bounds, so leanVM's round-by-round analysis is used in the proof. The second inequality uses (Q) of 3.2.

**At depth 2, a list of $2^{20}$ inputs, $\tau = 1$.** The extractor's proved budget is about $2^{90.1}$ word operations, almost all of it leanVM's worst-case price of list decoding, $2^{82}$ a node at 273 nodes. So $e \approx 2^{90.1}$ for any $t \le 2^{89}$, and the bound is about $2^{-36.9}$. The other terms are $2^{-70.4}$ and, at $S = 2^{64}$ bits, $2^{-95.3}$. At depth 0 the bound is about $2^{-45}$. The proved budget has a floor of $2^{81}$ a node whatever the proof's size, so smaller proofs do not help.

### 5.5 Form T: the hypothesis on the adversary's own tree

**Hypothesis $\mathrm{TI}(\tau)$.** For every program $A$, budget $t$, depth $d$ and bounds $\lambda$, $b$: with $B$ the program of theorem R built from $A$, each of the four games is won by $B$'s records with probability at most $U_G\big(\ell(A) + \ell_E + \ell_W,\ \lfloor t/\tau \rfloor + w\big)$.

It is $\mathrm{LI}(\tau)$ for the programs of the form "$A$, then the extractor, then the writer", with the extractor's and the writer's steps not charged. Its statement contains the tree extractor. The theorem on the main branch has a hypothesis of this form.

**Corollary T.** Under $\mathrm{TI}(\tau)$ the bound of corollary L holds with $e = \lfloor t/\tau \rfloor + w$.

**At depth 2, a list of $2^{20}$ inputs, $\tau = 1$,** for an adversary of $t = 2^{64}$ steps: $e \approx 2^{64}$ and the bound is about $2^{-63}$. The other terms are $2^{-122.6}$ and, at $S = 2^{64}$, $2^{-121.4}$.

### 5.6 The two forms compared

| | Form L | Form T |
|---|---|---|
| The hypothesis is about | every program, on four games with no tree in them | the adversary followed by one named program, the extractor |
| Evaluations $e$ | $\lfloor (t + t_E + t_W)/\tau \rfloor + w$ | $\lfloor t/\tau \rfloor + w$ |
| Number at depth 2, $2^{20}$ inputs, $\tau = 1$ | $2^{-36.9}$ | $2^{-63}$ at $t = 2^{64}$ |
| A theorem in the ideal model with advice | yes, theorem I | yes, theorem I applied to $B$ |
| The ideal number at $T = 2^{64}$ queries | $2^{-63}$ | $2^{-63}$ |

**Why both are theorems in the ideal model with the same number.** The model counts permutation calls and not steps. The extractor's list decoding makes no call. Its calls are the hashes of the listed inputs and of the statements, below $2^{23}$ for a list of $2^{20}$ inputs. So the composed player $B$ makes $T$ plus fewer than $2^{23}$ queries, and theorem I bounds its wins at $e = T + 2^{23} + w$, whichever form is read. The two forms differ only for the fixed Keccak, where the measure is steps and a step of list decoding cannot be told from a step of hashing.

**What each asserts about Keccak that the other does not.**

- *Form L* asserts the bound for every program of $2^{90}$ steps, among them programs that spend all their steps evaluating Keccak-f. Such a program makes about $2^{90}/c$ attempts at $c$ steps each. If the density $2^{-128}$ is attained by some proof, which I did not check, it wins ZT-P with probability about $2^{-38}/c$, and then at this budget the number $2^{-36.9}$ is not loose for the hypothesis. It is loose for the reduction, whose program does not spend its steps that way. Form L says nothing about the extractor.
- *Form T* asserts nothing about programs of $2^{90}$ steps. It asserts, of one program of that running time, that its steps do not help: that the extractor, which reads Keccak's values on the listed inputs and decodes for $2^{82}$ steps a node, does not turn the output of a $2^{64}$-step adversary into a bad challenge that $2^{64}$ steps could not have found. This is not implied by form L at any budget below $t + t_E$, and form L at budget $t + t_E$ gives the event only the weaker number.
- Neither implies the other at the parameters stated.

### 5.7 A third form: the adversary reports its tree

**A cost measure that separates hashing from other work does not give a third form.** A program can compute Keccak-f with steps of any kind, so a hypothesis that discounts steps "other than hashing" for every program is false, and one that discounts them only for the extractor is form T in other words.

**What does work is to move the extractor out of the reduction.** Let the adversary output, next to its root statement, proof, list and DA root, a *report*: a list of at most $(16^{d+1}-1)/15$ node records, each a statement, a proof and a decoded statement and witness. Say that *tree awareness* is broken when some node of the tree extracted from the output is missing from the report.

**Theorem R′ (proved here from G1 to G4).** Let $B'$ be the program that runs $A$ and writes the records of theorem R from the reported nodes. Then $\ell(B') \le \ell(A) + \ell_W$, $B'$ runs within $t + t_W$, and

```math
\Pr_\rho\big[\,\mathrm{RootAccepted}_\rho \,\wedge\, \text{a claim not held} \,\wedge\, \text{no awareness break} \,\wedge\, \text{no tree-awareness break}\,\big] \;\le\; \sum_{G} \mathrm{Adv}^G_{B'}(t + t_W, w).
```

*Proof.* As for theorem R. The node of the extracted tree at which lemma 2 gives an event is in the report, so its record is among those $B'$ writes. $\square$

**Corollary.** Under $\mathrm{LI}(\tau)$ the bound of corollary L holds with $S = \ell(A) + \ell_W$ and $e = \lfloor (t + t_W)/\tau \rfloor + w$: about $2^{-63}$ at $t = 2^{64}$ and $\tau = 1$.

**What it costs.** The hypothesis on Keccak is form L, free of the extractor, and the budget does not pay for list decoding. The price is in the event. Tree awareness is a second knowledge clause: the adversary knows the witnesses of the proofs in its tree and writes them down, where awareness says that it knows its hash inputs. Like awareness it cannot be refuted by an experiment, since any adversary can break it on purpose. On a given output it can be checked only by running the extractor. An adversary that proves a false statement and misreports its tree is outside this bound and inside that of corollary L. The argument for it is the one for awareness: an adversary that built a tree of proofs holds the witnesses it built them from. Whether this clause is acceptable is a decision about the statement and not a mathematical question.

## 6. What is assumed that the salt does not touch

- **Awareness.** The adversary lists the Keccak-256 inputs behind its proofs, in the sense of the present awareness game at the salted functions: no accepted opening through an unlisted input, and no escape at a column query over a word the list holds in part. It is a knowledge assumption on provers. No experiment refutes it. One list serves the whole tree. The theorem's event excludes its breaks, so their probability adds to the bound. In the ideal model it is a theorem when the list is the query log; for the fixed Keccak it is assumed.
- **The Keccak-f inside doom.** leanVM's doom evaluates Keccak-f, in two segments of twelve rounds, on rows of the committed words. The same permutation computes the challenges. The ideal-model proof of ZT-P pairs a uniform permutation for the challenges with the real Keccak-f inside doom, so it says nothing about a relation between the two. The hypothesis for the fixed Keccak asserts that no program can use one. The salt neither adds to this assumption nor removes it. It is the assumption the theorem on the main branch already makes, and the repository's split-permutation results are its evidence.
- **The salted guest's soundness (G1).** The guest's theorem is proved today for one pinned bytecode, by generated kernel checks and per-function proofs. The salted guest is another bytecode. Its theorem is taken as given here and is the largest part of the formal work.
- **Signature verification at the unsalted Keccak.** The conclusion of the theorem is that a signature verifies. What a verifying signature means is the security of the signature schemes with Keccak as their hash, where advice is not addressed by this design.
- **The salt.** Uniform, and independent of the adversary's program. If the adversary chooses among $n$ candidate salts, every bound is multiplied by $n$. If it chooses the salt, the theorem says nothing.
- **The rate $\tau$.** At $\tau = 1$ nothing is assumed. Any larger value is an assumption on the cost machine.
- **Binding of leanDA's commitment for what "held" means.** "Held" gives a matrix of codewords under the DA root. That the root has no second matrix is collision resistance of $H_\sigma$ on the strings of a DA tree, the game CR. It is not part of the theorem's event, as now.
- **Not claimed, as now:** completeness; agreement of the Lean model with deployed code, and for a salted model there is no deployed code to agree with; claims below depth $d$.

## 7. Status

"Refereed" means checked by one of the two referee reports this note replaces. "Proved here" means that the proof is in this note and can be checked against the definitions.

| Result | Where | Status |
|---|---|---|
| The transfer to preset edges | 4.1 | From a paper: [NUB18, Theorem 1, p. 9], statement checked against the paper by both referees and by me |
| Lemma S1 with the root set $I_\rho$ | 4.2 | Proved here and refereed |
| Lemma S1 with the second root set $J_\sigma$, and event 2 | 4.2 | Proved here; the second referee checked the root set, not event 2 |
| The simulation without advice, with the recomputed seed chain | 4.2 | Proved here and not refereed |
| Lemma S2 | 4.3 | Taken from a Lean theorem (`keccak256_transfer2`); the instance for the salted games is not written |
| $\mathsf{Col}$ and facts (a) to (d) | 4.4 | Proved here; refereed for the other design, with the repair applied |
| Lemma 4 for readers | 4.5 | Proved here; the restatement the first referee asked for, not refereed in this form |
| CR in the two-oracle model | 4.6 | Proved here and refereed |
| ZT-M in the two-oracle model | 4.6 | Proved here and refereed |
| ZT-B in the two-oracle model | 4.6 | Proved here; refereed, correct for hints of $n_B$ rounds ([spec-referee.md](spec-referee.md)); uses `parseChild_childCells` and the degrees behind `batchε_eq_pow` |
| ZT-P in the two-oracle model | 4.6 | Proved here and not refereed, from `escapeInBadChallenges`, `badChallengesDensity`, `leanVmCert_bound`, `reachable_of_prefix`; their proofs not read |
| $\delta_P \le 2^{-127}$ | 3.2 | From the two Lean theorems, for the present verifier program |
| $\delta_P \le 2^{-128}$ | 3.2 | From the row above and (Q), which is argued here from the program's text; `mustOpen_queryFrag` is the Lean lemma for query groups, and for the other groups there is no Lean statement |
| Theorem I | 4.7 | Proved here from the rows above |
| Awareness and the witness game with the list read off the log, with advice | 4.7 | Sketch, from `coreEvents_rom` and the earlier notes |
| Lemma PI | 1.5 | Proved here |
| The public-input phase with four words: specification, certificate bound, density, completeness | 4.8 | Sketch |
| G1 to G5 | 2.1, 5.3 | Taken as given; each is a Lean theorem for the present system (`compiledGuestKnowledgeSoundness`, `singleProofCore`, `children_sound`, `StatementDigestBinds`, `treeExtractorRunningTime`) |
| Lemma 1, the seed | 2.2 | Proved here from G1, G2, G4 |
| Lemma 2, the tree | 2.2 | Proved here from G1 to G4, following the Lean proof of `applicationSoundness` |
| The bound of SEED, for the hint variant | 2.3 | Proved on paper in the last referee report, restated here, not refereed |
| Theorem R and corollary L | 5.3, 5.4 | Proved here from lemma 2 and the givens; the union bound was refereed for the other design |
| Corollary T | 5.5 | Proved here |
| Theorem R′ | 5.7 | Proved here and not refereed |
| The prices of the options not taken | 1.4 | Counts from the earlier notes, confirmed there as counts, not derived again |
| That no stored program wins against the design | 1.8 | A consequence of theorem I in the ideal model; for the fixed Keccak it is the hypothesis |
| The sizes of section 8 | 8 | Line counts of files; how much of a proof survives a changed function is not known |

## 8. A plan for the formalization

Each step is a theorem that stands by itself. The routes are those of salted-formal.md: a salted model with the guest's correctness as a hypothesis first, the fork of leanVM's formalization last.

**What salting costs, layer by layer.** leanVM's algorithms take the permutation as a parameter, and its proofs have a second form with the hash as a parameter beside the permutation. Design S is the present verifier at the hash $H^*$ with the IV given. So the interactive analysis, the certificate and its bound, the random-oracle theorem and the extractor are reused by instantiation, as long as the public input stays two words. Three things do not carry over: the guest's theorem, which is about one pinned bytecode; the step from random oracles to a permutation with advice, which leanVM's model does not have; and everything the node relation says, because it names the deployed Keccak.

**Stage 1: the hint variant, in this repository, with no change to leanVM's formalization.**

1. *Definitions.* $H_s$, the three sponges, $D_s$, the salted node relation, the outer verifier, and the five games of the hint variant as predicates. About 300 lines mirroring the guest's statement file and 730 mirroring this repository's tree, games and statement files.
2. *One proof at any answers.* `singleProofCore` for hash answers and permutation answers as parameters and a given IV. Its lemmas are already stated for an arbitrary hash; one step uses the lengths of the IV input, a leaf and a node.
3. *The tree over a hypothesis on the guest.* Lemma 2 of the hint variant, with G1 as a hypothesis for a guest and a decoder that are parameters. The present proofs, 436 and 313 lines, repeated against the new definitions.
4. *The reduction.* Theorem R: the records and the union bound. It needs a bit length for programs of the cost machine, which is new.
5. *The local bounds in the two-oracle model.* The four bounds of 4.6 and SEED. They reuse `escapeInBadChallenges`, `badChallengesDensity`, the batching's parse lemma, leanDA's count, and the union-bound engine of the repository's random-oracle proofs. The fact (Q) is proved here, from the per-fragment structure the density proof already has.
6. *The plain permutation model.* The instance of `keccak256_transfer2` for the salted games.
7. *Preset edges.* Lemma S1 against leanVM's lazy permutation started from a preset list. The sampler accepts a starting list; nothing above it does, so this is a direct proof, new in this code base. The Lean theorem is then the bit-fixing statement, and the step to $S$ bits of advice stays one cited theorem.

After stage 1 everything is a Lean theorem except the transfer of 4.1 and the hypothesis on the guest.

**Stage 2: the seed in the public input, in the fork of leanVM's formalization.**

8. *The verifier with four public words.* The public input type, the seed input, the public-input phase with lemma PI, its specification, the certificate's bound, completeness of the phase, and the same phase in this repository's density proof. The files of leanVM's formalization that name the phase or the two public words, outside the guest, are 24 files of about 11,000 lines; this counts files touched and not lines rewritten.
9. *The tree again.* Lemma 1 replaces the seed-link case; SEED is dropped.

**Stage 3: the guest.**

10. *The salted guest.* Written in leanVM's guest language, compiled, its data and kernel checks regenerated by the existing tools, and its per-function proofs redone for the functions of 1.6. By the line counts of the earlier notes over the proof families: the Merkle family (783 lines), the query and path-walk part of the opening family (about 10,500 of 13,291), the cell and level part of the DA family (about 1,800 of 9,734), the claim-list part of the digest family (about 10,200 of 11,093) and the batching part of the main family (about 4,400 of 18,310) are proved again; the callers change at call sites. The public input adds the entry, the seed call of the child verifier and the public-input claim of the table code: the per-function proof files that name these are 10 files of about 2,600 lines, in families of 18,310, 13,735 and 38,040 lines, and the guest's files outside those families that name the public input are 10 files of about 3,300 lines. So about 28,000 lines for the keyed hashes and a few thousand more for the public input, against about 234,000 for the whole guest. How much of a proof survives a changed function body is not known; the proofs refer to numbered cells of the function's code.
11. *The extractor program for $H_\sigma$* and its running time, about 2,100 lines today, redone or left as G5.

**The order of value.** Steps 1 to 4 give the reduction as a Lean theorem with one hypothesis on a guest. Steps 5 to 7 make the ideal-model evidence Lean theorems up to one cited paper. Step 8 is the only step that touches the verifier program. Step 10 is the largest and can only start when leanVM's team has a salted guest.

## Sources

Page numbers are the printed pages of the ePrint PDFs, which I downloaded and read at the cited places.

- [NUB18] *Non-Uniform Bounds in the Random-Permutation, Ideal-Cipher, and Generic-Group Models.* [ePrint 2018/226](https://eprint.iacr.org/2018/226). The models and Definitions 1 and 2, pp. 7–8; the combined query complexity and Theorem 1, p. 9; Theorem 5, p. 16, with its proof on pp. 16–17.
- [RON18] *Random Oracles and Non-Uniformity.* [ePrint 2017/937](https://eprint.iacr.org/2017/937). Section 6.1 and Theorem 17 with its proof, p. 30.
- [ZT26] *Plonk Without Random Oracles.* [ePrint 2026/200](https://eprint.iacr.org/2026/200). Definition 11 and Remarks 4 and 5, p. 11.
- Notes of this repository that this note replaces: [salted-design.md](salted-design.md), [salted-referee.md](salted-referee.md), [salted-formal.md](salted-formal.md), [salted-prefix.md](salted-prefix.md), [prefix-referee.md](prefix-referee.md). Notes it relies on: [advice.md](advice.md) for the colliding DA cells, [collision-finder.md](collision-finder.md) for the programs of 1.8.

**Read in the sources of leanVM's formalization and of this repository,** as statements and definitions: Keccak-256, the duplex and the seed input; the public input, its two memory words and the public-input phase; the compiled verifier's proof-of-work step; the events of a history, boundaries and the escape probability of a group; the guest's statement file with the node relation; the batching program, `BatchBad`, the round gap and the parse lemma; leanDA's padding and membership challenge; `keccak256_transfer2`; the extractor's budget; this repository's events, games, tree, bad challenges and end statement. In the guest's source: the entry, the child verifier's seed call, the public-input claim, the Merkle walk, the DA functions and the batching.

**Not checked.** The proofs of the Lean theorems named, of which I read statements. The line counts below the level of a family, which are from the earlier notes, except those of the public input, which are mine. The count of cell collisions in advice.md. Whether the two label digests are different from zero, which one evaluation each settles.

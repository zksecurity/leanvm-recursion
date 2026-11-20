# How the seed reaches a node, and what each channel costs in Lean

Research note, 2026-11-20. It answers four questions about the salted design of [salted-spec.md](salted-spec.md) after the finding of [seed-link.md](seed-link.md). It reads this repository at revision `7583732` and leanVM's formalization at `8d96fc4`. Nothing here is checked by Lean, no Lean was run, and no Lean code was changed. The last section says what I read, what I infer and what I did not check.

## Answers in short

1. **The public input is the right channel, and the stored prefix is not the only program, but it is the only one of its kind.** With the seed in the public input every hash check of the design has both sides under the published seed, and every string or sponge the protocol hashes starts in the root set of the salt or of the seed; I found no remaining place. The Lean results on preset edges (`saltedPresetTheorems`) cover the collision, batching and membership games as they stand, and the proof game after it is restated at the changed verifier, with one lemma about the seed call to prove again. In the hint variant the seed-link check is the only place with a side under a seed of the adversary's choice. Two programs use it: the stored prefix, which needs the two preimages to have different numbers of blocks, and a table of digests, which wins with probability about $e\,T \cdot 2^{-256}$ for $T$ stored targets. The records that the reduction writes always have equal lengths, so the stored prefix refutes the hypothesis as stated and not the tree's event.
2. **Other channels.** A second public digest in memory words 2 and 3, claimed with the same challenge as the first, binds the seed with the error the present phase has and needs no new mathematics. The verifier's own IV written into memory is the same protocol with a program that depends on a hash answer. The third limbs of the two public words hold 128 bits, which is not enough. The seed as a constant of the bytecode needs no change of the verifier and makes the bytecode depend on the salt. No change of the statement digest (seed at both ends, length prefix, keyed first block) does more than one condition in the game does: both statements have the bytecode's shape. With that condition the hint variant has a proof from preset edges (lemma SL below) and keeps the term $(12(S+512)+2)\,e^2 \cdot 2^{-256}$.
3. **The cost in Lean.** The change can be made as added definitions in new modules, with the present verifier untouched; then leanVM's guest proof and everything else that uses the present verifier is not rebuilt. It cannot be made by redefining the present definitions through general ones without a rebuild of almost everything: the file that holds the public input's type is imported, directly or not, by 3,717 of the 3,915 modules. The present guest's theorem is about a bytecode that runs the present child verifier, so the present verifier has to stay as a definition in any case. New work in leanVM's terms: the phase's specification for the second pair of words, one numeric clause, and the assembly of the certificate for the new program. In this repository: the files that follow the front of the verifier's program (33 files name it), the type of the public input in the statements, and the removal of the seed-link game.
4. **Recommendation.** The second public digest in words 2 and 3 with the present challenge, the seed absorbed in the seed call. The main theorem's hypothesis has four games (collision, a proof's challenge groups, batching, membership) and its bound loses the seed-link term and one advice term. Before that, as a step of a few lines in this repository alone, add the shape condition to the seed-link game, so that the theorem that exists today has a hypothesis the stored prefix does not refute. The plan is in section 4.

## 0. Notation

As in [salted-spec.md](salted-spec.md): $f$ is Keccak-f[1600], $K$ is Keccak-256 with blocks of 136 bytes, $\mathrm{cap}(s)$ is lanes 17 to 24 of a state, $\rho$ is the salt, $\sigma = K(\rho \,\|\, \text{tag} \,\|\, \text{bytecode})$ the seed, $H_s(x) = K(s \,\|\, 0^{240} \,\|\, x)$, $D_s(\text{stmt}) = K(s \,\|\, d_1 \,\|\, d_2 \,\|\, d_{\mathrm{DA}} \,\|\, \text{cells})$. $I_\rho$ and $J_\sigma$ are the states with $\rho$, respectively $\sigma$, in lanes 0 to 3 and zero capacity. $S$ is the advice in bits, $e$ the evaluations of $f$ by the adversary and the check, $P_0 = 6(S+512)e$ the number of preset edges after which the transfer theorem applies, $N = 2^{1600}$.

The *hint variant* is the one in Lean today: a node's execution reads its seed as a hint and the decoder outputs it (`SaltedGuest.KnowledgeSound`, `ExplainsUnderSeed` in `RecursionStatement/Salted/Node.lean`). The *public-input variant* is the specification's: the seed is in memory words that the node's own proof binds.

## 1. Where the design hashes

### 1.1 The places, one by one

For each place: what is hashed, who fixes the value it is hashed under, and whether a chain of preset edges can enter it. "Rooted" means that the first call of the chain is in $I_\rho \cup J_\sigma$ and every later call keeps the capacity of the answer before it, which is the condition of lemma S1.

| Place | Under | Hint variant | Public-input variant |
|---|---|---|---|
| The seed's derivation $K(\rho \,\Vert\, \text{tag} \,\Vert\, \text{bytecode})$ | $\rho$, drawn after the list | Rooted in $I_\rho$. No party compares it with a string of the adversary, except the collision game, whose other strings start with $\sigma$. | The same. |
| Keyed hashes of the guest: Merkle leaves and nodes, DA cells and nodes, claim lists, DA claim | the node's seed | Under the decoded seed, which the adversary chooses. Harmless only if the node's seed is $\sigma$, which rests on the seed-link check. | Under words 2 and 3 of the execution, which are $\sigma$. Rooted in $J_\sigma$. |
| The seed call of a child's transcript | the parent's seed as IV | As above. | $f(\sigma \,\Vert\, p_0 \,\Vert\, \sigma \,\Vert\, 0)$, in $J_\sigma$. |
| The seed call of the batching, $f(s \,\Vert\, \lambda_B \,\Vert\, 0)$ | the node's seed | As above. | In $J_\sigma$. |
| The membership seed call, $f(s \,\Vert\, R \,\Vert\, \lambda_M \,\Vert\, 0)$ | the outer verifier's seed; in a node the challenge is a hint | The outer verifier's call is in $J_\sigma$. A node's challenge is bound to it by the equality of two DA-claim digests. | The same, and both digests are under $H_\sigma$. |
| The statement digest, checked by the node against its public input | the node's seed | **The one check with two seeds**: $D_{s'}(\text{stmt}') = D_\sigma(\text{stmt})$ with $s'$ the decoded seed. | $D_\sigma(\text{stmt}') = D_\sigma(\text{stmt})$: one seed, strings of one length. |
| A child's statement digest, computed by the parent as the child's public input | the parent's seed | Under the parent's decoded seed. | Under $\sigma$. |
| The two claim-list digests inside a statement | the node's seed | Under the decoded seed. | Under $H_\sigma$. |
| The DA digest passed from a child to its parent | none: 32 bytes copied, compared for equality | It is $H_s$ of a claim at the node that opens the matrix. | $H_\sigma$ at that node, $H_\sigma$ at the outer verifier. |
| The zero digest as "no DA claim" | none: a constant | A constant compared with outputs of $H_s$. | Charged to the collision game, which counts a zero digest (`WinsCollision`). |
| The digests of the two labels, $\lambda_B$ and $\lambda_M$ | unsalted | Constants; they sit in lanes 4 to 11 of a call that has the seed in lanes 0 to 3. | The same. |
| Signature verification and the `KECCAK` instruction | unsalted | No check links them to a salted value; the theorem's conclusion is that a signature verifies. | The same. |
| The outer verifier | $\sigma$, which it computes | Every hash under $\sigma$. | The same. |

### 1.2 The public-input variant has no remaining place

**Claim.** In the public-input variant, every Keccak-256 input that the outer verifier, a node of the extracted tree or a game's check hashes starts with $\rho$ or with $\sigma$, every direct call of $f$ is in $J_\sigma$ or keeps the capacity of an earlier direct answer, and every equality of digests that the tree statement uses compares two strings that start with $\sigma$, or a string with the zero digest.

**Reason.** A node is reached from the root through explained nodes, and an explained node's seed is words 2 and 3 of an execution that is valid for a public input whose second half is $\sigma$ (lemma 1 of the specification). So no node hashes under another value, and the list above has no entry left with two seeds. The splice of [seed-link.md](seed-link.md) is a string that does not start with $\sigma$ and whose chain enters $J_\sigma$ at a later call. In this variant no party hashes such a string: the guest hashes only what it builds from its seed words, and the checks hash only strings that the records name under $\sigma$.

**Two things that are under $\sigma$ on both sides and still need an argument.** Both are covered by Lean results that exist.

- *A hash and a sponge on one chain.* A transcript's seed call is also the first call of Keccak-256 on a string that starts with the same twelve lanes. The later calls differ in kind (a duplex call overwrites lanes 0 to 15 and keeps lanes 16 to 24, a hash call adds a block into lanes 0 to 16). The step from one permutation to two random functions handles this, at the price $e^2 \cdot 2^{-508}$; in Lean it is leanVM's `keccak256_transfer2`, instantiated for the salted checks in `Recursion/Salted/Ideal/Transfer.lean` (`duplexVm_collisionCheck` and its three companions).
- *A statement preimage that is also a keyed-hash input.* A statement with three zero digests and zero first cells has the preimage $\sigma \,\|\, 0^{240} \,\|\, \cdot$. It is one string, not two. It needs a claim list whose keyed digest is zero, which the collision game counts.

**The role of the second half in the seed call.** With the seed call $f(\sigma \,\|\, p_0 \,\|\, \sigma \,\|\, 0)$ the three seed calls of the design differ in lanes 8 to 11 ($\sigma$, zero, $\lambda_M$) unless $\sigma \in \{0, \lambda_M\}$. With the present call $f(\sigma \,\|\, p_0 \,\|\, 0)$ a transcript starts at the batching's seed call when $p_0 = \lambda_B$. The proofs do not need the separation (a call has one role by its chain), so this is a margin and not a requirement.

### 1.3 What the Lean results on preset edges cover

`saltedPresetTheorems` (`Recursion/IdealTheorems.lean`) pins three statements of `RecursionStatement/Salted/Preset.lean`: lemma S1 for the checks of four games (`PresetEdgesSimulated`), the four bounds (`SaltedLocalGamesPreset`), and the comparison with the hypothesis's bounds (`PresetBoundsWithinHypothesis`). The seed-link check is not among the four.

- **Collision, batching, membership.** Their records, checks and bounds do not change in the public-input variant. The statements cover them as they are.
- **A proof's challenge groups.** The statement names leanVM's present verifier and a public input of one digest (`WinsProof`, `proofCheck`, through `programOf` and `seedOf` in `RecursionStatement/Events.lean`). In the public-input variant the game is about the changed verifier and a public input of two digests, so the statement has to be restated. Of its proof, the part about preset edges is generic in the verifier's program: `seedP_runProof` (`Recursion/Salted/Preset/Discipline.lean`) is stated for any `VerifierProgram Bool`, and `seedP_verifyKeyed` uses of the seeding only that the seed call's input is in the seed's root set (`inRoot_seedInput`). One lemma of that form for the new seed input is new. The bound without advice (`saltedProofRpm`) rests on the densities of the verifier's program and has to be proved for the new one (section 3).
- **What is not in Lean in either variant.** The transfer from preset edges to advice, which is the published theorem.

### 1.4 The hint variant: which programs use the seed-link check

The check is $K(M_1) = K(M_2)$, with $M_1$ a statement preimage under $\sigma$ and $M_2$ one under $s' \ne \sigma$. The chain of $M_1$ is rooted in $J_\sigma$. The chain of $M_2$ starts at a state the adversary fixes before the salt.

**Program 1, the stored prefix** ([seed-link.md](seed-link.md)). Resources: about $7 \cdot 10^3$ bits, twelve preset edges, about 50 evaluations. Success probability: 1 up to $2^{-252}$, for every permutation for which the prefix exists. It needs $M_2$ to have more blocks than $M_1$: after $j$ blocks the chain of $M_2$ is at a stored state of capacity zero, its block $j+1$ produces the first call of $M_1$, and the remaining blocks are those of $M_1$. So $M_2$ has $j$ blocks more than $M_1$.

**Program 2, a table of digests.** Before the salt, store $T$ pairs of a statement under some seed and its digest, with the statements of the bytecode's shape and with the claim one wants to forge. After the salt, try statements under $\sigma$ until one has a stored digest. Resources: about $T$ digests of storage, $e$ evaluations. Success probability: about $e\,T \cdot 2^{-256}$. This one produces a node of the tree: the two statements have one shape.

**What a preset list can provide besides a state of capacity zero.** I went through the kinds of state.

- *An answer of capacity zero.* It lets a chain enter a root set at a later call: $J_\sigma$ (program 1), or $I_\rho$, which gives a string that does not start with $\rho$ and has the digest $\sigma$. The second is of no use in the seed-link game, which needs a string under $\sigma$ with that digest.
- *An answer with chosen lanes 0 to 3.* A stored chain can end at a digest fixed in advance. Then a string under $\sigma$ has to hit that digest: program 2 with one target.
- *An input with the capacity of a fresh answer.* The capacity is not known before the salt; probability $2^{-512}$ per pair.
- *Preset edges that keep a capacity, or that form collisions under a stored seed.* They make many statements under $s'$ with one digest, or a prefix of any length. They change which statement is forged and not the probability of the link.

So in the hint variant the stored prefix is the only program I found that wins with probability near 1, and it is excluded by one condition on lengths.

**The tree never produces the stored prefix's record.** The reduction's seed-link record at a node is the node's statement, the decoded seed and the decoded statement (`nodeSeedLinks`, `RecursionStatement/Salted/Statement.lean`). Where the record is used (`node_soundAt`, `Recursion/Salted/Node.lean`), the node's statement has the bytecode's shape by the hypothesis `hs`, and the decoded statement has it because the decoding satisfies the salted node relation under the decoded seed and the batched deferred claim has the shape under any seed (`saltedBatched_shape`, `Recursion/Salted/Batch.lean`, stated for every `seed`). The cells of a deferred claim are its point and its value (`DeferredClaim.cells` in leanVM's `Statement/LeanVmGuestBatching.lean`), so two statements of one shape have preimages of one length. The game `WinsSeedLink` does not ask for the shape. That is why its clause in the hypothesis is refuted while the event it is used for is not reached by the refuting program.

### 1.5 Lemma SL: the seed-link game with equal lengths

**The game SL.** Output pairs $(x, x')$ of byte strings of equal length, with $x$ starting with $\sigma$ and $x'$ not. Win if $K(x) = K(x')$ for some pair.

**Statement.** In the setting of lemma S1 of the specification (a consistent list of at most $P_0$ preset edges, $\pi$ uniform among the permutations that contain it, at most $e$ queries in all by the adversary and the challenger, $P_0 + e \le N/2$),

```math
\Pr[\text{win}] \;\le\; \big(eP_0 + \tfrac{3}{4}e^2\big)\,(1 + 2^{-1000}) \cdot 2^{-256} \;+\; 2e\,(P_0 + e) \cdot 2^{-512} \;+\; \Pr[\mathrm{Bad}],
```

with $\Pr[\mathrm{Bad}]$ the bound of lemma S1.

**Proof.** The comparison of lemma S1 between the real and the isolated experiment holds for any queries of the adversary and the challenger: its proof classifies each query by taint and does not use that the challenger's queries are tainted. (That is used only in the consequence drawn from it, the simulation by an adversary without advice, which does not apply here.) So it is enough to bound the win in the isolated experiment off Bad. There, tainted forward queries are answered by a fresh permutation $\pi''$, all others by $\pi'$, which contains the list; $Y_T$ is the set of answers to tainted queries and $Y_U$ the set of outputs of the edges of $\pi'$ revealed so far, the preset ones included; no input is in both classes.

Take a winning pair. Both strings have the same number $n$ of blocks. Write $a_1, \dots, a_n$ for the inputs of $f$ in the hash of $x$ and $b_i$ for the answer at $a_i$, so $a_1$ is the first block in the zero state and $a_{i+1}$ is $b_i$ with block $i+1$ added into lanes 0 to 16. Write $a'_i$, $b'_i$ for $x'$. The digests are lanes 0 to 3 of $b_n$ and $b'_n$.

- *Every $a_i$ is tainted.* $a_1 \in J_\sigma$, and $a_{i+1}$ has the capacity of $b_i$. If the adversary queried $a_{i+1}$ before $b_i$ existed, a fresh tainted answer takes the capacity of an untainted input, which is event 4 of Bad.
- *Let $j$ be the least index with $a'_j$ tainted,* and $j = n+1$ if there is none. For $i \ge j$ every $a'_i$ is tainted, by the same argument.
- *Case U, $j = n+1$.* Then $b'_n \in Y_U$ and $b_n \in Y_T$ agree in lanes 0 to 3. For each pair of an element of $Y_T$ and one of $Y_U$, the one sampled later is uniform over at least $N - P_0 - e$ states, of which $2^{1344}$ have given lanes 0 to 3. There are at most $eP_0 + e^2/4$ pairs. Probability at most $(eP_0 + e^2/4)(1 + 2^{-1000}) \cdot 2^{-256}$.
- *Case T1, $j \le n$ and $a'_n \ne a_n$.* Two different tainted queries have answers that agree in lanes 0 to 3. Probability at most $\tfrac{1}{2}e^2 (1 + 2^{-1000}) \cdot 2^{-256}$.
- *Case T2, $j \le n$ and $a'_n = a_n$.* Let $k$ be the least index in $[j, n]$ with $a'_k = a_k$.
  - If $k > j$: $a'_{k-1} \ne a_{k-1}$ are both tainted, so $b'_{k-1} \ne b_{k-1}$ are two tainted answers, and $a'_k = a_k$ gives them one capacity. This is event 2 of Bad.
  - If $k = j \ge 2$: $a'_{j-1}$ is untainted, so $b'_{j-1} \in Y_U$, and it has the capacity of $b_{j-1} \in Y_T$. For each pair the one sampled later is uniform over at least $N - P_0 - e$ states, of which $2^{1088}$ have a given capacity; at most $e(P_0 + e)$ pairs. Probability at most $2e(P_0+e) \cdot 2^{-512}$.
  - If $k = j = 1$: the first blocks are equal. Both strings have at least 32 bytes, so $x'$ starts with $\sigma$, which the game excludes.

The sum is the bound. $\square$

**Where equal lengths are used.** Only in case T2: the two last calls have the same index, so the first index at which the chains agree is the same on both, and index 1 on the chain of $x$ can only meet index 1 on the chain of $x'$. With $n' > n$ blocks the chains agree with a shift of $n' - n$, index 1 of $x$ meets index $n' - n + 1$ of $x'$, and the condition there is that $b'_{n'-n}$ has capacity zero. A preset edge provides that. This is program 1.

**The bound against advice.** The transfer of the specification (section 4.1) doubles the bound and adds $2 \cdot 2^{-256}$. With $P_0 \le 6(S+512)e + 1$, $e \ge 8$ and $S \le 2^{249}$ the result is at most $(12(S+512)+2)\,e^2 \cdot 2^{-256} + \alpha_S(S,e)$, which is `seedLinkBound` as it stands in `RecursionStatement/Salted/Statement.lean`: $2eP_0 + \tfrac{3}{2}e^2 \le 12(S+512)e^2 + \tfrac{7}{4}e^2$, and the remaining $\tfrac{1}{4}e^2 \cdot 2^{-256}$ covers $4e(P_0+e) \cdot 2^{-512}$.

**Status.** Proved here, on paper, not refereed and not in Lean. The specification's proof of the bound of SEED (section 2.3) is this argument without case T2; for strings of any length that case is the stored prefix.

**The term is the transfer's.** The main part, $eP_0 \cdot 2^{-256}$, is program 2 in the model with preset edges, where $P_0$ targets cost nothing. Against $S$ bits of advice the best program I know stores about $S/2^{8}$ digests and wins with about $S\,e \cdot 2^{-264}$. The proved term is larger by a factor of about $e$, because the transfer needs $P_0$ proportional to $S\,e$. Whether a term linear in $S\,e$ can be proved is open, as the specification says.

## 2. The channels

### 2.1 The candidates

| | Channel | Protocol change | Theorem | Change of leanVM's verifier |
|---|---|---|---|---|
| A | A public input of four words, one claim per limb at $(r, r^2, 0, \dots)$ (the specification, 1.5) | Public input of two digests; seed call of twelve lanes; the phase's claim | Four games, no seed-link term | The public-input phase: its point and its values; error $3/\lvert E\rvert$ per candidate |
| A′ | **A second public digest in words 2 and 3, claimed with the same challenge**: for each limb, a second claim at $(r, 1, 0, \dots)$ | As A, with six claims in place of three | As A | The public-input phase returns three more claims; error $1/\lvert E\rvert$ per candidate, as now |
| A″ | Four words at $(r_1, r_2, 0, \dots)$ with two challenges | As A, one more challenge | As A | As A, error $2/\lvert E\rvert$; the verifier's count of queries grows by one |
| B | The verifier's own IV in words 2 and 3 (the specification's "equivalent formulation") | The phase of A, A′ or A″; the seed call stays as it is | As A | As A, A′ or A″, and the program takes the IV as an argument |
| C | The third limbs of words 0 and 1 | None in the phase's structure: the two lines of the top limb carry values in place of zeros | None with a number: 128 bits | The values of the top limb's claim |
| D | The seed as a constant of the bytecode | The guest has one bytecode per salt; the IV is the hash of the bytecode's template | Four games, no seed-link term | None |
| E | The seed as a hint, the seed-link game with the shape condition | None | Five games; the term $(12(S+512)+2)\,e^2 \cdot 2^{-256}$ stays | None |
| F | The statement digest with the seed at both ends, or a length prefix, or a keyed first block | The guest's digest function | As E | None |

### 2.2 A, A′, A″: the seed in public memory words

**What they have in common.** Memory words 2 and 3 hold a second digest $p_1$, the node's public input is $(D_s(\text{stmt}), s)$, the guest reads its seed from words 2 and 3, and the verifier's public-input phase binds all four words. The memory needs at least four words, which the present layout check does not ask ([spec-referee.md](spec-referee.md), section 4.3).

**A′ in detail.** The phase draws one challenge $r$, as now. For each limb column $\ell$ it returns the present claim, the value $(1+r)\,h_{0,\ell} + r\,h_{1,\ell}$ at $(r, 0, 0, \dots, 0)$, with $h_0, h_1$ the halves of $p_0$, and a second claim, the value $(1+r)\,g_{0,\ell} + r\,g_{1,\ell}$ at $(r, 1, 0, \dots, 0)$, with $g_0, g_1$ the halves of $p_1$. The extension of a column at $(r, 1, 0, \dots, 0)$ is $(1+r)\,q(2) + r\,q(3)$ in characteristic two.

**Lemma (the error of A′; proved here).** Let a candidate's first four memory words differ from the public words. Then at most one $r$ makes all six claims hold. Proof: some limb of some word differs, so one of the six lines through two cells differs from the line through the public values. The difference of two different lines is a polynomial of degree at most one in $r$ that is not zero, so it has at most one root, and all six claims hold only at a common root. $\square$

This is the argument of the present phase applied to six lines in place of three. leanVM's proof of the present phase is stated "whatever the number of lines" (`bad_challenge_unique` in `lean_vm/LeanVM/Protocol/PublicInput.lean`); what it lacks is a line through cells 2 and 3.

**The numbers of A′.** The lead of the group that contains the challenge stays $L_0 \cdot 7/|E|$ (`pubLead_le`). The opening batches at most 553 claims where the present assembly allows 551 (545 from the tables, the public claims, one from the Keccak reduction, one from ring switching, with one of slack today), so the batching's term is at most $(552 + 6) \cdot 2^{12} \cdot 2^{-192}$, below $2^{-170}$. The number of challenges and the verifier's 12674 queries do not change.

**A against A′.** A keeps three claims and needs lemma PI, the error $3/|E|$, and the lead $L_0 \cdot 9/|E|$ in every place that carries the 7. A′ keeps the error and the lead and changes the count of claims. In the protocol A′ costs the guest three more claims in each child's opening, a few dozen multiplications. I prefer A′ for the Lean cost (section 3.4); the specification's A stays sound, and the choice between them changes nothing in sections 1 and 4.

**The seed call.** For a public input of two free digests the seed call has to absorb both, $f(\text{IV} \,\|\, p_0 \,\|\, p_1 \,\|\, 0)$. If $p_1$ were not absorbed, public inputs that differ in $p_1$ would share a transcript, and the statement would not be fixed by the seed call, which the random-oracle theorem's seeding family requires (`Seeds.inj` in `lean_vm/LeanVM/Protocol/Compile/Rom/Log.lean`).

### 2.3 B: the IV in memory

**The protocol** is A, A′ or A″ with $p_1$ fixed to the IV. The seed call stays $f(\text{IV} \,\|\, p_0 \,\|\, 0)$, since the IV is absorbed already.

**The theorem** is the same.

**The difference is in the formalization.** leanVM's verifier program does not know its IV: the IV is computed by the seeding from a hash answer (`leanVmSeed` in `lean_vm/LeanVM/Protocol/Verifier/Cost.lean`), and the program takes the bytecode and the public input (`leanVmVerifierProgram`). In B the program's public-input phase needs the IV, so the program depends on a hash answer. This repository's events are stated for arbitrary hash answers and a program that does not depend on them (`programOf`, `Accepted`, `Unlisted` and the rest in `RecursionStatement/Events.lean`). So B needs either a program with one more argument in every statement, or statements in which the program reads an optional answer. With a free second digest the program is a function of the statement alone and the salted tree sets $p_1 = \sigma$. I take the free second digest.

### 2.4 C: the third limbs

**What is there.** A memory word has three limbs of 64 bits. The public input fills two limbs of words 0 and 1 and the phase binds the third to zero (`PublicInput.word0`, `publicInputPhase` over `digestHalves` in leanVM's `Statement/`; the third public line of `LeanIsa.publicLines`). So 128 bits are free, and using them changes only the values of two claims.

**Why it fails.** 128 bits do not hold a seed of 256 bits. A seed of 128 bits has no proof with a number: event 3 of lemma S1 becomes $P_0 \cdot 2^{-128}$, and after the transfer $24(S+512)\,e \cdot 2^{-128}$, which is above 1 at $S = e = 2^{64}$. A program for it: stored collisions under each of $T$ seeds win with probability $T \cdot 2^{-128}$. Splitting 384 bits into a digest and a seed of 192 bits each gives $e^2 \cdot 2^{-192}$ for collisions of the digest and $24(S+512)\,e \cdot 2^{-192}$ for the seed, about $2^{-59}$ at $S = e = 2^{64}$, above the main term. So C is not a channel.

### 2.5 D: the seed in the bytecode

**The protocol.** The guest's bytecode has four constant words that hold the seed, and the guest loads its seed with instructions. The seed is $K(\rho \,\|\, \text{tag} \,\|\, \text{template})$, with the template the bytecode with zeros in those words, so the definition is not circular. The verifier already binds an execution to its bytecode, a node's proof to the bytecode's value at a point (the deferred claim), and the root's deferred claim to the bytecode, so no part of the verifier changes. A node under another seed is a proof of another bytecode, and the tree statement already excludes it: the children of an explained node whose deferred claim is true are accepted by the full verifier, or the batching is bad (`children_soundAt`).

**The theorem** is the one of A: four games.

**Why I do not recommend it.** The guest has one bytecode for every salt in the specification (1.1), and the guest's theorem in leanVM is proved for one pinned bytecode by kernel checks of generated data. A bytecode with a free constant needs that theorem for a family. In this repository `SaltedGuest` holds one program, and the games, the tree, the extractor and the ideal statements quantify over it before the salt; all of them would take a family indexed by the salt, and theorem I's condition that the bytecode is fixed before the permutation would have to go.

### 2.6 E and F: the seed as a hint

**E, the shape condition.** Add to the seed-link game that both statements of a record have the bytecode's shape. No protocol changes. The stored prefix does not win the game (section 1.4). Lemma SL gives the bound `seedLinkBound` from preset edges. The theorem is the present one, with five games.

**The size of the term.** The seed-link term over the main term $2e \cdot 2^{-128}$ is about $6\,(S+512)\,e \cdot 2^{-128}$. It is below the main term when $S\,e < 2^{125.4}$: for programs of up to $2^{61.4}$ bits at $e = 2^{64}$, and up to $2^{35.3}$ bits, about 5 GB, at $e = 2^{90.1}$. The four advice terms of the other games add up to $96\,(S+512)\,e \cdot 2^{-256}$, which over the main term is $48\,(S+512) \cdot 2^{-128}$, whatever $e$ is. So in E advice of $S$ bits costs the factor $1 + 6(S+512)\,e \cdot 2^{-128}$ on the main term, and in A the factor $1 + 48(S+512) \cdot 2^{-128}$. The plan's target, one bit lost to advice, is met by E only for $S\,e$ below $2^{125}$.

**F, changes of the statement digest.**

- *A length prefix.* The spliced string has its own length in its own prefix and the bytes of the shorter string's first block inside it. Its digest is still that of the shorter string. A length prefix does not prevent the splice. With the shape condition lengths are equal, and the prefix adds nothing.
- *The seed at both ends.* After the splice the longer string ends with the bytes of the shorter one, so it ends with $\sigma$ and not with its own seed, if the last 32 bytes lie beyond the shorter string's first block, which holds for a statement of the bytecode's shape. This prevents the splice for strings of any length. The shape condition does the same with no change to the guest.
- *A keyed first block,* that is $D_s = H_s(\cdot)$. The stored chain passes through the two key blocks of its own seed and then ends in a state of capacity zero as before. It does not prevent the splice.

None of them removes program 2 or the term. A digest of 256 bits that links two seeds has that term in any proof by this transfer. To remove it the seed has to be compared in the clear, in a place the verifier binds: public memory words, or the bytecode.

## 3. The cost in Lean

### 3.1 Where the public input enters leanVM's formalization

Files are under leanVM's `formal/`.

| What | Declaration | File |
|---|---|---|
| The type: 256 bits as four lanes, in two words with a zero third limb | `PublicInput`, `PublicInput.word0`, `PublicInput.word1` | `Statement/LeanIsa.lean` |
| A valid execution holds it in words 0 and 1 | `HoldsPublicInput`, `ValidExecution` | `Statement/LeanIsa.lean` |
| As the verifier reads it | `publicInputDigest`, `PublicInput.ofDigest` | `Statement/LeanIsa.lean` |
| The seed call | `seedInput` | `Statement/Field.lean` |
| The seeding, and the family the random-oracle theorem takes | `spongeSeedWith`, `verifyWith`; `leanVmSeed`; `leanVmSeeds` | `Statement/LeanVmVerifier.lean`; `lean_vm/LeanVM/Protocol/Verifier/Cost.lean`; `lean_vm/LeanVM/Protocol/EndToEnd/Sound/Statements.lean` |
| The phase in the program | `publicInputPhase`, in `verifyExecution`; `leanVmVerifierProgram`, `deferringVerifierProgram`, `verifyDeferredWith` | `Statement/LeanVmVerifier.lean` |
| The typed phase and its soundness, for an instance with any number of lines through cells 0 and 1 | `PublicLine`, `M3Instance.publicLines`, `PublicLinesHold`, `M3Holds`; `PublicInput.security` | `lean_vm/LeanVM/Protocol/Spine/Instance.lean`; `lean_vm/LeanVM/Protocol/PublicInput.lean` |
| The machine's three lines, and what they give of an execution | `LeanIsa.publicLines`; `publicLines_cells`, `satisfiedByB_witnessOf` | `lean_vm/LeanVM/Protocol/LeanIsa.lean`; `lean_vm/LeanVM/Protocol/LeanIsa/Sound.lean` |
| The phase's specification in the calculus | `pubClaims`, `PubPreWith`, `PubPostWith`, `pubLayoutHypWith`, `pub_escape`, `pubPhaseSpecWith` | `lean_vm/LeanVM/Protocol/EndToEnd/Front/PubPhase.lean` |
| The layout's reading of the claims | `pubLayoutHyp_verifierLayout` | `lean_vm/LeanVM/Protocol/EndToEnd/Front/LayoutBridgeB.lean` |
| Its place in the certificate | `pubPartAt`, `restSpec`, `realSpec`, `veSpec`, `leanVmSpec`, `leanVmCert` | `lean_vm/LeanVM/Protocol/EndToEnd/Sound/Assemble.lean` |
| The errors | `pubLead_le`, `phase_errors`, `eBatch_le` | `lean_vm/LeanVM/Protocol/EndToEnd/Sound/Glue.lean` |
| The extractor's test of the boundary | `boundaryOK`, `candidateExecutionIn`; `boundaryOK_iff`, `candidateExecutionIn_valid` | `lean_vm/LeanVM/Protocol/Extraction/Extractor.lean`; `lean_vm/LeanVM/Protocol/Extraction/Run.lean` |
| The cost | `costs_verifyExecution`, `leanVmQueryBound_eq` (12674) | `lean_vm/LeanVM/Protocol/Verifier/Cost.lean` |
| The deferring verifier against the full one | `verify_of_verifyDeferred` | `lean_vm/LeanVM/Protocol/Verifier/Deferred.lean` |
| The guest's theorem, whose relation names the child verifier and whose hypothesis is a valid execution | `GuestKnowledgeSoundness`, `NodeRelation`, `ChildrenProven`, `ExplainsPublicInput` | `Statement/LeanVmGuest.lean` |

**How the certificate is built.** `Assemble.lean` composes one specification per phase with `Spec.bind'`. The public-input phase is one link: it takes the doom "no candidate satisfies the earlier claims, the public lines and the Keccak predicate" to "no candidate satisfies the earlier claims with the public claims appended and the Keccak predicate", with lead $L_0/|E|$. The phases before it and after it do not mention the public input, except that the doom the commitment creates (`CommitDoom`) and the table phase's postcondition carry `PublicLinesHold` as a conjunct. Every phase's specification takes the family of candidates as a parameter.

**The guest.** Twelve files of the guest's proof name `publicInputPhase` (in `Guest/B1/VerifySub/`, `Guest/B1/Tables/`, `Guest/Child/` and `Guest/NZProgram.lean`). They prove that the pinned bytecode's child verifier computes the present program.

### 3.2 Can it be a generalization of which the present verifier is an instance

**Two readings of the question, with different answers.**

- **Added definitions, the present ones untouched: yes.** A verifier program with a second public digest, its seed input, its seeding and its deferring form are new definitions in new modules. The present program is the new one's text without the second claims, which a lemma can state; nothing needs that lemma. No existing file changes, so no existing module is rebuilt, and leanVM's guest proof and every other user of the present verifier are as they were.
- **The present definitions redefined through general ones: not without a rebuild of almost everything, and I cannot tell without a build whether the guest's proofs survive.** `PublicInput` and `ValidExecution` are in `Statement/LeanIsa.lean`; `publicInputPhase` and `verifyExecution` in `Statement/LeanVmVerifier.lean`. A change of what these files export rebuilds what imports them.

**The present verifier has to stay as a definition in any case.** leanVM's guest theorem says that the pinned bytecode's children are accepted by `verifyDeferred`, the present program. That bytecode does not compute a phase with a second pair of words. If `verifyDeferred` were changed in place, the theorem about the pinned guest would be false. So the new verifier is a second definition next to the present one, whichever way it is written, until a salted guest exists.

**What an edit rebuilds.** I counted, from the import lines of the files, the modules that import a file directly or not, and summed the recorded build times of leanVM's `lake-build.tsv`, which lists the 167 heavy modules only (13,450 CPU seconds in all, 12,230 of them in the guest, peak memory 10.5 GB). The count is an upper bound: in the module system an edit rebuilds importers only when it changes what the file exports.

| File edited | Modules that import it, of 3,915 | Of them in the guest, of 3,057 | Recorded CPU seconds |
|---|---|---|---|
| `Statement/LeanIsa.lean` (the type, `ValidExecution`) | 3,717 | 3,040 | 12,300 |
| `Statement/Field.lean` (`seedInput`) | 3,749 | 3,041 | 12,300 |
| `Statement/LeanVmVerifier.lean` (the phase, the programs) | 1,987 | 1,445 | 2,160 |
| `lean_vm/LeanVM/Protocol/Spine/Instance.lean` (`PublicLine`) | 335 | 143 | 110 |
| `lean_vm/LeanVM/Protocol/PublicInput.lean` | 190 | 72 | 0 |
| `lean_vm/LeanVM/Protocol/EndToEnd/Sound/Assemble.lean` | 76 | 30 | 0 |
| A new module that nothing existing imports | 0 | 0 | 0 |

So a change of the public input's type in place is a full build, which this repository's notes put at several hours with care for 12 GB ([salted-formal.md](salted-formal.md)), and it has to be repeated after every further change of those two statement files. Added modules cost their own build time only.

### 3.3 Per candidate: what changes, what carries over, what is proved again

**A′ as added definitions.** This is the route I cost in detail.

*New definitions.*

- The phase with a second digest: one challenge, the present three claims, three claims at $(r, 1, 0, \dots)$, and a requirement that the memory has at least four words. The program, its deferring form, the seed input of twelve lanes, the seeding and its family.
- "The execution holds the second digest in words 2 and 3", next to `ValidExecution`, which stays.
- For a stack: "cells 2 and 3 of the three memory columns hold the second digest's limbs", next to `M3Holds`, which stays.

*Carried over unchanged, used as lemmas.*

- Every phase's specification but the public input's: the announced sizes, the commitment, the bus and the table sumcheck, the Keccak reduction, ring switching, the stacked opening. They are stated for a family of candidates. The second digest enters them through the family: the candidates that hold the second digest's cells. The doom "no candidate satisfies the relation and holds the second digest" is the present doom on that family, which is finite and has at most $L_0$ members because it is a part of the present one. This repository already uses leanVM's specifications at other families (the fork's change for "candidates and lists agreeing with a committed word on the columns the extraction lists", named in `lakefile.toml`).
- The calculus, the certificate's construction (`Spec.toCert`) and its bound per group.
- The random-oracle theorem and the step to a permutation: they take a seeding family and a program with a certificate.
- The extractor's run of a stack: `candidateExecutionIn` and its validity for the first digest. The second digest is one more test of two memory words on what it returns.
- The clauses of `phase_errors` that carry $L_0 \cdot 7/|E|$.

*Proved again, for the new program.*

- The phase's specification: from the doom on the restricted family before the challenge to the present postcondition on the whole family with six claims, with lead $L_0/|E|$. Its ingredients are the lemma of section 2.2, the value of a column's extension at $(r, 1, 0, \dots, 0)$ (the present `eval₂Mle_linePoint` is for $(r, 0, \dots, 0)$), and the layout's reading of a claim at that point (the present one is a few lines over `wireHolds_iff`, which is stated for any point). The file that does this for the present phase has 364 lines.
- One numeric clause: the batching's error for at most 553 claims. The present clause (`eBatch_le`, and the ninth clause of `phase_errors`) is for at most 551.
- The assembly for the new program: the counterparts of `keccakPart` (which has the count 549 written in), `pubPartAt`, `restSpec`, `realSpec`, `bodySpec`, `veSpec`, `leanVmSpec` and `leanVmCert`, about 250 lines in the present file.
- The whole-program facts that later proofs use: the program in its claims form (`leanVmProgram_eq`), which moves it makes and what it returns (`movesOK_publicInputPhase`, `retOK_publicInputPhase` and their compositions), its cost (the composition in `costs_verifyExecution`; the phase still draws one challenge, so the number stays 12674), the deferring verifier against the full one (`verify_of_verifyDeferred`), and the seeding family's three conditions.

*Not needed for the soundness theorem and not costed:* completeness and the honest prover for the new verifier, the wire format, the differential tests against leanVM's Rust, which has no such verifier.

**A (the specification's point $(r, r^2)$).** As A′, with three differences. The count of claims stays, so `keccakPart` is reused. The per-candidate bound needs lemma PI and a count of the roots of a polynomial of degree three in place of the present "at most one challenge". The lead becomes $L_0 \cdot 9/|E|$, so `pubLead_le` and the three clauses of `phase_errors` that carry the 7 are stated again, and so is every place in this repository that cites them.

**A″.** As A with a root count for two variables, and the cost theorem with one more challenge: 12675 in place of 12674 in leanVM's bound and in this repository's `proofEvaluations`, `Records.evaluations` and the proof of `RecordsCheckWithinEvaluations`.

**B.** As the phase chosen, without a new seed input and seeding family. Against that, the program takes the IV, and every statement of this repository that names the program for arbitrary hash answers has to say where the IV comes from (section 2.3).

**C.** No candidate.

**D.** Nothing in leanVM's single-proof theory. The guest's theorem for a family of bytecodes, and in this repository a family of guests in every salted statement.

**E.** Nothing in leanVM. In this repository: the conjunct in `WinsSeedLink` and in its form for arbitrary answers (`WinsSeedLinkWith`), in the seed-link case of `ProofEventAt`, and the two shape facts passed along in `node_soundAt` and `winsLocalGame_saltedTree`; the bound without advice (`saltedSeedLinkRpm`) holds for a game with one more condition. Lemma SL in Lean would be new work in the files of the preset experiment, since the seed-link check is not rooted and `PresetEdgesSimulated` does not apply to it; I did not size it.

**F.** The guest's digest function and its proofs, for no gain over E.

### 3.4 What follows in this repository for A′

- **The statement's names for the verifier.** `programOf` and `seedOf` (`RecursionStatement/Events.lean`) become the new program and seeding, and the statements' `input` becomes a public input of two digests. 102 files name `PublicInput` and 44 name `publicInputDigest`, most of them as a binder's type or an argument passed on.
- **The front of the program.** 33 files, about 10,200 lines by file size, name the commitment's doom, the public-input phase or the assembly. They are this repository's own copies of leanVM's assembly for other families and for doom as a function: `Recursion/Seg/Assemble.lean` and `Recursion/Seg/PubSpec.lean`, `Recursion/Density/FrontSpec.lean` and `FrontDecides.lean`, the executable doom in `RecursionStatement/Doom/Pub.lean` and `Doom/Cert.lean` with their proofs in `Recursion/Doom/` and `Recursion/Seg/Decide.lean`, and the erasure extractor's walk (`openingFront` in `RecursionStatement/Extractor.lean`, `Recursion/Extractor/FrontDoom.lean`, `NoQuery.lean`). In each the change is where the phase is named: the new phase's specification, the bound 6 on its claims where 3 is written, and the bounds on the number of claims after it (549, 550 and 551 today) raised by three or by what their slack leaves. The files that follow the WHIR opening level by level do not see the public input.
- **The extractor.** `extractE` ends with `candidateExecutionIn`; the new one adds the test of words 2 and 3. The statement about one proof (`erasureCore`) concludes an execution that is valid and holds the second digest. Its proof changes where the doom at the commitment is unfolded.
- **The densities.** `BadChallengesDensity` and the query densities are about the verifier's program. The density proof's rule for a single challenge counts the challenges bad for some reading with fewer listed columns; with A′ the count per candidate stays one.
- **The salted tree.** `SaltedGuest.KnowledgeSound` takes a public input of two digests and says that the decoding's seed is the second. `node_soundAt` loses the case of a decoded seed other than $\sigma$. The seed-link game, its records, its part of the writer program and of the count of evaluations, its clause in the hypothesis, its term in the bound and its ideal statement go; 17 files name it.
- **The ideal statements.** The proof game without advice at the new program and seeding; from preset edges, one lemma that the new seed input is in the seed's root set.

**How much.** I estimate 1,000 to 1,500 lines of new Lean on leanVM's side, most of it the phase's specification and compositions written once already for the present program, and edits in about 50 files of this repository, most of them local. These are estimates from the sizes of the files that do the same today. Nothing was built, and how a proof behaves when a phase's claim count changes is not known until it is.

**Where the new modules live.** Nothing existing in leanVM's formalization has to change, so the new verifier and its theory can be written in this repository against the present pin, and moved into the fork when the salted guest is written there and its node relation has to name the new deferring verifier. A new module cannot use the private lemmas of the present phase (`line_challenge_unique`, `bad_challenge_unique`, `lineClaim_holds_iff`), in the fork or here; they are a few lines each.

## 4. Recommendation

### 4.1 The channel

A′: a second public digest in memory words 2 and 3, claimed by the public-input phase with its one challenge at $(r, 1, 0, \dots, 0)$, absorbed in the seed call, set to the seed in the salted tree. The reasons: it compares the seed in the clear, so no game links two seeds and advice costs nothing beyond the terms of lemma S1; the phase's error and the certificate's numbers stay; and it can be formalized without touching the present verifier or its users.

### 4.2 The hypothesis and the bound of the main theorem

For a salted guest $G$ whose decoder outputs, on every valid execution for a public input $(p_0, p_1)$, a statement with $D_{p_1}(\text{stmt}) = p_0$ and a witness in the salted node relation under $p_1$ with at most 16 children; for a tree extractor that extracts the tree's distinct nodes; and for a step count $\tau$ (`keccakCost`):

**Hypothesis.** For every program $P$ of the cost machine and every budget, with $S$ the bit length of $P$ and $e$ the budget over $\tau$ plus the most evaluations that checking $P$'s records takes over the salts,

```math
\begin{aligned}
\Pr_\rho[\,P\text{'s records win the collision game}\,] &\le 2e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508} + \alpha_S(S,e), \\
\Pr_\rho[\,P\text{'s records win the game } X\,] &\le 2e\,\delta_X + 14e^2 \cdot 2^{-256} + 2e^2 \cdot 2^{-508} + \alpha_S(S,e)
\end{aligned}
```

for $X$ the game of a proof's challenge groups ($\delta = 2^{-128}$), the batching game and the membership game. These are `collisionBound` and `zeroTestBound` as they are, and `WinsCollision`, `WinsBatching`, `WinsMembership` as they are. `WinsProof` is the present definition at the new verifier, for the public input $(D_\sigma(\text{stmt}), \sigma)$. `WinsSeedLink` and `seedLinkBound` are gone.

**Conclusion.** For every adversary program, depth, number of nodes and budget, the probability over the salt that the root is accepted, a claim is not held, awareness is not broken and the tree has at most that many distinct nodes is at most

```math
2e\,(2^{-128} + 2^{-177}) + 44\,e^2 \cdot 2^{-256} + 8\,e^2 \cdot 2^{-508} + 4\,\alpha_S(S, e),
```

with $S$ and $e$ those of the reduction program. Against the present statement the term $(12(S+512)+2)\,e^2 \cdot 2^{-256}$ and one of five advice terms are gone.

**What remains assumed** is what the plan lists: the hypothesis above, awareness, the guest's correctness until the salted guest is proved, and the tree extractor as a program.

### 4.3 The plan

Each step ends in a theorem that stands by itself.

**Step 0. The shape condition in the seed-link game.** In this repository only; no change to the fork. `WinsSeedLink` and `WinsSeedLinkWith` ask both statements of a record to have the bytecode's shape; `ProofEventAt`'s seed-link case carries the two facts, which `node_soundAt` has. Result: `saltedAggregationSoundness` as it is, with a hypothesis that the stored prefix does not refute and that lemma SL supports on paper. It is a few lines in two statement files and three proof files. It is worth doing first because the theorem that exists today otherwise has a clause that is false against advice, and because it stays the fallback if a later step fails.

**Step 1. The verifier with a second public digest: definitions.** New statement modules: the phase, the program and its deferring form, the seed input and seeding, "holds the second digest" for an execution and for a stack. Result: definitions that elaborate, and a lemma that the new program without the second claims is the present one. In this repository against the present pin, or in the fork as new files; nothing existing is edited.

**Step 2. The certificate of the new program.** New proof modules: the extension at $(r, 1, 0, \dots, 0)$, the per-candidate lemma, the phase's specification on the restricted family, the numeric clause for 553 claims, the assembly, and the certificate with its bound of $2^{-128}$ per group. Result: the counterpart of `leanVmCert` and `leanVmCert_bound` for the new program. This is the step where the estimate is least certain: it is the first time the candidates' family is restricted by a condition on the stack and not on the list, and I read the uses of the commitment's specification, not its definition.

**Step 3. The statement about one proof.** This repository's doom, densities and erasure extractor at the new program: the files of section 3.4 that name the front. Result: `erasureCore` with the conclusion "valid for $p_0$ and holding $p_1$ in words 2 and 3", and the densities for the new program.

**Step 4. The tree without the seed-link game.** `SaltedGuest.KnowledgeSound` in the new form; the node, tree, records, reduction and end statements without the seed-link case; the writer and the count of evaluations without its records. Result: `saltedAggregationSoundness` with four games and the bound of 4.2.

**Step 5. The ideal statements.** The proof game without advice and from preset edges at the new program and seeding. Result: `saltedIdealTheorems` with four games and `saltedPresetTheorems` unchanged in form, now covering every game of the hypothesis.

**Step 6. The salted guest,** in the fork, with the new deferring verifier as its child verifier and the seed read from words 2 and 3. It is the plan's step 6 and removes the guest hypothesis. The modules of steps 1 and 2 move into the fork with it, if they were written here.

Steps 1 to 5 change no existing file of the fork. Step 0 is independent of all others. Steps 4 and 5 need step 3; step 3 needs step 2.

## 5. What I read, what I infer, what I did not check

**Read, as definitions and statements, and proofs where a claim above names a step of one.** In this repository: the statement files under `RecursionStatement/Salted/` (`Hash`, `Node`, `Games`, `Checks`, `Tree`, `Preset`, `Statement`), `RecursionStatement/Doom/Pub.lean`, the extractor's definition and `openingFront`; the proofs `Recursion/Salted/Node.lean`, `Tree.lean`, `Records.lean`, the statement and proof of `saltedBatched_shape`, `seedP_runProof` and `seedP_verifyKeyed`, `extractE_valid`; the headers of `Recursion/Seg/PubSpec.lean` and `Recursion/Salted/Preset/Discipline.lean`. In leanVM's formalization: the public input, `ValidExecution`, `seedInput`, the sponge, `publicInputPhase` and the programs, the guest's statement file; `Protocol/PublicInput.lean` and `Front/PubPhase.lean` in full; `Sound/Assemble.lean` in full; `phase_errors`, `pubLead_le`, `eBatch`; `PublicLine`, `PublicLinesHold`, `LeanIsa.publicLines`, `publicLines_cells` and `satisfiedByB_witnessOf`; `candidateExecutionIn`; `Seed` and `Seeds`; `leanVmSeed`; `pubLayoutHyp_verifierLayout`.

**Inferred.**

- That the specifications of the commitment, the bus and the table sumcheck accept a family of candidates restricted by a condition on the stack. I read their uses in `Assemble.lean` and their parameters, not their proofs.
- That the files of this repository that follow the WHIR opening do not depend on the public input. I searched for the names and did not read those proofs.
- That the cost composition gives 12674 for a phase with one challenge and six claims: a return of more claims costs no query.
- The counts of modules rebuilt, from import lines, as an upper bound.
- All sizes in lines.

**Not checked.**

- The published transfer theorem against the paper. I rely on its statement as the specification and its two referee reports record it; my attempt to download the paper failed.
- Completeness of the changed phase and an honest prover for it.
- Whether a redefinition of the present definitions through general ones would keep the guest's proofs; it needs a build.
- The storage of program 2 beyond the order of magnitude, and whether a term linear in $S\,e$ can be proved for the game SL.
- Lemma SL has no referee.

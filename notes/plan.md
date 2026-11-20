# Plan and state of the salted result

Working note for whoever continues the work. It records what was agreed with the project's owner on 2026-11-20 and where the work stands. The specifications are [salted-spec.md](salted-spec.md) and [extractor-spec.md](extractor-spec.md).

## The target

A soundness theorem with a number for leanVM's recursive aggregation with a published salt, in the form where the hypothesis on Keccak is about local games only and the reduction runs the tree extractor itself. The bound is a curve in the adversary's effort $t$: about $2\,(t + E)/\tau \cdot 2^{-128}$, with $E$ the extractor's cost on the tree and $\tau$ the steps one Keccak-f evaluation costs the adversary. $\tau$ is a parameter of the theorem; no value of it is fixed in a statement, and leanVM's compiled price of Keccak-f is not a lower bound and is not used as one. The measure of the result is closeness to the single-proof line $t \cdot 2^{-128}$: one bit lost to advice, and a floor at $E$.

Decisions taken:

- The salt is one uniform string published at deployment; the seed derived from it keys the hashing. It is not the signed message.
- The correctness of the salted guest is a hypothesis of the theorem until the salted guest is written and proved in the fork, which is this project's work and not something to wait for.
- The extractor follows the proof's later rounds and decodes from erasures; list decoding is not used. The index of the list is built once for a tree.
- The cost is counted in distinct nodes (level, statement, proof). Real aggregation trees are narrow and deep: about 40 nodes for 30,000 signatures, about 1,300 for 900,000.
- Awareness in the form the new extractor needs (enough of each level's word is listed on every accepted proof) is accepted.
- The sum-of-advantages form of the result, and a hypothesis stated on the extracted tree or with a reported tree, are not wanted.

## Steps

1. The tree theorem with the salted guest and the extractor as hypotheses. Done (`saltedAggregationSoundness`).
2. Distinct nodes, the bound in the adversary's own bit length, the count of checking evaluations proved. Done.
3. The erasure-decoding extractor. Done: its definition and its statement about one proof with the densities (`extractE`, `erasureStatementAboutOneProof`), and the salted tree, the awareness event and the proof game on it. Open: the fast erasure decoder (a candidate for CompPoly); the extractor as a program of the cost machine with its price, which discharges the extractor hypothesis.
4. The local games against an ideal permutation, within the hypothesis's bounds. Done for all five games without advice (`saltedIdealTheorems`), and for four games against `S` bits of advice (`saltedPresetTheorems` from preset edges, and `adviceTheorems` with the transfer from preset edges to advice proved in Lean, `AdviceTransfer`). The fifth, the seed-link game, is false from preset edges and goes away with step 5. The transfer's proof gives sharper constants than the published statement (`prEvent_adviceRun_le`: `P ≥ q(S + log₂ γ⁻¹)` and `2ε' + γ`); the hypothesis's advice term could be lowered accordingly.
5. The seed in the public input, as a second public digest bound by the verifier's public-input phase ([seed-channel.md](seed-channel.md)), written as new definitions beside leanVM's verifier. It removes the seed-link game and its term. It is required: in the variant with the seed as a hint, a program with a stored prefix wins the seed-link game for almost every salt ([seed-link.md](seed-link.md)), so that variant's hypothesis is refuted against advice.
6. The salted guest and its correctness proof, in the fork. It removes the guest hypothesis.
7. README, `docs/` and the report rewritten around the salted theorem, with the theorem on a random message removed.

## To say plainly in the README when it is rewritten

- The salt model: the bound's budget is all work done by anyone since the salt was published; the guarantee is over the draw of the salt and cannot be checked for the deployed one; a program built for the deployed salt is charged for, not ruled out; the salt must be generated so that nobody could know or steer it.
- The ideal-model theorems count an adversary by its queries and the main theorem counts a program by its steps; no theorem connects the two.
- What stays assumed: the hypothesis on the local games, and awareness. Both replace a feature of the random-oracle model. The hypothesis also asserts that the Keccak-f evaluated inside doom has no usable relation to the Keccak-f that computes the challenges, which the ideal-model proofs do not see.

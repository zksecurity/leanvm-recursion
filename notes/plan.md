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
3. The erasure-decoding extractor. Done: its definition and its statement about one proof with the densities (`extractE`, `ErasureCore`), the salted tree, the awareness event and the proof game on it, the fast erasure decoder (`erasureDecoderCorrect`), and the prices of the parts that do not depend on the verifier program, compiled to the cost machine (`RecursionStatement/ErasureCost.lean`: the decoder, the marked inversion, the index of the list for Keccak-256, the backward pass). Done as well: the tree extractor as one program with its budget (`saltedTreeExtractorExtracts`), the end statement with a node extractor as the remaining hypothesis (`saltedTreeExtractorSoundness`), and proved figures at `keccakCost = 1` (`SaltedFigures`: `2^-63`, `2^-60`, `2^-58` for trees of 40, 273 and 1,300 distinct nodes). The verifier's run at a node is compiled and priced phase by phase, and the node extractor is a proved program (`nodeExtractorExtracts`); the end statement `saltedNodeExtractorSoundness` has no hypothesis on an extractor, with proved figures (`saltedNodeExtractorFigures`). An accepted proof has size at most 706579 (`acceptedProofsWithin`), so the end statement `saltedNodeProgramSoundness` has no hypothesis about programs other than the salted guest's, with proved figures (`saltedNodeProgramFigures`). Step 3 is done.
4. The local games against an ideal permutation, within the hypothesis's bounds. Done for the four games of the hypothesis: without advice (`saltedIdealTheorems`), from preset edges (`saltedPresetTheorems`) and against `S` bits of advice (`adviceTheorems`, with the transfer from preset edges to advice proved in Lean, `AdviceTransfer`). The transfer's proof gives sharper constants than the published statement (`prEvent_adviceRun_le`); the hypothesis's advice term could be lowered accordingly.
5. The seed in the public input. Done: the verifier with a second public digest and its certificate (`RecursionStatement/SecondDigest/`, `secondDigestCertificate`), the statement about one proof at it (`secondDigestStatementAboutOneProof`), and the salted tree on it; `saltedAggregationSoundness` has four games in its hypothesis and no game links two seeds ([seed-channel.md](seed-channel.md), [seed-link.md](seed-link.md)).
6. The salted guest and its correctness proof, in the fork. It removes the guest hypothesis.
6a. Plan for step 6: [salted-guest.md](salted-guest.md). The Rust verifier, prover and guest source first, on a branch of the fork, then the generated data, the unchanged proof families, the changed families callees first, the decoder and the instance.
7. README, `docs/` and the report rewritten around the salted theorem. Done for the documents. The Lean code of the theorem on a random message and what only it used is removed; the results on a split permutation, the doom at two segment functions and the root guard stay as evidence the documents cite.
8. Awareness against an ideal permutation. Done: with the list the messages whose keyed chains the adversary queried online (`chainList`, `RecursionStatement/Salted/Awareness.lean`), awareness fails with small probability without advice, from preset edges and against `S` bits of advice, alone and jointly with the proof game (`chainAwarenessTheorems`). The list as leanVM's extractor reads a query log is not robust to stored edges (`ReplayShadowed`); the chain reading contains it and agrees with it without preset edges (`ChainReadingAgrees`).

## To say plainly in the README when it is rewritten

- The salt model: the bound's budget is all work done by anyone since the salt was published; the guarantee is over the draw of the salt and cannot be checked for the deployed one; a program built for the deployed salt is charged for, not ruled out; the salt must be generated so that nobody could know or steer it.
- The ideal-model theorems count an adversary by its queries and the main theorem counts a program by its steps; no theorem connects the two.
- What stays assumed: the hypothesis on the local games, and awareness. Both replace a feature of the random-oracle model. The hypothesis also asserts that the Keccak-f evaluated inside doom has no usable relation to the Keccak-f that computes the challenges, which the ideal-model proofs do not see.

# The extractor

The extractor that recovers a tree of proofs and witnesses from the adversary's output: what it does, its statement about one proof, and its price as a program. The [README](../README.md) gives the summary.

**What it does.** The extractor for one proof (`extractE`, `RecursionStatement/Extractor.lean`) reads the list only through its *index*: at a digest and a length, the one listed input with that digest and length, if exactly one distinct listed input has them (`listIndex`). For a tree the index is built once. At a proof the extractor has four steps.

1. *The replay.* It runs the verifier on the proof with the hash answered through the index, and inverts every commitment's Merkle tree through the index. A column below a digest the index does not answer is marked absent.
2. *The opening's values.* Along the replay it follows the WHIR opening level by level: the fold challenges of each level and the values each level reads after its fold rounds.
3. *The backward pass.* WHIR commits to a word level by level, and each column of a level's word holds several *lanes*, field elements that the level's fold challenges combine into one. Let $\kappa$ be the number of variables of a level's message. From the final polynomial, at every level from the last to the first, it encodes the message the later levels give, folds the level's committed word with the level's challenges on its listed columns, keeps the listed columns where the two agree, and, if there are at least $2^{\kappa}$ of them, decodes every lane of the word from its values on $2^{\kappa}$ of those columns with an erasure decoder (`RecursionStatement/ErasureDecoder.lean`). The lanes of the first level are the *stack*, the committed columns of the execution.
4. *The run.* It runs the stack as leanVM's extractor runs a candidate, at the layout the proof announces, and returns the execution of that run.

**Why.** leanVM's own extractor list-decodes the first committed word. Its worst-case price at the largest stack is about $2^{82}$ word operations a node, and in this theorem the extractor's work is in the budget. The later rounds of the proof locate the errors, so decoding from erasures suffices, and its price is far smaller (below).

**Its statement about one proof** (`ErasureCore`, `RecursionStatement/Erasure.lean`), proved for the verifier with a second public digest (`secondDigestStatementAboutOneProof`):

```lean
def ErasureCore : Prop :=
  ∀ (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof), Accepted V hash perm π →
    (¬ ∃ t, extractE V hash (listIndex hash L) perm π = some t ∧ V.valid t) →
    Unlisted V hash perm L π ∨ Collision V.prog hash L ∨
      BadGroup V hash perm L π ∨ ∃ i, QueryPassAt V hash perm L π i
```

If the verifier accepts and the extractor returns no valid execution, then an input outside the list was hashed, two listed inputs collide, a group without an opening has bad challenges, or a query group passes an unsupported member or residual. The hash and the permutation are parameters, so the statement holds at the keyed hash under the seed. Its proof uses that at every level of every proof size the threshold exceeds $2^{\kappa}$ and the number of queries (`deployedThresholdsSeparate`). On a larger list without a collision, a bad group stays a bad group, and a passing query group over a complete word stays one or becomes a bad group (`secondDigestBadGroupOnLargerList`, `secondDigestQueryPassOnLargerList`), so the bad sets are fixed before the group's challenges.

**Its price.** Prices are steps of the cost machine, 64-bit word operations. Every part of the extractor is compiled to the cost machine, proved to compute what the extractor defines, and priced; the statements are pinned in `Recursion/Theorems.lean`. The parts of the backward pass (`RecursionStatement/ErasureCost.lean`), at the largest proof size:

- the erasure decoder of a level's lanes, $2^{47.1}$ at the first level (`erasureLevelDecodeCompiled`, `erasureDecoderFigures`);
- the inversion of the six committed words through an index of 39 levels, $2^{48.2}$ (`erasureMarkedInversionCompiled`, `erasureMarkedFigures`);
- the backward pass with these inversions, $2^{48.9}$ (`erasureBackwardCompiled`, `erasureBackwardFigures`);
- the index of the list for Keccak-256, built once, $3402130$ a listed input for at most $2^{39}$ inputs (`erasureListIndexCompiled`, `listedIndexPrice_39`).

The replay of the verifier at a node is compiled in the same way (`Recursion/NodeExtractor/`). leanVM's verifier program is written with continuations, so each of its phases is written in state-passing form, proved equal to the program's run of that phase, compiled and priced. At the largest shape:

- reading the announced sizes and the layout, at most $2^{38}$ (`readSizesCompiled`, `readSizesFigure`), and the bus balance, at most $2^{50}$ (`busCompiled`, `busFigure`);
- the public-input phase for two digests, at most $2^{19}$ (`publicPhaseCompiled`, `publicPhaseFigure`);
- the commitment to the stack (`commitStackCompiled`), the sumcheck (`sumcheckCompiled`), the bus's GKR walk, at most $2^{33}$ (`gkrWalkCompiled`, `gkrWalkFigure`), the table phase, at most $2^{29}$ (`tablePhaseCompiled`, `tablePhaseFigure`), the Keccak phase, at most $2^{32}$ (`keccakPhaseCompiled`, `keccakPhaseFigure`), and ring switching, at most $2^{25}$ (`ringSwitchCompiled`, `ringSwitchFigure`);
- the phases before the opening together, the *front*, at most $2^{52}$ (`frontRun`, `frontCompiled`, `frontFigure`);
- the WHIR opening, at most $2^{40}$ (`whirOpeningCompiled`, `whirOpeningFigure`), whose levels give the extractor the fold challenges and the residual (`whirOpeningValues`).

The node extractor puts these together. What the extractor reads off the replay is what the state-passing replay returns (`nodeReplayView`); a node's extraction is one function of the replay, the backward pass and the run of the first level's lanes (`nodeExtractionData`); and the program `nodeProgramOf` outputs it within `nodeBudget` (`nodeExtractorOutput`), at most $2^{54}$ on an accepted proof (`nodeExtractorPriceFigure`).

The salted tree extractor's parts are compiled, proved and priced in the same way (`RecursionStatement/Salted/ExtractorCost.lean`, `RecursionStatement/Salted/TreeProgram.lean`):

- the index of the list under the keyed hash, built once, at the lengths the inversions read (`keyedIndexCompiled`, `keyedIndexPrice`);
- the walk with the table of the nodes met so far, which lists the tree's distinct nodes (`nodeTableDistinct`, `visitPrice`);
- the tree extractor as one program, on a node extractor and the guest decoder's bounds, within `saltedTreeBudget` (`saltedTreeExtractorExtracts`).

The salted guest's decoder budget is a parameter of the salted guest, bounded by the hypothesis `G.DecodesWithin B C`. The figures take it at $2^{57}$, above leanVM's proved budget of its deployed guest's witness decoder at $2^{35}$ steps, about $2^{56.35}$.

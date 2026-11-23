# The extractor

The program that recovers a tree of proofs and witnesses from the adversary's output: what it does for one proof and for the tree, its statement about one proof, and its proved prices. The [README](../README.md) gives the summary. Prices are steps of leanVM's cost machine.

In short: for one proof, the extractor replays the verifier, looks up every hash in the adversary's list, and decodes the committed execution from the columns it finds there. For the tree, it does this at the root, reads the children from the decoded witness, and repeats.

## One proof

The extractor for one proof (`extractE`, `RecursionStatement/Extractor.lean`) reads the list only through its *index*: at a digest and a length, the one listed input with that digest and length, if exactly one distinct listed input has them (`listIndex`). At a proof it has four steps.

1. **The replay.** It runs the verifier on the proof with the hash answered through the index, and inverts every commitment's Merkle tree through the index. A column below a digest the index does not answer is marked absent.
2. **The opening's values.** Along the replay it follows the WHIR opening level by level: each level's fold challenges and the values the level reads after its folds.
3. **The backward pass.** Each column of a level's committed word holds several *lanes*, field elements that the level's fold challenges combine into one. With $\kappa$ the number of variables of a level's message, from the final polynomial and at every level from the last to the first, it encodes the message the later levels give, folds the level's committed word on its listed columns, keeps the listed columns where the two agree, and, if there are at least $2^\kappa$ of them, decodes every lane from $2^\kappa$ of those columns with an erasure decoder (`RecursionStatement/ErasureDecoder.lean`). The lanes of the first level are the execution's committed columns.
4. **The run.** It runs those columns as leanVM's extractor runs a candidate, at the layout the proof announces, and returns the execution.

leanVM's own extractor list-decodes the first committed word, at a worst-case price of about $2^{82}$ steps at the largest stack. This extractor does not need to search for the errors: the later rounds of the proof show which columns are wrong, so it drops those columns and decodes from the rest.

Every execution the extractor returns has at most $2^{30}$ steps (`extractE_stepCount_le`, `Recursion/Extractor/StepCap.lean`; `extractedStepCap`): the run stops within the step cap of the layout the verifier admits.

## The statement about one proof

`ErasureCore` (`RecursionStatement/Erasure.lean`), proved for the verifier with a second public input (`secondDigestStatementAboutOneProof`):

```lean
def ErasureCore : Prop :=
  ∀ (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof), Accepted V hash perm π →
    (¬ ∃ t, extractE V hash (listIndex hash L) perm π = some t ∧ V.valid t) →
    Unlisted V hash perm L π ∨ Collision V.prog hash L ∨
      BadGroup V hash perm L π ∨ ∃ i, QueryPassAt V hash perm L π i
```

If the verifier accepts and the extractor returns no valid execution, then the run hashed an input outside the list, two listed inputs collide, a group without an opening has bad challenges, or an unsupported codeword passes a level's queries. The hash and the permutation are parameters, so the statement holds under the keyed hash of any seed. Its proof uses that at every level of every proof shape the threshold exceeds $2^\kappa$ and the number of queries (`deployedThresholdsSeparate`).

In the theorem, `Unlisted` and a passing query over an incompletely listed word are excluded by awareness; the other events are wins of the collision and proof-challenge games ([the games](games.md)).

## The tree

The *aggregation extractor* (`aggregationExtractor`, `Recursion/AggregationSoundness.lean`) is the salted tree extractor (`treeProgramOf`, `Recursion/ErasureTree/`) at the node extractor of the salted guest (`nodeExtractorOf`, `Recursion/NodeExtractor/`). Once for the tree it normalizes the output, computes the key's state and builds the index of the list under the keyed hash. Then it walks the tree with a table of the proofs met so far. At a new node it computes the statement's digest under the seed, extracts the node's execution, runs the guest's decoder on it, and visits the decoded children. It outputs the tree's distinct nodes (`saltedTreeExtractorExtracts`, within `saltedTreeBudget`, `RecursionStatement/Salted/TreeProgram.lean`).

On a tree of at most `proofs` distinct nodes and an output of size at most `size`, the tree extractor, the records writer and the records checker together take at most (`extraction_le`, `Recursion/Bounded/Extraction.lean`)

```lean
extractionTime proofs size = (decoderBound + 2 ^ 54) * (proofs + 1) + 3 * 2 ^ 37 * proofs ^ 2 + 2 ^ 17 * size
```

- **A node** costs the guest decoder's $2^{52}$ (`decoderBound`, proved for the salted guest, [the theorem](theorem.md#the-guest)), the node extractor's $2^{54} - 2^{47}$, and less than $2^{41}$ more.
- **The table** of visited nodes, searched 16 times for each node entered, costs less than $3 \cdot 2^{37} \cdot \text{proofs}^2$.
- **The output** costs at most 120,445 steps a unit of size: its normalization, the index of its list, the root statement's digest, the node extractor on the root proof and the checker's walk.

## The node extractor's price

The node extractor (`nodeProgramOf`, with price `nodeBudget`) puts the replay, the backward pass and the run together.

- At an index of at most 125 levels and a proof of size $s$, its price is at most $c + 1589\, s$, with $c \le 2^{54} - 2^{47}$ its price at a proof of size 0 at the largest program (`nodeBudget_le_deep`, `nodeConstDeep_le`).
- Every proof the verifier accepts has size at most 706,579 (`acceptedProofSizeFigure`, `acceptedProofsWithin`): the verifier accepts only if the proof's stream and openings are consumed, and each opening has the commitment's shape (`acceptedProofShape`).
- So on an accepted proof the price is below $2^{54}$.

Its parts, each compiled to the cost machine, proved to compute what the extractor defines, and priced at the largest shape, a stack of $2^{30}$ rows (pinned in `Recursion/Theorems.lean`):

| Part | Price | Theorem |
|---|---|---|
| The erasure decoder of the first level's lanes | $2^{47.1}$ | `erasureDecoderFigures` |
| The inversion of the six committed words, index of 39 levels | $2^{48.2}$ | `erasureMarkedFigures` |
| The backward pass with these inversions | $2^{48.9}$ | `erasureBackwardFigures` |
| The index of the list for Keccak-256 | $3{,}402{,}130$ a listed input | `listedIndexPrice_39` |
| The verifier's phases before the opening | at most $2^{52}$ | `frontFigure` |
| Reading the sizes and the layout; the bus balance | at most $2^{38}$; $2^{50}$ | `readSizesFigure`, `busFigure` |
| The public-input phase for two digests | at most $2^{19}$ | `publicPhaseFigure` |
| The bus's GKR walk; the table phase; the Keccak phase; ring switching | at most $2^{33}$; $2^{29}$; $2^{32}$; $2^{25}$ | `gkrWalkFigure`, `tablePhaseFigure`, `keccakPhaseFigure`, `ringSwitchFigure` |
| The WHIR opening | at most $2^{40}$ | `whirOpeningFigure` |

leanVM's verifier program is written with continuations, so each phase is restated in state-passing form, proved equal to the program's run of the phase, and then compiled.

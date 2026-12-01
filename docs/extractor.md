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

In the theorem, the extractor adds the hash inputs of each proof's own openings to the list (`proofInputs`), so `Unlisted` is proved impossible (`not_unlisted_append_proofInputs`); only a passing query over an incompletely listed word is excluded by awareness, and the other events are wins of the collision and proof-challenge games ([`RecursionStatement/Salted/Games.lean`](../RecursionStatement/Salted/Games.lean), [`Halves.lean`](../RecursionStatement/Salted/Halves.lean)).

## The tree

The extraction of the tree has two programs: a preparation, which asks for the permutation, and the tree extractor, which does not.

**The preparation** (`preparationProgram`, `Recursion/Prepare/`) is an oracle program. It hashes with the sponge: it XORs a block of 136 bytes into the state on the machine and asks for the permutation at the result, one call a block. On the seed and the adversary's output it normalizes the output, then computes the key's state under the seed (two blocks), the keyed digests of the listed inputs of the lengths a Merkle inversion reads (64, 384 and 512 bytes), the digests of the root statement's two claim lists, and the root statement's digest under the seed. Its result is the *prepared output* (`preparedOutput`, `RecursionStatement/Salted/Statement.lean`): the root statement and proof, the key's state, the listed inputs of those lengths with their keyed digests, and the root statement's digest. With its calls answered by Keccak-f it computes the prepared output, within $2700 \cdot s + 300{,}000$ steps besides its calls on an output of size $s$, and it makes at most $\lfloor s/12 \rfloor + 7$ calls (`preparationPrepares`, pinned in `Recursion/Theorems.lean`).

**The aggregation extractor** (`aggregationExtractor`, `Recursion/AggregationSoundness.lean`) is the salted tree extractor (`treeProgramOf`, `Recursion/ErasureTree/`) at the node extractor of the salted guest (`nodeExtractorOf`, `Recursion/NodeExtractor/`). It runs on the seed, a depth and the prepared output. Once for the tree it builds the index of the listed pairs: one merge sort by digest and length, which merges the entries of equal keys, into one sorted array (`buildIndex`, `Recursion/ErasureCost/Build.lean`). A lookup in it is one binary search, and it answers as leanVM's preimage index of the same pairs (`preimageIn_buildIndex`). Then the extractor walks the tree in preorder and stops after `proofs` nodes. At the root it takes the statement's digest from the prepared output and checks the root proof's opening shape; at every other node it computes the digest of the statement with the node count its parent gives it, under the seed, on the machine. At each node it computes the keyed hash inputs of the proof's own openings (at most 67,584 inputs, `proofInputs`), merges a small per-proof index with the tree's index for that node's lookups, extracts the node's execution, runs the guest's decoder on it, and goes on to the decoded children, each with its count from the decoding. It outputs the nodes entered together with the opening inputs beside the tree for the records writer (`saltedTreeExtractorExtracts`, within `saltedTreeBudget`, `RecursionStatement/Salted/TreeProgram.lean`).

The walk keeps no table of the nodes it has met. A node's count is one more than the sum of its children's counts, and every count is at least 1 ([the salted leanVM](protocol.md#the-node-relation-and-the-guest)). So if each of the first $n$ nodes of the walk has a decoding that satisfies the node relation with the statement and the count its parent gave it, with $n$ the root's count, then the tree has at most $n$ nodes and the walk has entered all of them (`length_le_of_explained`, `Recursion/Salted/Tree.lean`). Otherwise a node among those entered has no valid execution or is not as its parent declared, and its records win a game (`event_wins`, [`Recursion/Bounded/Event.lean`](../Recursion/Bounded/Event.lean)). The stop after `proofs` nodes bounds the walk's time on every run, also when a collision lets a node's own decoding declare a larger count than its parent gave it (`walkFrom`, `walkFrom_eq`, `Recursion/ErasureTree/Walk.lean`).

For a walk of at most `proofs` nodes and an output of size at most `size`, the preparation's steps besides its calls, the tree extractor, the records writer and the records checker together take at most (`extraction_le`, `Recursion/Bounded/Extraction.lean`)

```lean
extractionTime proofs size =
  (decoderBound + 2 ^ 51 - 2 ^ 47) * proofs + sizeUnitPrice (indexLevels size) * size
```

- **A node** costs the guest decoder's $2^{51}$ (`decoderBound`, proved for the salted guest in [`Recursion/GuestCorrect.lean`](../Recursion/GuestCorrect.lean)), the node extractor's $2^{51} - 2^{49}$, and the rest of its share — computing the proof's opening inputs ($2^{36}$, `proofInputsNodePrice`), the digests of its children's statements, and a step of the walk of at most 2,800 steps (`walkStepPrice`) — within $2^{51} - 2^{47}$ together. So the walk costs at most `proofs` times a node.
- **The output** costs `sizeUnitPrice D` $= \lfloor (210 D + 11{,}858)/128 \rfloor + 4{,}900$ steps a unit of size, where the index has at most $2^D$ entries, $D = \lfloor \log_2(\text{size} + 2) \rfloor + 1$ (`indexLevels`). The first part is a listed input's share of the index, counted at one listed input for each 128 units of size (an input the index enters has size at least 130): 210 steps for each level of the merge sort, and 11,858 for its key and the merge of equal keys' entries (`buildIndexPrice`). The 4,900 are the preparation's steps (at most 2,700, `preparationPrice_le`), the node extractor on the root proof (1,590), the root opening-shape check (20), and the checker's walk (576). At a size of at most $2^{99}$ this is at most 5,156 (`sizeUnitPrice_le`).

The preparation's calls are not in the extraction time. In the reduction's time each of them costs the price of a call `c` (`reductionTime`, [`Recursion/Bounded/Event.lean`](../Recursion/Bounded/Event.lean)).

## The node extractor's price

The node extractor (`nodeProgramOf`, with price `nodeBudget`) puts the replay, the backward pass and the run together.

- At an index of at most $2^{125}$ entries and a proof of size $s$, its price is at most $k + 1590 \cdot s$, with $k \le 2^{51} - 2^{49}$, about $2^{50.57}$, its price at a proof of size 0 at the largest program (`nodeBudget_le_deep`, `nodeConstDeep_le`).
- The run of the extracted execution is priced at the step cap of the layout the verifier admits, at most $2^{30}$ (`replayS_stepCap`, `Recursion/NodeExtractor/NodeFacts.lean`; `stepCap_le_of_buildLayout`, `Recursion/Extractor/StackCap.lean`), at leanVM's price of a step of its runner (`runWithTables_cost`): $(\text{runnerStepPrice} + 41) \cdot 2^{30}$ and the memory image, about $2^{48.6}$ (`extractedRunPrice`).
- Every proof the verifier accepts has size at most 706,579 (`acceptedProofSizeFigure`, `acceptedProofsWithin`): the verifier accepts only if the proof's stream and openings are consumed, and each opening has the commitment's shape (`acceptedProofShape`).
- So on an accepted proof the price is below $2^{51} - 2^{48}$.

Its parts, each compiled to the cost machine, proved to compute what the extractor defines, and priced at the largest shape, a stack of $2^{30}$ rows (pinned in `Recursion/Theorems.lean`):

| Part | Price | Theorem |
|---|---|---|
| The erasure decoder of the first level's lanes | $2^{47.1}$ | `erasureDecoderFigures` |
| A lookup in an index of at most $2^{39}$ entries | 7,111 | `erasureMarkedFigures` |
| The inversion of the six committed words, through that index | $2^{45.1}$ | `erasureMarkedFigures` |
| The backward pass with these inversions | $2^{47.8}$ | `erasureBackwardFigures` |
| The verifier's phases before the opening | at most $2^{52}$ | `frontFigure` |
| Reading the sizes and the layout; the bus balance | at most $2^{38}$; $2^{50}$ | `readSizesFigure`, `busFigure` |
| The public-input phase for two digests | at most $2^{19}$ | `publicPhaseFigure` |
| The bus's GKR walk; the table phase; the Keccak phase; ring switching | at most $2^{33}$; $2^{29}$; $2^{32}$; $2^{25}$ | `gkrWalkFigure`, `tablePhaseFigure`, `keccakPhaseFigure`, `ringSwitchFigure` |
| The WHIR opening | at most $2^{40}$ | `whirOpeningFigure` |

The index of $N \le 2^D$ listed pairs, built once for the tree, costs at most $N (210 D + 11{,}858) + 58$ (`setupCompiled`).

leanVM's verifier program is written with continuations, so each phase is restated in state-passing form, proved equal to the program's run of the phase, and then compiled.

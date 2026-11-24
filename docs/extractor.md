# The extractor

The program that recovers a tree of proofs and witnesses from the adversary's output: what it does for one proof and for the tree, its statement about one proof, and its proved prices. The [README](../README.md) gives the summary. Prices are steps of leanVM's cost machine.

In short: for one proof, the extractor replays the verifier, looks up every hash in the list read off the adversary's calls, and decodes the committed execution from the columns it finds there. For the tree, it does this at the root, reads the children from the decoded witness, and repeats.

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

The extraction of the tree has three programs: a preparation, which asks for the permutation, a record reader, which reads the list off the record of the adversary's calls, and the tree extractor. The reader and the tree extractor make no calls.

**The preparation** (`preparationProgram`, `Recursion/Prepare/`) is an oracle program. It hashes with the sponge: it XORs a block of 136 bytes into the state on the machine and asks for the permutation at the result, one call a block. On the seed and the adversary's output, a root statement, a root proof and a DA root, it normalizes the output, then computes the key's state under the seed (two blocks), the digests of the root statement's two claim lists, and the root statement's digest under the seed. Its result is the *prepared root* (`preparedRoot`, `RecursionStatement/Salted/Statement.lean`): the root statement and proof, the key's state and the root statement's digest. With its calls answered by Keccak-f it computes the prepared root, within $2700 \cdot s + 300{,}000$ steps besides its calls on an output of size $s$, and it makes at most $\lfloor s/12 \rfloor + 7$ calls (`preparationPrepares`, pinned in `Recursion/Theorems.lean`).

**The record reader** (`readerProgram`, `Recursion/Record/`) runs on the prepared root and the record, each forward call with its answer. It reads the list off the record (`recordList`, [the games](games.md#awareness)) and builds the list's index, without asking for the permutation: the record's answers are the permutation's (`recordedRunRecords`), so a chain's last answer gives the listed input's keyed digest. For each forward call it computes the answer's capacity as a 512-bit key, sorts the table of answers by that key bottom-up, keeping the first call of each key, finds the call's parent, the call whose answer has the capacity of its input, by one binary search, follows the parent pointers back to the key's state for at most four blocks, reads the input off the absorbed lanes, a node of 64 bytes or a leaf of 384 or 512, and takes its digest from the last answer. The index is one merge sort by digest and length, which merges equal keys' entries; on the list's distinct inputs it is the index built in one go (`buildIndex`, `recordIndexFast`), and a lookup in it is one binary search that answers as leanVM's preimage index (`IsListIndex`). Its result is the *prepared output* (`preparedOutput`): the prepared root with the index, and the list. On a record of $N$ entries, $N + 2 \le 2^D$, it takes at most `readCallPrice D` $= 350 D + 13{,}380$ steps a recorded call and `readFixedPrice D` $= 40 D + 500$ (`recordReaderCompiled`). Of a call's steps, the index's entry takes $210 D + 60$.

**The aggregation extractor** (`aggregationExtractor`, `Recursion/AggregationSoundness.lean`) is the salted tree extractor (`treeProgramOf`, `Recursion/ErasureTree/`) at the node extractor of the salted guest (`nodeExtractorOf`, `Recursion/NodeExtractor/`). It runs on the seed, a depth and the prepared output, and looks the listed inputs up in the prepared output's index. It walks the tree. At the root it takes the statement's digest from the prepared output; at every other node it first looks the node up among the nodes met so far, and at a new node it computes the statement's digest under the seed on the machine. It extracts the node's execution, runs the guest's decoder on it, and visits the decoded children. It outputs the tree's distinct nodes (`saltedTreeExtractorExtracts`, within `saltedTreeBudget`, `RecursionStatement/Salted/TreeProgram.lean`).

The nodes met so far are kept twice: in the list that the extractor outputs, and as keys in a sorted map, leanVM's `SortedMap`, whose levels number at most $\log_2$ of the nodes and one, and which a lookup searches by one binary search a level (`visitIn`, `Recursion/ErasureTree/Seen.lean`). A node's key (`nodeKey`) is a list of naturals: its level, then the parts of its statement and its proof in order, each list's elements after a `1` and the list ended by a `0`. The encoding of each part is prefix-free, so the key determines the node (`nodeKey_inj`), and the walk with the sorted map outputs the same list as the walk that searches the list (`walkFromIn_eq`, pinned as `nodeSetWalk`).

On a tree of at most `proofs` distinct nodes, an index of at most $2^{125}$ entries and an output of size at most `size`, the preparation's steps besides its calls, the record reader's fixed part, the tree extractor and the records writer together take at most (`extraction_le`, `Recursion/Bounded/Extraction.lean`)

```lean
extractionTime proofs size =
  (decoderBound + 2 ^ 51 - 2 ^ 47) * proofs + 4289 * size
```

- **A node** costs the guest decoder's $2^{51}$ (`decoderBound`, proved for the salted guest, [the theorem](theorem.md#the-guest)), the node extractor's $2^{51} - 2^{49}$, 16 visits of its children, and less than $2^{41}$ more. The root costs 17 visits instead of 16 and otherwise at most what another node costs, so the tree costs at most `proofs` times a node.
- **A visit** computes the node's key, looks it up in the sorted map and, at a new node, inserts it: at most $2^{44}$ steps in a tree of fewer than $2^{92}$ nodes (`visitPrice_le`). An insertion is paid by leanVM's potential for the sorted map's merges (`carrySeen_amortized`).
- **The output** costs 4,289 steps a unit of size: the preparation's steps (at most 2,700, `preparationPrice_le`) and the node extractor on the root proof (1,589).

The preparation's calls and the reader's steps a recorded call are not in the extraction time. In the reduction's time each of the preparation's calls costs the price of a call `c`, and each recorded call `readCallPrice D` ([the theorem](theorem.md#the-work)).

## The node extractor's price

The node extractor (`nodeProgramOf`, with price `nodeBudget`) puts the replay, the backward pass and the run together.

- At an index of at most $2^{125}$ entries and a proof of size $s$, its price is at most $k + 1589\, s$, with $k \le 2^{51} - 2^{49}$, about $2^{50.57}$, its price at a proof of size 0 at the largest program (`nodeBudget_le_deep`, `nodeConstDeep_le`).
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

The index of $N$ listed inputs read off the record, at most $2^D$, costs at most $N (210 D + 60) + 30$ (`recordIndexFast`), against $N (210 D + 11{,}858) + 28$ for the index of a list with its digests computed (`buildIndexPrice`).

leanVM's verifier program is written with continuations, so each phase is restated in state-passing form, proved equal to the program's run of the phase, and then compiled.

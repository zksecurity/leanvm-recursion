# Reading the code

Statements and proofs are kept apart, as in leanVM's formalization. `RecursionStatement/` contains definitions and end statements and reads top-down. `Recursion/` contains the proofs, and its last files check the end theorems against their statements. The end statements at the node extractor program are in `Recursion/NodeExtractor/`, because that program is defined there.

Statements:

| Where | What |
|---|---|
| `RecursionStatement/Salted/Hash.lean` | The salt, the seed, the keyed hash, the three seedings and the salted digests. |
| `RecursionStatement/Salted/Node.lean` | The salted node relation, the salted guest and its correctness. |
| `RecursionStatement/Salted/Tree.lean` | The outer verifier for a salt, the salted tree, what it holds, distinct nodes, and awareness. |
| `RecursionStatement/Salted/Games.lean`, `Generic.lean`, `Checks.lean` | The four local games, with the answers of Keccak as parameters, and the challenger's checks with their evaluations. |
| `RecursionStatement/Salted/Program.lean` | The bit length of a program, shifted programs, and the records writer. |
| `RecursionStatement/Salted/Statement.lean` | The records of the tree, the tree extractor as a program, the reduction, and the theorem with its hypothesis on Keccak written out. |
| `RecursionStatement/Salted/TreeProgram.lean`, `ExtractorCost.lean`, `Figures.lean` | The node extractor, the guest decoder's bounds, the salted tree extractor's budget and the end statement with a node extractor; the prices of the tree extractor's parts; the figures. |
| `RecursionStatement/SecondDigest/` | The verifier with a second public digest, its seeding and its certificate. |
| `RecursionStatement/Extractor.lean`, `Erasure.lean` | The erasure-decoding extractor, and its statement about one proof with its events and densities. |
| `RecursionStatement/ErasureDecoder.lean`, `ErasureCost.lean` | The erasure decoder, and the prices of the extractor's parts. |
| `RecursionStatement/BadChallenges.lean`, `Events.lean` | Bad challenges on a boundary, and the events of one proof. |
| `RecursionStatement/Salted/Ideal.lean`, `Preset.lean`, `Advice.lean`, `RecursionStatement/Advice.lean` | The local games against an ideal permutation: without advice, from preset edges, and against advice, with the transfer. |
| `RecursionStatement/Salted/Awareness.lean` | Awareness against an ideal permutation at the chain reading of the adversary's queries. |
| `RecursionStatement/Doom.lean`, `RecursionStatement/Doom/` | leanVM's doom, computed with Keccak's two twelve-round segments as parameters. |
| `RecursionStatement/Seg/`, `Split.lean`, `SplitGuest.lean`, `RootGuard.lean` | The evidence for leanVM's verifier with one public digest: the doom at two segment functions, the split permutation, and the root absorbed before the challenges. |

Proofs:

| Where | What |
|---|---|
| `Recursion/Theorems.lean`, `Recursion/IdealTheorems.lean` | The end theorems, checked against their statements, with the axiom checks. |
| `Recursion/Salted/` | The salted node and tree, the records, the writer, the bit length, the reduction and the theorem. |
| `Recursion/Salted/Ideal/`, `Preset/`, `Advice.lean`, `Recursion/Advice/`, `Recursion/Rpm/`, `Recursion/Rom/` | The local games against an ideal permutation, and the transfer to advice. |
| `Recursion/Salted/Chain/` | Awareness at the chain reading against an ideal permutation. |
| `Recursion/NodeExtractor/` | The verifier's phases in state-passing form, compiled and priced; the node extractor program and its price; the size of an accepted proof; the end statement at the node extractor program and its figures. |
| `Recursion/ErasureTree/`, `Recursion/TreeProgram/` | The salted tree extractor program, its budget, the end statement with a node extractor, and the figures at any node extractor within their bounds. |
| `Recursion/SecondDigest/`, `LeanVmSecondDigest/` | The verifier with a second public digest: its program, its phase, its certificate and its densities. |
| `Recursion/Extractor/`, `Recursion/Density/` | The erasure-decoding extractor's statement about one proof, its densities and its bad sets on larger lists. |
| `Recursion/Decoder/`, `Recursion/ErasureCost/` | The erasure decoder's correctness, and the compiled parts of the backward pass with their prices. |
| `Recursion/Doom/` | The computed doom decides leanVM's doom. |
| `Recursion/Seg/`, `Recursion/Split/`, `Recursion/RootGuard.lean` | The evidence for leanVM's verifier with one public digest. |

Documents:

| Where | What |
|---|---|
| `docs/games.md` | The four local games and awareness in detail, with the argument for each assumption. |
| `docs/report.pdf`, `docs/report.tex` | A short report in the style of a paper. |
| `notes/` | Research and design notes written by LLM agents during the work. They are not maintained with the code. |

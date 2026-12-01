# Reading the code

`RecursionStatement/` holds definitions and statements and reads top-down; `Recursion/` holds the proofs. The salted hashing and the guest are on the pinned fork branch of leanVM (`mitschabaude-bot/leanVM`, `zks/salted`), under `formal/lean_vm/LeanVM/`. Most definitions take a general salted guest and end in `For`; the end theorem's names are these at the salted guest.

## The end files

| Where | What |
|---|---|
| `Recursion/AggregationSoundness.lean` | `aggregationSoundness`, `aggregationSoundnessExact`, `aggregationFigures`, `aggregationExtractor`, `extractorBits`, `aggregationWork`. |
| `RecursionStatement/AggregationSoundness.lean` | The names the theorem shows, at the salted guest: the games, the advantages, `KeccakAsHardAsRandom`, `KeccakHalvesAsHardAsRandom`, the output and the event. |
| `Recursion/IdealTheorems.lean` | The end theorems and the results against a random permutation, with their axioms checked. |
| `Recursion/Theorems.lean` | The other pinned results (extractor, prices, verifier with a second public input, evidence), with their axioms checked. |

## Statements

| Where | What |
|---|---|
| `RecursionStatement/Salted/OracleProgram.lean` | Permutations, oracle programs at a price of a call, their run and output. |
| `RecursionStatement/Salted/Comparison.lean` | `Game`, three of the four games (`collisionGameFor`, `batchingGameFor`, `membershipGameFor`), the checked output, `Game.advantageFor`, `𝔼[f \| …]`, `KeccakAsHardAsRandomFor`; the local games on whole records (`LocalGame`), `IdealAdversary`, `LocalGame.idealAdvantage`. |
| `RecursionStatement/Salted/Halves.lean` | Games over a pair of permutations: queries to the pair and their prices (`PairQuery`, `pairAnswer`, `pairPrice`), `PairGame`, the checked output, `PairGame.advantageFor`, `𝔼[T \| …]`, `KeccakHalvesAsHardAsRandomFor`; the proof-challenge game (`proofGameFor`, `WinsProofAt`). |
| `RecursionStatement/Salted/Games.lean`, `Generic.lean`, `Checks.lean` | The games' records and checks, and the counts of checking evaluations (`seedEvaluations`, `Records.evaluations`). |
| `RecursionStatement/Salted/Event.lean` | The adversary's output, the extracted tree, `RootAcceptedFor`, `AwareFor`, `WitnessesExtractedFor`. |
| `RecursionStatement/Salted/Tree.lean` | The outer verifier for a salt and the tree extracted to a depth. |
| `RecursionStatement/Salted/TreeProgram.lean`, `ExtractorCost.lean` | The node extractor, `SaltedGuest.Correct`, `extractedStepCap`, `decoderBound`, the tree extractor's budget and the prices of its parts, among them the index of the listed pairs (`listIndexPrice`). |
| `RecursionStatement/Salted/Statement.lean`, `Program.lean` | The prepared output, the reduction and its bits (`oracleReductionBits`), its records writer and checker, `birthday`, `storedData` and the bounds against a random permutation. |
| `RecursionStatement/Salted/Ideal.lean`, `Preset.lean`, `Advice.lean`, `RecursionStatement/Advice.lean` | The games against a random permutation, and the transfer to stored bits. |
| `RecursionStatement/QueryCost.lean` | `QueryCostThenAtMost`: queries and a cost of the result, together at most a bound on every path. |
| `RecursionStatement/Salted/Awareness.lean` | Awareness against a random permutation, with the list read off chains of queries. |
| `RecursionStatement/SecondDigest/Seeded.lean` | The verifier with a second public input as the extractor sees it. |
| `RecursionStatement/Extractor.lean`, `Erasure.lean`, `ErasureDecoder.lean`, `ErasureCost.lean` | The extractor for one proof, its statement about one proof, the erasure decoder, and the prices of the extractor's parts, among them a lookup in an index of one level (`lookupPrice`) and the index built in one go (`buildIndexPrice`). |
| `RecursionStatement/Events.lean`, `BadChallenges.lean` | The events of one proof, and bad challenges. |
| `RecursionStatement/Aggregation.lean` | The batching and membership errors. |
| `RecursionStatement/Doom.lean`, `Doom/`, `SecondDigest/Doom.lean`, `Seg/`, `Split.lean`, `SplitGuest.lean`, `SplitSalted.lean`, `RootGuard.lean` | Doom with Keccak's two segments as parameters, for leanVM's verifier with one public input and for the salted verifier with two; the pair of Keccak-f's two halves (`keccakHalves`, `Seg/Test.lean`); the model of two random halves; the proof-challenge game against a random pair with stored data (`SaltedSplitStoredBound`); and roots absorbed before challenges. |

On the fork branch:

| Where | What |
|---|---|
| `LeanVM/Salted/Hash.lean` | The salt, the seed, the keyed hash, the three sponge seedings and the salted digests. |
| `LeanVM/Salted/Node.lean` | The salted node relation, `SaltedGuest` and `SaltedGuest.KnowledgeSound`. |
| `LeanVM/Salted/ProgramCode.lean` | `MachineProgram.bits`, a program's length in bits. |
| `LeanVM/SecondDigest/` | The verifier with a second public input, its public-input phase and its certificate. |
| `LeanVM/SaltedGuest/EndDecoder.lean`, `EndCorrect.lean` | The salted guest with its compiled decoder, and its correctness. |
| `LeanVM/Protocol/Keccak/Perm.lean` | Keccak-f's two segments of twelve rounds as permutations of the state (`keccakSegmentPerm`). |

## Proofs

| Where | What |
|---|---|
| `Recursion/Bounded/` | The end theorem's proof: the reduction (`Forward.lean`, `Simulation.lean`), its time (`Event.lean`, `Extraction.lean`) and bits (`Bits.lean`), the average (`Average.lean`, `IdealRun.lean`), the ideal bounds (`IdealBounds.lean`), the proof-challenge game over Keccak-f's halves and against a random pair (`HalvesEvent.lean`, `Halves.lean`, `HalvesBound.lean`), the work and the assembly (`Assembly.lean`), the forms for a general correct guest (`Soundness.lean`). |
| `Recursion/GuestCorrect.lean` | `saltedGuest_correct`, from the fork. |
| `Recursion/Salted/` | The salted tree and its records; proof opening inputs (`ProofInputs.lean`) and compatibility with two-premise awareness (`PlainAware.lean`); the rest of an oracle program's run (`Continues.lean`); the games against a random permutation (`Ideal/`, `Preset/`, `Proof/`, `Advice.lean`); awareness at the chain reading (`Chain/`). |
| `Recursion/Advice/`, `Recursion/Rpm/`, `Recursion/Rom/` | The transfer to stored bits, and the random-permutation model's logs; leanVM's transfer to the random-oracle model with one bound on each run's queries and checking (`Rpm/Joint.lean`). |
| `Recursion/QueryCost.lean` | `QueryCostThenAtMost` through binds, maps and simulations. |
| `Recursion/NodeExtractor/` | The verifier's phases in state-passing form, compiled and priced; the per-proof opening index (`ProofIndexC.lean`, `ProofIndexCost.lean`); the node extractor and its price; the size of an accepted proof. |
| `Recursion/Prepare/` | The preparation as an oracle program: the sponge with a call for each block, the hashing of a list, the program, its value at Keccak-f (`preparedWith_keccakF`), its price and its calls (`preparationPrice_le`, `preparationCalls_le`). |
| `Recursion/KeccakPrice/` | A program for Keccak-f[1600] on the cost machine, that it computes `keccakF1600` (`keccakFProgram_computes`) and its price, at most 13,196 steps (`keccakFProgram_price`), for one program without tables. |
| `Recursion/ErasureTree/`, `Recursion/TreeProgram/` | The salted tree extractor as a program on the prepared output, its parts (including `ProofInputsDef.lean`, `ProofInputsC.lean`, `ProofInputsCost.lean`) and their prices. |
| `Recursion/Extractor/`, `Recursion/Density/`, `Recursion/SecondDigest/` | The extractor's statement about one proof, its step cap, accepted proof shapes (`SecondDigest/Shape.lean`), and the shares of bad challenges for the verifier with a second public input. |
| `Recursion/Decoder/`, `Recursion/ErasureCost/` | The erasure decoder's correctness, and the compiled backward pass with its prices. |
| `Recursion/ErasureCost/Build.lean`, `BuildCost.lean` | The index built in one go: a merge sort of the listed pairs into one sorted array, its answers (`buildIndex_getD`, `preimageIn_buildIndex`), its shape (`oneLevel_buildIndex`) and its price. |
| `Recursion/Doom/`, `Recursion/Seg/`, `Recursion/Split/`, `Recursion/RootGuard.lean` | Doom at any two segments, the model of two random halves and the proof-challenge game's bound in it, with values fixed in advance and with stored data; roots absorbed before challenges. |

`notes/` holds research and design notes written by LLM agents during the work; they are not maintained with the code.

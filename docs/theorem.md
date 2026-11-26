# The theorem, piece by piece

The end theorem with every name it shows, the model of computation, the exact form of the bound and the figures. The [README](../README.md) gives the summary.

## The statement

`aggregationSoundness`, in `Recursion/AggregationSoundness.lean`:

```lean
/-- Keccak-f is at most twice as easy as the average permutation in `game`, up to `2^-200`,
for programs of the same running time and length of at most `2^64` bits, at `c` steps a call. -/
def KeccakAsHardAsRandom (c : ℕ) (game : Game) : Prop :=
  ∀ time bits : ℕ, bits ≤ 2 ^ 64 →
    game.advantage c keccakF time bits ≤ 2 * 𝔼[f | game.advantage c f time bits] + 2⁻¹ ^ 200

/-- The same for a game over a pair of permutations, in which Keccak-f's two halves are compared
with the average pair. -/
def KeccakHalvesAsHardAsRandom (c : ℕ) (game : PairGame) : Prop :=
  ∀ time bits : ℕ, bits ≤ 2 ^ 64 →
    game.advantage c keccakHalves time bits ≤ 2 * 𝔼[T | game.advantage c T time bits] + 2⁻¹ ^ 200

theorem aggregationSoundness (c : ℕ) (hc : 32 ≤ c)
    (hCollision : KeccakAsHardAsRandom c collisionGame)
    (hProof : KeccakHalvesAsHardAsRandom c proofGame)
    (hBatching : KeccakAsHardAsRandom c batchingGame)
    (hMembership : KeccakAsHardAsRandom c membershipGame)
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : (time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size ≤ 2 ^ 88)
    (hBits : A.bits ≤ 2 ^ 63) :
    Pr[salt | ∃ output ∈ A.output c keccakF salt time,
        RootAccepted salt output ∧ Aware salt output ∧
        output.nodeCount ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted salt output] ≤
      ((time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size) * 2⁻¹ ^ 125
```

In words: fix a price `c` of at least 32 steps for a call to the permutation, and suppose that Keccak-f is, in each of four small games, at most twice as easy to beat as an average permutation at that price, up to $2^{-200}$, for programs of at most $2^{64}$ bits; in the proof-challenge game, Keccak-f's two halves as an average pair of permutations. Take any program `A` of at most $2^{63}$ bits that runs for at most `time` steps and outputs an aggregated proof with a list of hash inputs, and draw the salt at random. Then the following is unlikely: the outer check accepts the output, the list covers what the proofs rely on, the root declares at most `proofs` proofs, and still the extractor does not find a valid signature for some claim, or the data for the DA root. Its probability is at most the last line: $2^{-125}$ for each Keccak evaluation the adversary can afford, `time / c`, and terms for the extractor's own work.

The theorem is about one aggregation program, the salted guest, which is fixed inside these names. Each name is the definition for a general guest (its name ending in `For`) at the salted guest, in `RecursionStatement/AggregationSoundness.lean`. Likewise the theorem is the form for a general correct guest (`aggregationSoundness_of_correct`, `Recursion/Bounded/Soundness.lean`) at the salted guest.

## The names

| Name | Meaning | Defined in |
|---|---|---|
| `Permutation`, `keccakF` | A function of Keccak's 1600-bit state; Keccak-f[1600] is one. | `RecursionStatement/Salted/OracleProgram.lean` |
| `OracleProgram` | A program of leanVM's cost machine that may ask for the permutation ([below](#the-model-of-computation)). | same |
| `c` | The price of a call: the steps one call to the permutation costs a program ([below](#the-model-of-computation)). | same (`callPrice`) |
| `A.bits` | The length of the program's binary encoding, in which every number of the program is written out (`MachineProgram.bits`). | fork, `LeanVM/Salted/ProgramCode.lean` |
| `A.output c f salt time` | The program run on the salt and its seed, with its calls answered by `f` at `c` steps each; its result parsed, if the run takes at most `time` steps, and nothing otherwise. | `RecursionStatement/Salted/OracleProgram.lean` |
| `Pr[salt \| E]` | The probability that a uniformly random 256-bit salt has the property `E`. | |
| `output` | An `AdversaryOutput`: a root statement, its node count, a root proof, a list of hash inputs, a DA root if any, and `output.size`, the size of the output value (one for each constructor, array and closure, and one for each 64-bit limb of a number). | `RecursionStatement/Salted/Event.lean` |
| `RootAccepted salt output` | The outer check of an aggregated proof, with $\sigma$ the salt's seed. Four things hold: the node count is positive; the verifier accepts the root proof, with the digest of the root statement and its node count and $\sigma$ as its two public inputs and all hashing under $\sigma$; the claim about the bytecode that the statement leaves to the outer verifier holds of the guest's bytecode; and the statement's DA digest is the one the outer verifier expects for the DA root. | same |
| The extracted tree | Built from the root statement and proof downwards. At a node, the extractor recovers an execution from the node's proof and the list ([the extractor](extractor.md)), and the guest's decoder reads the node's witness from that execution. The witness names the children and their node counts, which are treated in the same way, at every depth. A node is its level, statement, node count and proof. | same, `RecursionStatement/Salted/Tree.lean` |
| `Aware salt output` | The list covers what the proofs rely on. At every node of the extracted tree, the verifier still accepts when the hash answers only the listed inputs; and at every level at which an unsupported codeword passes the queries, the list holds every column of the level's committed word ([the games](games.md#awareness)). | `RecursionStatement/Salted/Event.lean` |
| `output.nodeCount` | The node count the root is accepted with: the number of proofs the root declares for its tree. A node's count is one more than the sum of its children's ([the salted leanVM](protocol.md#the-node-relation-and-the-guest)), so the extracted tree has at most that many nodes unless a node is not as its parent declared. | same |
| `WitnessesExtracted salt output` | Every leanXMSS and leanSPHINCS claim of the root statement has, at some node, a raw signature that verifies; and for a DA root, some node's matrix opens the claim derived from the root, with Reed–Solomon codewords as rows. | same |
| `Game`, `collisionGame`, `batchingGame`, `membershipGame` | What a game is, and three of the four games ([the games](games.md)). | `RecursionStatement/Salted/Comparison.lean`, `RecursionStatement/AggregationSoundness.lean` |
| `PairGame`, `proofGame` | A game over a pair of permutations (`PermutationPair`), with the parts of a `Game` and a pair in the place of `f`, and the fourth game, the proof-challenge game ([the games](games.md#over-a-pair-of-permutations)). | `RecursionStatement/Salted/Halves.lean`, `RecursionStatement/AggregationSoundness.lean` |
| `game.advantage c f time bits` | The best probability of winning a game against `f` at `c` steps a call ([the games](games.md#the-hypotheses)). | same |
| `KeccakAsHardAsRandom c game` | The hypothesis on Keccak for one game, shown above. | `RecursionStatement/AggregationSoundness.lean` |
| `𝔼[f \| X]` | The average of `X` over all permutations of the 1600-bit state. | `RecursionStatement/Salted/Comparison.lean` |
| `keccakHalves` | The pair `(U, V)` of Keccak-f's two halves as permutations of the state: `U` is its first twelve rounds and `V` its last twelve, so `V ∘ U` is Keccak-f (`keccakHalvesPerm`). | `RecursionStatement/Seg/Test.lean` |
| `game.advantage c T time bits`, for a `PairGame` | The best probability of winning the game against the pair `T`, for programs that may ask for `V ∘ U` at `c` steps and for `U` or `V` alone at $\lfloor (c + 1)/2 \rfloor$ ([the games](games.md#over-a-pair-of-permutations)). | `RecursionStatement/Salted/Halves.lean`, `RecursionStatement/AggregationSoundness.lean` |
| `𝔼[T \| X]` | The average of `X` over all pairs `T` of permutations of the 1600-bit state (`pairAverage`). It is written like the average over permutations, and the type of the bound variable decides which is meant. | `RecursionStatement/Salted/Halves.lean` |
| `KeccakHalvesAsHardAsRandom c game` | The hypothesis on Keccak-f's halves for one game over a pair, shown above. | `RecursionStatement/AggregationSoundness.lean` |

## The model of computation

An oracle program is a program of leanVM's cost machine, the machine on which leanVM's own extractor and decoders are written and priced.

- **A run** is a sequence of rounds. A round is a run of the machine and ends with a value: the result, or a call. A call is a query, forward or backward at a state, and a continuation. A forward query at $x$ is answered with $f(x)$, a backward query at $y$ with a preimage of $y$ under $f$. The next round applies the continuation to the answer.
- **A step** is the machine's unit of price. A round costs its price on the machine, which is at least one step. A call costs `c` steps, the price of a call, and one step for each value its continuation captures, which is what the machine charges for applying a closure (`continueRun`). So each call costs a program at least `c + 1` steps, and a program of `time` steps makes at most `time / (c + 1)` calls.
- **The price of a call** `c` is a parameter of the model. `aggregationSoundness` holds at every `c` from 32 on, `aggregationSoundnessExact` at every `c` from 1 on. Nothing is assumed about what an evaluation of Keccak-f costs on the machine: a program that computes it pays the machine's price for it. Read as a statement about all computations, the theorem at a price `c` assumes that no program of at most $2^{64}$ bits computes Keccak-f on the machine in fewer than `c` steps. Nothing proves a lower bound on that cost. `keccakFProgram`, one program without tables, is proved to take at most 13,196 steps (`keccakFProgram_price`). The machine charges one step for a literal array whatever its size, and one step for reading an entry of an array (`.literal`, `.arrayGet` in leanVM's `Statement/CostMachine.lean`), so a program with tables, for instance for the 64-bit rotations, can take fewer. The [README](../README.md#the-assumptions-about-keccak) says what a choice of `c` means.
- **The input** is the salt and its seed, computed with `f`. The run does not pay for the seed; in a game, the check counts its evaluations.
- **In a game**, a program's output counts only if the run's steps and `c` steps for each evaluation of checking the output are together at most `time` (`checkedOutputFor`, `RecursionStatement/Salted/Comparison.lean`). So on every run whose output counts, the program's calls and the evaluations of checking its output are together at most `time / c`.

In the proof-challenge game a program may also ask for one half of a pair of permutations, at $\lfloor (c + 1)/2 \rfloor$ steps, so that both halves cost at least a call (`pairPrice`). The adversary of the end theorem asks only for Keccak-f.

The same programs, with the same two resources `time` and `bits` and the same `c`, run against Keccak-f and against a random permutation. Programs are deterministic: by averaging over coins, this covers randomized adversaries whose random tape fits in the bit bound, and PRG-seeded randomness unconditionally.

## The range hypothesis and the length

`hWork` lets the exact bound be rounded to one line (`exact_le_line`, `Recursion/Bounded/Assembly.lean`). It keeps the work at most $2^{94}$ (`aggregationWork_le`), small enough that the `birthday` term, quadratic in the work, fits in the rounding. It keeps the number of proofs at most $2^{63}$: a node count enters a statement's digest as a power of a generator of order $2^{64} - 1$, so only below that order does the digest fix the count. It also keeps the size small enough that a unit of size costs the extraction at most 5,158 steps (`sizeUnitPrice_le`).

`hBits` keeps the reduction within the $2^{64}$ bits of the hypotheses on Keccak. The reduction has at most `A.bits + extractorBits + 439` bits, and `extractorBits` is at most $2^{47}$ (`extractorBits_le`), so an adversary of at most $2^{63}$ bits gives a reduction of at most $2^{64}$. It also keeps the `storedData` term within the rounding.

The rounding also uses `c ≥ 32`, and that the salted guest's seed takes at most $2^{21}$ evaluations (`seedEvaluations_saltedGuest`), which the term in `proofs` absorbs. At `proofs = 0` the event is empty, because an accepted root has a positive node count (`event_empty_of_zero`).

## The exact theorem

`aggregationSoundnessExact` holds at every `c ≥ 1`, with the same four hypotheses on Keccak at `c` and the same event, with `hWork : aggregationWork c time proofs size ≤ 2 ^ 88` and `hBits : A.bits ≤ 2 ^ 63`. Its bound is

```lean
4 * work * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 320 * birthday work + 2 ^ 48 * storedData (A.bits + extractorBits) work
```

with `work = aggregationWork c time proofs size` ([below](#the-work)). Its terms:

- **The share of bad challenges.** $2^{-128}$ is the share of bad challenges in a proof's groups. $2^{-177}$ bounds the shares for the batching and the membership test, $17 \cdot 2^{-191} + (2^{14} - 1) \cdot 2^{-192}$, and absorbs the at most 440 bits that the reduction adds beyond `A.bits + extractorBits`, the four slacks $2^{-200}$ of the hypotheses and a rest of the proof-challenge game's bound, $\text{work} \cdot 2^{-190}$, since the work is at least 1 (`gap_le`, `bounds_sum_le`). The factor 4 is the 2 of the hypotheses times the 2 of the bound against a random permutation with stored data.
- **`birthday e`** is $e^2 (2^{-256} + 2^{-508})$: the chance that among $e$ evaluations two outputs agree on the 256 bits of a digest, or two states on the 512 bits a digest does not show. The collision game contributes it twice, the batching and the membership game fourteen times each, and the hypotheses double the sum, 60; the proof-challenge game over a pair contributes 256 (`halvesTerm_le`).
- **`storedData S e`** is $25 \cdot (S + 512) \cdot e \cdot 2^{-256}$: what $S$ bits computed from the whole permutation before the salt can add to a game's chance. It comes from the transfer of Coretti, Dodis and Guo from stored bits to values of the permutation fixed in advance. The collision, batching and membership games contribute it once each, doubled by the hypotheses. The proof-challenge game contributes it $2^{47}$ times: its bound fixes about $2^{23}$ times as many values in advance as the bound for one permutation, and a fixed value counts for each half query of the seed's hash, at most $2^{22}$ of them. For a program of $2^{40}$ bits and a work of $2^{60}$ the term is about $2^{-103}$. `extractorBits` is the bits the reduction adds to the adversary's program: the code of the preparation, of the extractor, of the records writer and of the records checker, the reduction's entry, resumption, finish and rest, and the index at which the adversary's program is placed (`oracleReductionBits`). It is at most $2^{47}$ (`extractorBits_le`): the guest decoder's bits and $2^{46}$ (`oracleReductionBits_le`).

All are in `RecursionStatement/Salted/Statement.lean` and `Recursion/AggregationSoundness.lean`.

## The work

`work` is the reduction's time $T$ divided by `c`: $\lfloor T/c \rfloor$ (`aggregationWorkFor`, `Recursion/Bounded/Assembly.lean`). It bounds the calls the reduction makes and the evaluations of checking its records together, on every run: a call costs at least `c + 1` steps and an evaluation of checking `c`, and both fit in $T$. The reduction's time (`reductionTime G c time proofs size`, `Recursion/Bounded/Event.lean`) is

- $\lfloor (c + 18) \cdot \text{time} / (c + 1) \rfloor$ for the adversary's run: each of its calls costs it at least `c + 1` steps, and the reduction, which passes the call on, 17 more;
- the extraction time (`extractionTime`, `Recursion/Bounded/Extraction.lean`), the steps of the preparation besides its calls and of the tree extractor, the records writer and the records checker, which make no calls: $(\text{decoderBound} + 2^{51} - 2^{47})$ for each proof, the guest decoder's bound and the extraction of one proof with a step of the walk; and `sizeUnitPrice (indexLevels size)` for each unit of the output's size, at most 5,158, for the preparation, the index of the listed pairs, the root's extraction and the checker's walk ([the extractor](extractor.md#the-tree));
- 17 steps for the reduction's entry and finish;
- `c` steps for each evaluation of checking the records and for each call of the preparation: the records' bound $7 \cdot 2^{22} \cdot \text{proofs} + 3 \cdot \text{size} + 12$ (`recordsBound`), the seed's evaluations (`seedEvaluations`, at most $2^{21}$ for the salted guest), and the preparation's calls, at most $\lfloor \text{size}/12 \rfloor + 7$ (`preparationCallsBound`).

Under the range hypothesis, $(2^{12} + 1) \cdot c \cdot \text{work} \le 2^{13} \cdot (\text{time} + 2^{51} \cdot \text{proofs} + 2^{12} \cdot \text{size} + c \cdot (2^{25} \cdot \text{proofs} + 2 \cdot \text{size}))$ (`aggregationWork_mul_le`), which gives the line of the theorem.

## How the proof goes

[A toy version](toy.md) gives the same argument for one Merkle tree and one game.

1. **The reduction.** A program runs the adversary and passes on each of its calls. On the adversary's output it runs the preparation, which asks for Keccak-f to hash the key, the listed inputs, the root statement's claim lists and the root statement; then the tree extractor on the prepared output, which walks at most `proofs` nodes; then it writes records of the extracted proofs and checks them. If every node of the walk satisfies the node relation with the statement and the count its parent gave it, the tree has no more nodes than the root's count, the walk has entered all of them, and every claim of the root reaches a signature (`length_le_of_explained`). So on the event some node fails, and one game's part of the records wins that game against Keccak-f within the reduction's time (`event_wins`).
2. **The hypotheses.** Each game is won with at most the advantage against Keccak-f at the reduction's time and bits, at most $2^{64}$, so with at most twice the average advantage and $2^{-200}$. For the proof-challenge game, the reduction's run against Keccak-f is its run against Keccak-f's halves, and a win is a win over that pair (`pairOutputFor_of_run`, `winsProofAt_of_winsProof`).
3. **The average.** The average advantage is at most the advantage of an adversary against a random permutation in the game on whole records (`LocalGame`), whose queries and checking evaluations are together at most `time / c` on every run, and `bits + 1` stored bits: it stores the best program for the permutation and runs it (`average_le_idealAdvantage`, `Recursion/Bounded/Average.lean`). For the proof-challenge game it stores the best program for the pair, and its half queries are at most twice `time / c` (`pairAverage_le`, `Recursion/Bounded/Halves.lean`).
4. **A random permutation.** The advantages against a random permutation are bounded by proved theorems (`idealAdvantage_collision_le`, `idealAdvantage_challenge_le`, `Recursion/Bounded/IdealBounds.lean`), and so is the proof-challenge game's against a random pair (`SaltedSplitStoredBound`, `halvesTerm_le`; [evidence](evidence.md)). Their sum is the exact bound.

## Where the three bits go

The line to compare with is `(time / c) * 2⁻¹ ^ 128`, what `time / c` evaluations achieve as attempts with uniformly random challenges against one proof. In the exact bound the adversary's time enters through `4 * work`, and its part of `work` is about $\frac{c + 18}{c + 1} \cdot \frac{\text{time}}{c}$. The coefficient of `time / c` is therefore about $4 \cdot \frac{c + 18}{c + 1}$: 8 at `c = 16`, about 6.1 at `c = 32` and 4.02 at `c = 2 ^ 12`.

| Factor | Bits | Source |
|---|---|---|
| 2 | 1 | the hypotheses |
| 2 | 1 | the bound against a random permutation with stored data |
| $\frac{c + 18}{c + 1}$ | 1 at `c = 16`, 0.6 at `c = 32`, 0.006 at `c = 2 ^ 12` | the reduction passes on each call at 17 steps |

The last is slack of the proof, not of the protocol. At `c = 16` the three bits are whole, and the other terms of the exact bound, the shares of the batching and the membership test in $2^{-177}$, `birthday` and `storedData`, add to them, so the one-line theorem, which states $2^{-125}$, needs a larger `c`; it is stated for every `c ≥ 32`. The extractor's steps are divided by `c` like the adversary's, and the evaluations of checking count in full, so the line does not fall below $((2^{51} \cdot \text{proofs} + 2^{12} \cdot \text{size}) / c + 2^{25} \cdot \text{proofs} + 2 \cdot \text{size}) \cdot 2^{-125}$.

## The guest

The theorem has no hypothesis about the aggregation program. The salted guest is proved correct (`saltedGuest_correct`, `Recursion/GuestCorrect.lean`, from the fork's `End.saltedGuest_correct`). Correctness (`SaltedGuest.Correct`, `RecursionStatement/Salted/TreeProgram.lean`) says:

- **knowledge sound**: on every valid execution for two digests, the decoder outputs the second digest as the seed, a statement and a node count whose digest under the seed is the first digest, and a witness with at most 16 children and their node counts that satisfies the salted node relation;
- on a valid execution of at most $2^{30}$ steps, which is the most an extracted execution has, the decoder runs within $2^{51}$ steps (`decoderBound`; leanVM's proof gives 2,053,965,829,417,304, about $2^{50.87}$, `saltedPrice30_le`);
- a decoded statement and each of its children have at most $2^{20}$ signature claims;
- the decoded batching hints have at most $\log_2$ of the bytecode's length in rounds;
- the decoder program has at most $2^{26}$ bits (`saltedGuest_decoderBits`): leanVM's bound on its length, `saltedDecoderBitsBound`, is 57,794,817.

## The figures

`aggregationFigures` evaluates the exact bound at `c = 2 ^ 12`, under the four hypotheses at that price, for an adversary of at most $2^{63}$ bits that can afford $2^{60}$ evaluations, `time = 2 ^ 12 * 2 ^ 60`. There $(2^{12} + 1) \cdot \text{work} \le 2^{73}$ (`figures_work_le`), and the exact bound is at most $2^{-65}$ (`exact_le_figures`):

| Proofs at most | Output size at most | Bound |
|---|---|---|
| 40 | $2^{45}$ | $2^{-65}$ |
| 273 | $2^{48}$ | $2^{-65}$ |
| 1,300 | $2^{50}$ | $2^{-65}$ |

At $2^{60}$ evaluations the single-proof line is $2^{-68}$. In every row the extractor's term $2^{51} \cdot \text{proofs} / c$ is below the adversary's $2^{60}$ evaluations, at most $2^{50}$.

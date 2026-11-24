# The theorem, piece by piece

The end theorem with every name it shows, the model of computation, the exact form of the bound and the figures. The [README](../README.md) gives the summary.

## The statement

`aggregationSoundness`, in `Recursion/AggregationSoundness.lean`:

```lean
/-- Keccak-f is at most twice as easy as the average permutation in `game`,
for programs of the same running time and length, at `c` steps a call. -/
def KeccakAsHardAsRandom (c : ℕ) (game : Game) : Prop :=
  ∀ time bits : ℕ,
    game.advantage c keccakF time bits ≤ 2 * 𝔼[f | game.advantage c f time bits]

theorem aggregationSoundness (c : ℕ) (hc : 16 ≤ c)
    (hCollision : KeccakAsHardAsRandom c collisionGame)
    (hProof : KeccakAsHardAsRandom c proofChallengeGame)
    (hBatching : KeccakAsHardAsRandom c batchingGame)
    (hMembership : KeccakAsHardAsRandom c membershipGame)
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : (4 * time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 15 * time / c ^ 2 +
      2 ^ 25 * proofs + size ≤ 2 ^ 100)
    (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.output c keccakF salt time,
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted salt output] ≤
      ((4 * time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 15 * time / c ^ 2 +
        2 ^ 25 * proofs + size) * 2⁻¹ ^ 124
```

In words: fix a price `c` of at least 16 steps for a call to the permutation, and suppose that Keccak-f is, in each of four small games, at most twice as easy to beat as an average permutation at that price. Take any program `A` that runs for at most `time` steps and outputs an aggregated proof, and draw the salt at random. The list of hash inputs is read off the record of the permutation calls `A` made. Then the following is unlikely: the outer check accepts the output, the list covers what the proofs rely on, the tree of proofs has at most `proofs` nodes, and still the extractor does not find a valid signature for some claim, or the data for the DA root. Its probability is at most the last line: $2^{-124}$ for each Keccak evaluation the adversary can afford, `time / c`, four times over, terms for reading the list off the record, about $2^{15}/c$ for each call, and terms for the extractor's own work.

The theorem is about one aggregation program, the salted guest, which is fixed inside these names. Each name is the definition for a general guest (its name ending in `For`) at the salted guest, in `RecursionStatement/AggregationSoundness.lean`. Likewise the theorem is the form for a general correct guest (`aggregationSoundness_of_correct`, `Recursion/Bounded/Soundness.lean`) at the salted guest.

## The names

| Name | Meaning | Defined in |
|---|---|---|
| `Permutation`, `keccakF` | A function of Keccak's 1600-bit state; Keccak-f[1600] is one. | `RecursionStatement/Salted/OracleProgram.lean` |
| `OracleProgram` | A program of leanVM's cost machine that may ask for the permutation ([below](#the-model-of-computation)). | same |
| `c` | The price of a call: the steps one call to the permutation costs a program ([below](#the-model-of-computation)). | same (`callPrice`) |
| `A.bits` | The length of the program's binary encoding, in which every number of the program is written out (`MachineProgram.bits`). | fork, `LeanVM/Salted/ProgramCode.lean` |
| `A.output c f salt time` | The program run on the salt and its seed, with its calls answered by `f` at `c` steps each and recorded with their answers (`recordedRun`); its result parsed as a root output, with the record, if the run takes at most `time` steps, and nothing otherwise. | `RecursionStatement/Salted/OracleProgram.lean`, `Event.lean` |
| `Pr[salt \| E]` | The probability that a uniformly random 256-bit salt has the property `E`. | |
| `output` | An `AdversaryOutput`: a root statement, a root proof and a DA root if any (`RootOutput`); `output.size`, the size of that value (one for each constructor, array and closure, and one for each 64-bit limb of a number); and `output.calls`, the record of the run's calls. | `RecursionStatement/Salted/Event.lean` |
| The list | Read off the record (`recordList`): the record's forward calls, one for each capacity of an answer, the first; from each, the chain of at most four forward calls whose inputs follow from the answers before them back to the state after the seed's key; the bytes it absorbs, read as an input of 64, 384 or 512 bytes. Keccak-f computed without asking leaves no chain. | `RecursionStatement/Salted/Record.lean` |
| `RootAccepted salt output` | The outer check of an aggregated proof, with $\sigma$ the salt's seed. Three things hold: the verifier accepts the root proof, with the root statement's digest and $\sigma$ as its two public inputs and all hashing under $\sigma$; the claim about the bytecode that the statement leaves to the outer verifier holds of the guest's bytecode; and the statement's DA digest is the one the outer verifier expects for the DA root. | same |
| The extracted tree | Built from the root statement and proof downwards. At a node, the extractor recovers an execution from the node's proof and the list read off the record ([the extractor](extractor.md)), and the guest's decoder reads the node's witness from that execution. The witness names the children, which are treated in the same way, at every depth. A node is a triple of level, statement and proof. | same, `RecursionStatement/Salted/Tree.lean` |
| `Aware salt output` | The list read off the record covers what the proofs rely on. At every node of the extracted tree, the verifier still accepts when the hash answers only the listed inputs; and at every level at which an unsupported codeword passes the queries, the list holds every column of the level's committed word ([the games](games.md#awareness)). | `RecursionStatement/Salted/Event.lean` |
| `proofCount salt output` | The number of distinct nodes of the extracted tree, infinite for an infinite tree. | same |
| `WitnessesExtracted salt output` | Every leanXMSS and leanSPHINCS claim of the root statement has, at some node, a raw signature that verifies; and for a DA root, some node's matrix opens the claim derived from the root, with Reed–Solomon codewords as rows. | same |
| `Game`, `collisionGame`, `proofChallengeGame`, `batchingGame`, `membershipGame` | What a game is, and the four games ([the games](games.md)). | `RecursionStatement/Salted/Comparison.lean`, `RecursionStatement/AggregationSoundness.lean` |
| `game.advantage c f time bits` | The best probability of winning a game against `f` at `c` steps a call ([the games](games.md#the-hypotheses)). | same |
| `KeccakAsHardAsRandom c game` | The hypothesis on Keccak for one game, shown above. | `RecursionStatement/AggregationSoundness.lean` |
| `𝔼[f \| X]` | The average of `X` over all permutations of the 1600-bit state. | `RecursionStatement/Salted/Comparison.lean` |

## The model of computation

An oracle program is a program of leanVM's cost machine, the machine on which leanVM's own extractor and decoders are written and priced.

- **A run** is a sequence of rounds. A round is a run of the machine and ends with a value: the result, or a call. A call is a query, forward or backward at a state, and a continuation. A forward query at $x$ is answered with $f(x)$, a backward query at $y$ with a preimage of $y$ under $f$. The next round applies the continuation to the answer.
- **A step** is the machine's unit of price. A round costs its price on the machine, which is at least one step. A call costs `c` steps, the price of a call, and one step for each value its continuation captures, which is what the machine charges for applying a closure (`continueRun`). So each call costs a program at least `c + 1` steps, and a program of `time` steps makes at most `time / (c + 1)` calls.
- **The price of a call** `c` is a parameter of the model. `aggregationSoundness` holds at every `c` from 16 on, `aggregationSoundnessExact` at every `c` from 1 on. Nothing is assumed about what an evaluation of Keccak-f costs on the machine: a program that computes it pays the machine's price for it, which for one program is proved to be at most 13,196 steps (`keccakFProgram_price`). Who reads the theorem at a price `c` as a statement about all computations assumes that Keccak-f is not computed on the machine in fewer than `c` steps; the [README](../README.md#the-assumptions-about-keccak) says what a choice of `c` means.
- **The record.** The adversary's run records each call with its answer (`continueRecorded`), latest first. It asks for each query as the encoding of a state: a run that passes another value, which would decode to the same state, does not count.
- **The input** is the salt and its seed, computed with `f`. The run does not pay for the seed; in a game, the check counts its evaluations.
- **In a game**, a program's output counts only if the run's steps and `c` steps for each evaluation of checking the output are together at most `time` (`checkedOutputFor`, `RecursionStatement/Salted/Comparison.lean`).

The same programs, with the same two resources `time` and `bits` and the same `c`, run against Keccak-f and against a random permutation.

## The two range hypotheses

They let the exact bound be rounded to one line (`exact_le_line`, `Recursion/Bounded/Assembly.lean`).

- `hWork` keeps the work at most $2^{106}$ (`aggregationWork_le`), within the $2^{117}$ that the exact bound needs, and small enough that the `birthday` term, quadratic in the work, fits in the rounding. It also keeps the recorded calls at most $2^{98}$, at which the record's index has at most 99 levels and the reader costs at most 48,030 steps a call (`indexLevels_calls_le`).
- `hBits` keeps the `storedData` term within the rounding.

The number of proofs needs no hypothesis of its own: the extraction time is linear in it, and `hWork` keeps it below $2^{75}$.

The rounding also uses `c ≥ 16`, and that the salted guest's seed takes at most $2^{21}$ evaluations (`seedEvaluations_saltedGuest`), which the term in `proofs` absorbs. At `proofs = 0` the event is empty, because the root is a node of the extracted tree (`event_empty_of_zero`).

## The exact theorem

`aggregationSoundnessExact` holds at every `c ≥ 1`, with the same four hypotheses on Keccak at `c` and the same event, for any number of proofs, with `hWork : aggregationWork c time proofs size ≤ 2 ^ 117` and `hBits : A.bits ≤ 2 ^ 100`. Its bound is

```lean
4 * work * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 88 * birthday work + 8 * storedData (A.bits + extractorBits) work
```

with `work = aggregationWork c time proofs size` ([below](#the-work)). Its terms:

- **The share of bad challenges.** $2^{-128}$ is the share of bad challenges in a proof's groups. $2^{-177}$ bounds the shares for the batching and the membership test, $17 \cdot 2^{-191} + (2^{14} - 1) \cdot 2^{-192}$, and absorbs the at most 440 bits that the reduction adds beyond `A.bits + extractorBits`. The factor 4 is the 2 of the hypotheses times the 2 of the bound against a random permutation with stored data.
- **`birthday e`** is $e^2 (2^{-256} + 2^{-508})$: the chance that among $e$ evaluations two outputs agree on the 256 bits of a digest, or two states on the 512 bits a digest does not show. The collision game contributes it twice, each challenge game fourteen times, and the hypotheses double the sum: $2 \cdot (2 + 3 \cdot 14) = 88$.
- **`storedData S e`** is $25 (S + 512)\, e \cdot 2^{-256}$: what $S$ bits computed from the whole permutation before the salt can add to a game's chance. It comes from the transfer of Coretti, Dodis and Guo from stored bits to values of the permutation fixed in advance. Each of the four games contributes it once, doubled by the hypotheses. `extractorBits` is the bits the reduction adds to the adversary's program: the code of the preparation, of the record reader, of the extractor and of the records writer, the reduction's entry, resumption, finish and rest, and the index at which the adversary's program is placed (`oracleReductionBits`). It is at most $2^{65}$.

All are in `RecursionStatement/Salted/Statement.lean` and `Recursion/AggregationSoundness.lean`.

## The work

`work` is the reduction's time $T$ divided by `c + 1` and by `c`: $\lfloor T/(c+1) \rfloor + \lfloor T/c \rfloor$ (`aggregationWorkFor`, `Recursion/Bounded/Assembly.lean`). The first quotient bounds the calls the reduction makes, each at least `c + 1` steps; the second bounds the evaluations of checking its records, `c` steps each. The proof bounds the two separately. The adversary's run records at most $N = \lfloor \text{time} / (c + 1) \rfloor$ calls. The reduction's time (`reductionTime G c time proofs size`, `Recursion/Bounded/Event.lean`) is

- $\lfloor (c + 34) \cdot \text{time} / (c + 1) \rfloor$ for the adversary's run: each of its calls costs it at least `c + 1` steps, and the reduction, which passes the call on and records it, 33 more;
- `readCallPrice D` $= 350 \cdot D + 13380$ steps of the record reader for each recorded call, at an index of $D$ = `indexLevels N` levels (`Recursion/Record/`): the call's capacity key, its place in the table of answers sorted by capacity, the search for its parent, the chain of at most four calls, its input read off the lanes, its digest, and its entry in the index;
- the extraction time (`extractionTime`, `Recursion/Bounded/Extraction.lean`), the steps of the preparation besides its calls, of the record reader besides its calls' part, of the tree extractor and of the records writer, which make no calls: $(\text{decoderBound} + 2^{51} - 2^{47})$ for each proof, the guest decoder's bound and the extraction of one proof with the visits of its children; and 4,289 for each unit of the output's size, for the preparation and the root's extraction ([the extractor](extractor.md#the-tree));
- `c` steps for each evaluation of checking a game's part of the records and for each call of the preparation: 6 for each recorded call, the keyed hash of the listed input it ends, in the collision and proof games; the records' bound $2^{25} \cdot \text{proofs} + \text{size} + 12$ for the records with an empty list (`recordsBound`); the seed's evaluations (`seedEvaluations`, at most $2^{21}$ for the salted guest); and the preparation's calls, at most $\lfloor \text{size}/12 \rfloor + 7$ (`preparationCallsBound`).

Under the range hypotheses, $(2^{12} + 1) \cdot c^2 \cdot \text{work} \le 2^{14} \cdot (c \cdot (4 \cdot \text{time} + 2^{51} \cdot \text{proofs} + 2^{12} \cdot \text{size}) + 2^{15} \cdot \text{time} + c^2 \cdot (2^{25} \cdot \text{proofs} + \text{size}))$ (`aggregationWork_mul_le`), which gives the line of the theorem.

## How the proof goes

1. **The reduction.** A program runs the adversary, passes on each of its calls and records it with its answer. On the adversary's output it runs the preparation, which asks for Keccak-f to hash the key, the root statement's claim lists and the root statement; then the record reader, which reads the list off the record and builds its index, the record's answers being Keccak-f's; then the tree extractor on the prepared output; then it writes the records of the extracted proofs and outputs one game's part. On the event, one game's part of its records wins that game against Keccak-f within the reduction's time (`event_wins`).
2. **The hypotheses.** Each game is won with at most the advantage against Keccak-f at the reduction's time and bits, so with at most twice the average advantage.
3. **The average.** The average advantage is at most the advantage of an adversary against a random permutation in the game on whole records (`LocalGame`), with `time / (c + 1) + time / c` queries and checking evaluations and `bits + 1` stored bits: it stores the best program for the permutation and runs it (`average_le_idealAdvantage`, `Recursion/Bounded/Average.lean`).
4. **A random permutation.** The four advantages against a random permutation are bounded by proved theorems (`idealAdvantage_collision_le`, `idealAdvantage_challenge_le`, `Recursion/Bounded/IdealBounds.lean`; [evidence](evidence.md)). Their sum is the exact bound.

## Where the bits go

The line to compare with is `(time / c) * 2⁻¹ ^ 128`, what `time / c` evaluations achieve as attempts with uniformly random challenges against one proof. In the exact bound the adversary's time enters through `4 * work`, and its part of `work` is about $\frac{7c + 34 + R}{c + 1} \cdot \frac{2c + 1}{c + 1} \cdot \frac{\text{time}}{c}$, with $R$ the reader's price a call. The coefficient of `time / c` is therefore about $4 \cdot \frac{7c + 34 + R}{c + 1} \cdot \frac{2c + 1}{c + 1}$: 123 at `c = 2 ^ 12` and $2^{60}$ calls, where $R = 34{,}380$.

| Factor | Bits at `c = 2 ^ 12` | Source |
|---|---|---|
| 2 | 1 | the hypotheses |
| 2 | 1 | the bound against a random permutation with stored data |
| $\frac{2c + 1}{c + 1}$ | 1.0 | the split of the reduction's time into calls and checking |
| $\frac{c + 34}{c + 1}$ of $\frac{7c + 34 + R}{c + 1}$ | 0.01 | the reduction passes on and records each call at 33 steps |
| $\frac{6c}{c + 1}$ of it | 3.9 together | the 6 evaluations of the listed input's keyed hash in the check, a recorded call |
| $\frac{R}{c + 1}$ of it | | the reader's steps, a recorded call |

The last three rows are the factor $\frac{7c + 34 + R}{c + 1} = 1.008 + 6.0 + 8.4 = 15.4$, about 3.9 bits. The split and the forwarding are slack of the proof, not of the protocol. The extractor's steps are divided by `c` like the adversary's, and the evaluations of checking count in full, so the bound does not fall below $((2^{51} \cdot \text{proofs} + 2^{12} \cdot \text{size}) / c + 2^{25} \cdot \text{proofs} + \text{size}) \cdot 2^{-124}$.

## The guest

The theorem has no hypothesis about the aggregation program. The salted guest is proved correct (`saltedGuest_correct`, `Recursion/GuestCorrect.lean`, from the fork's `End.saltedGuest_correct`). Correctness (`SaltedGuest.Correct`, `RecursionStatement/Salted/TreeProgram.lean`) says:

- **knowledge sound**: on every valid execution for two digests, the decoder outputs the second digest as the seed, a statement whose digest under the seed is the first digest, and a witness with at most 16 children that satisfies the salted node relation;
- on a valid execution of at most $2^{30}$ steps, which is the most an extracted execution has, the decoder runs within $2^{51}$ steps (`decoderBound`; leanVM's proof gives 2,053,965,827,132,468, about $2^{50.87}$, `saltedPrice30_le`);
- a decoded statement and each of its children have at most $2^{20}$ signature claims;
- the decoded batching hints have at most $\log_2$ of the bytecode's length in rounds;
- the decoder program has at most $2^{64}$ bits (the proof gives 57,761,973).

## The figures

`aggregationFigures` evaluates the exact bound at `c = 2 ^ 12`, under the four hypotheses at that price, for an adversary of at most $2^{100}$ bits that can afford $2^{60}$ evaluations, `time = 2 ^ 12 * 2 ^ 60`. There $(2^{12} + 1) \cdot \text{work} \le 2^{77}$ (`figures_work_le`):

| Proofs at most | Output size at most | Bound |
|---|---|---|
| 40 | $2^{45}$ | $2^{-61}$ |
| 273 | $2^{48}$ | $2^{-61}$ |
| 1,300 | $2^{50}$ | $2^{-61}$ |

At $2^{60}$ evaluations the single-proof line is $2^{-68}$. The rounded line is about $2^{-60}$ there. In every row the extractor's term $2^{51} \cdot \text{proofs} / c$ is below the adversary's $2^{60}$ evaluations, at most $2^{50}$.

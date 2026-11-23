# The theorem, piece by piece

The end theorem with every name it shows, the model of computation, the exact form of the bound and the figures. The [README](../README.md) gives the summary.

## The statement

`aggregationSoundness`, in `Recursion/AggregationSoundness.lean`:

```lean
theorem aggregationSoundness
    -- Keccak-f is at most twice as easy as the average permutation, in each of the four games,
    -- for programs of the same running time and length.
    (hKeccak : ∀ (game : Game) (time bits : ℕ),
      game.advantage keccakF time bits ≤ 2 * 𝔼[f | game.advantage f time bits])
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : time + 2 ^ 52 * proofs + 2 ^ 14 * size ≤ 2 ^ 100) (hBits : A.bits ≤ 2 ^ 100)
    (hProofs : proofs ≤ 2 ^ 15) :
    Pr[salt | ∃ output ∈ A.output keccakF salt time,
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted salt output] ≤
      (time + 2 ^ 52 * proofs + 2 ^ 14 * size) * 2⁻¹ ^ 122
```

In words: suppose that Keccak-f is, in each of four small games, at most twice as easy to beat as an average permutation. Take any program `A` that runs for at most `time` steps and outputs an aggregated proof with a list of hash inputs, and draw the salt at random. Then the following is unlikely: the outer check accepts the output, the list covers what the proofs rely on, the tree of proofs has at most `proofs` nodes, and still the extractor does not find a valid signature for some claim, or the data for the DA root. Its probability is at most the last line: $2^{-122}$ for each step of the adversary, and terms for the extractor's own work.

The theorem is about one aggregation program, the salted guest, which is fixed inside these names. Each name is the definition for a general guest (its name ending in `For`) at the salted guest, in `RecursionStatement/AggregationSoundness.lean`. Likewise the theorem is the form for a general correct guest (`aggregationSoundness_of_correct`, `Recursion/Bounded/Soundness.lean`) at the salted guest.

## The names

| Name | Meaning | Defined in |
|---|---|---|
| `Permutation`, `keccakF` | A function of Keccak's 1600-bit state; Keccak-f[1600] is one. | `RecursionStatement/Salted/OracleProgram.lean` |
| `OracleProgram` | A program of leanVM's cost machine that may ask for the permutation ([below](#the-model-of-computation)). | same |
| `A.bits` | The length of the program's binary encoding, in which every number of the program is written out (`MachineProgram.bits`). | fork, `LeanVM/Salted/ProgramCode.lean` |
| `A.output f salt time` | The program run on the salt and its seed, with its calls answered by `f`; its result parsed, if the run takes at most `time` steps, and nothing otherwise. | `RecursionStatement/Salted/OracleProgram.lean` |
| `Pr[salt \| E]` | The probability that a uniformly random 256-bit salt has the property `E`. | |
| `output` | An `AdversaryOutput`: a root statement, a root proof, a list of hash inputs, a DA root if any, and `output.size`, the size of the output value (one for each constructor, array and closure, and one for each 64-bit limb of a number). | `RecursionStatement/Salted/Event.lean` |
| `RootAccepted salt output` | The outer check of an aggregated proof, with $\sigma$ the salt's seed. Three things hold: the verifier accepts the root proof, with the root statement's digest and $\sigma$ as its two public inputs and all hashing under $\sigma$; the claim about the bytecode that the statement leaves to the outer verifier holds of the guest's bytecode; and the statement's DA digest is the one the outer verifier expects for the DA root. | same |
| The extracted tree | Built from the root statement and proof downwards. At a node, the extractor recovers an execution from the node's proof and the list ([the extractor](extractor.md)), and the guest's decoder reads the node's witness from that execution. The witness names the children, which are treated in the same way, at every depth. A node is a triple of level, statement and proof. | same, `RecursionStatement/Salted/Tree.lean` |
| `Aware salt output` | The list covers what the proofs rely on. At every node of the extracted tree, the verifier still accepts when the hash answers only the listed inputs; and at every level at which an unsupported codeword passes the queries, the list holds every column of the level's committed word ([the games](games.md#awareness)). | `RecursionStatement/Salted/Event.lean` |
| `proofCount salt output` | The number of distinct nodes of the extracted tree, infinite for an infinite tree. | same |
| `WitnessesExtracted salt output` | Every leanXMSS and leanSPHINCS claim of the root statement has, at some node, a raw signature that verifies; and for a DA root, some node's matrix opens the claim derived from the root, with Reed–Solomon codewords as rows. | same |
| `Game`, `game.advantage f time bits` | The four games and the best probability of winning one ([the games](games.md)). | `RecursionStatement/Salted/Comparison.lean` |
| `𝔼[f \| X]` | The average of `X` over all permutations of the 1600-bit state. | same |

## The model of computation

An oracle program is a program of leanVM's cost machine, the machine on which leanVM's own extractor and decoders are written and priced.

- **A run** is a sequence of rounds. A round is a run of the machine and ends with a value: the result, or a call. A call is a query, forward or backward at a state, and a continuation. A forward query at $x$ is answered with $f(x)$, a backward query at $y$ with a preimage of $y$ under $f$. The next round applies the continuation to the answer.
- **A step** is the machine's unit of price. A round costs its price on the machine. A call costs one step, plus one step for each value its continuation captures, which is what the machine charges for applying a closure.
- **The time** is the sum of these. Since each call costs at least one step, a program makes at most `time` permutation evaluations, whether it asks for them or computes Keccak-f itself. Nothing is assumed about what one evaluation of Keccak-f costs.
- **The input** is the salt and its seed, computed with `f`. The run does not pay for the seed; in a game, the check counts its hash.

The same programs, with the same two resources `time` and `bits`, run against Keccak-f and against a random permutation.

## The three range hypotheses

They let the exact bound be rounded to one line (`exact_le_line`).

- `hWork` keeps the work at most $2^{106}$ (`aggregationWork_le`), within the $2^{120}$ that the exact bound needs, and small enough that the `birthday` term, quadratic in the work, fits in the rounding.
- `hBits` keeps the `storedData` term within the rounding.
- `hProofs` keeps the extractor's table of visited proofs, a term in `proofs²`, below the term linear in `proofs`. A larger bound on `proofs` goes with a larger coefficient, $2^{55}$ at $2^{19}$.

At `proofs = 0` the event is empty, because the root is a node of the extracted tree (`event_empty_of_zero`).

## The exact theorem

`aggregationSoundnessExact` has the same hypothesis on Keccak and the same event, for any number of proofs, with `hWork : aggregationWork time proofs size ≤ 2 ^ 120` and `hBits : A.bits ≤ 2 ^ 100`. Its bound is

```lean
4 * work * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 88 * birthday work + 8 * storedData (A.bits + extractorBits) work
```

with `work = aggregationWork time proofs size`. Its terms:

- **The share of bad challenges.** $2^{-128}$ is the share of bad challenges in a proof's groups. $2^{-177}$ bounds the shares for the batching and the membership test, $17 \cdot 2^{-191} + (2^{14} - 1) \cdot 2^{-192}$, and absorbs the at most 440 bits that the reduction adds beyond `A.bits + extractorBits`. The factor 4 is the 2 of the hypothesis times the 2 of the bound against a random permutation with stored data.
- **`birthday e`** is $e^2 (2^{-256} + 2^{-508})$: the chance that among $e$ evaluations two outputs agree on the 256 bits of a digest, or two states on the 512 bits a digest does not show. The collision game contributes it twice, each challenge game fourteen times, and the hypothesis doubles the sum: $2 \cdot (2 + 3 \cdot 14) = 88$.
- **`storedData S e`** is $25 (S + 512)\, e \cdot 2^{-256}$: what $S$ bits computed from the whole permutation before the salt can add to a game's chance. It comes from the transfer of Coretti, Dodis and Guo from stored bits to values of the permutation fixed in advance. Each of the four games contributes it once, doubled by the hypothesis. `extractorBits` is the bits the reduction adds to the adversary's program: the extractor's, the records writer's and the records checker's code and the reduction's entry (`oracleReductionBits`). It is at most $2^{65}$.

All are in `RecursionStatement/Salted/Statement.lean` and `Recursion/AggregationSoundness.lean`.

## The work

`work` is the reduction's time and half of it (`aggregationWork`, `Recursion/Bounded/Assembly.lean`). The reduction's time (`reductionTime`, `Recursion/Bounded/Event.lean`) is

- $19/2$ steps for each step of the adversary: the reduction forwards each of the adversary's calls at 17 steps;
- the extraction time (`extractionTime`, `Recursion/Bounded/Extraction.lean`): $(2^{52} + 2^{54})$ for each proof and once more, the guest decoder's bound and the extraction of one proof with its visit; $3 \cdot 2^{37} \cdot \text{proofs}^2$ for the table of visited proofs; and $2^{17}$ for each unit of the output's size, for its normalization, the index of its list and the root's extraction;
- the bound on the records' weight, $2^{25} \cdot \text{proofs} + 3 \cdot \text{size} + 12$, and $2^{34}$ for checking the records and the seed.

The half is there because the proof splits the reduction's time into at most half of it in calls and all of it in checking.

## How the proof goes

1. **The reduction.** A program runs the adversary, passes on each of its calls, runs the extractor on its output and writes records of the extracted proofs. On the event, its records win one of the four games against Keccak-f within the reduction's time (`event_wins`).
2. **The hypothesis.** Each game is won with at most the advantage against Keccak-f, so with at most twice the average advantage.
3. **The average.** The average advantage is at most the advantage of an adversary against a random permutation with `bits + 1` stored bits: it stores the best program for the permutation and runs it (`average_le_idealAdvantage`, `Recursion/Bounded/Average.lean`).
4. **A random permutation.** The four advantages against a random permutation are bounded by proved theorems (`idealAdvantage_collision_le`, `idealAdvantage_challenge_le`, `Recursion/Bounded/IdealBounds.lean`; [evidence](evidence.md)). Their sum is the exact bound.

## Where the six bits go

The line to compare with is `time * 2⁻¹ ^ 128`, what `time` attempts with uniformly random challenges achieve against one proof. In the exact bound the adversary's time has the coefficient $4 \cdot \frac{3}{2} \cdot \frac{19}{2} = 57 < 2^6$:

| Factor | Bits | Source |
|---|---|---|
| 2 | 1 | the hypothesis |
| 2 | 1 | the bound against a random permutation with stored data |
| 19/2 | 3.25 | the reduction forwards each call at 17 steps |
| 3/2 | 0.58 | the split of the reduction's time into calls and checking |

The last two are slack of the proof, not of the protocol. The extractor's time is counted like the adversary's, so the bound does not fall below $(2^{52} \cdot \text{proofs} + 2^{14} \cdot \text{size}) \cdot 2^{-122}$.

## The guest

The theorem has no hypothesis about the aggregation program. The salted guest is proved correct (`saltedGuest_correct`, `Recursion/GuestCorrect.lean`, from the fork's `End.saltedGuest_correct`). Correctness (`SaltedGuest.Correct`, `RecursionStatement/Salted/TreeProgram.lean`) says:

- **knowledge sound**: on every valid execution for two digests, the decoder outputs the second digest as the seed, a statement whose digest under the seed is the first digest, and a witness with at most 16 children that satisfies the salted node relation;
- on a valid execution of at most $2^{30}$ steps, which is the most an extracted execution has, the decoder runs within $2^{52}$ steps (`decoderBound`; the proof gives 2,053,965,827,132,468, about $2^{50.87}$);
- a decoded statement and each of its children have at most $2^{20}$ signature claims;
- the decoded batching hints have at most $\log_2$ of the bytecode's length in rounds;
- the decoder program has at most $2^{64}$ bits (the proof gives 57,761,973).

## The figures

`aggregationFigures` evaluates the bound for an adversary of at most $2^{100}$ bits running $2^{60}$ steps:

| Proofs at most | Output size at most | Bound |
|---|---|---|
| 40 | $2^{45}$ | $2^{-61}$ |
| 273 | $2^{48}$ | $2^{-59}$ |
| 1,300 | $2^{50}$ | $2^{-57}$ |

At $2^{60}$ steps the single-proof line is $2^{-68}$. In the last two rows the extractor's terms, $2^{52} \cdot \text{proofs} + 2^{14} \cdot \text{size}$, exceed the adversary's time.

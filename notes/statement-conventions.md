# Conventions for the end statement

Working note. It records what the project's owner asked of the end theorem and of the definitions it mentions, so that a later change to the statement does not undo it. Every brief for a task that touches statements includes this file.

## The shape

- One end theorem, `aggregationSoundness`. A replaced result is removed, not kept beside the new one.
- The hypothesis on Keccak is written out in the theorem as a direct comparison, symmetric between Keccak-f and a random permutation: one definition of the advantage in a game, at Keccak-f on the left and averaged over a uniformly random permutation on the right, for the same programs with the same running time and length. It reads as an assumption about the hash and does not mention the adversary, the tree or the extractor. Each game has a comment that says in words what it is.
- The model of computation is chosen for the statement, not inherited: a machine in which the permutation can be asked for at `c` steps a call, `c` a parameter of the statement, so that the same program runs against Keccak-f and against a random permutation, and running time is the one resource on both sides.
- The hypothesis has no numbers. What can be proved is proved inside the theorem and not assumed: the ideal-model bounds of the four games are theorems the proof uses, at the proved bounds on the share of bad challenges (`2^-128` for a proof's challenge groups, `17 * 2^-191` for the batching, `(2^14 - 1) * 2^-192` for the membership test). Their terms have a meaning and a name (`birthday`, `storedData`, a share of bad challenges times the number of evaluations).
- The conclusion is one line: the total work times a power of two, where the total work is the adversary's time and the extractor's, a closed formula in `proofs` and `size` with numerals. The exact bound with its lower-order terms is a theorem behind it.
- The event names the extractor: accepted, aware, and the extractor's output is not a set of valid witnesses.
- The probability is written out with the notation `Pr[salt | …]`, in the same form for the hypothesis and the conclusion: `∃ output ∈ P.output f salt time, …`.
- Awareness and collisions are conditions of the event on the left-hand side, in positive form (`Aware`).
- The bound is a formula in the adversary's running time, not one number. leanVM's compiled price of Keccak-f is not used as the cost of an evaluation.
- No parameter that only one value ever fills (no decoder parameter, no depth where the node bound makes it redundant). The extractor is a definition, not an existential.
- The conclusion does not carry the proof's bookkeeping: its quantities are closed formulas with names.

## The target statement

The end theorem has this shape. A change to anything in it other than the numerals listed below goes through the project's owner first.

```lean
/-- Keccak-f is at most twice as easy as the average permutation in `game`,
for programs of the same running time and length, at `c` steps a call. -/
def KeccakAsHardAsRandom (c : ℕ) (game : Game) : Prop :=
  ∀ time bits : ℕ,
    game.advantage c keccakF time bits ≤ 2 * 𝔼[f | game.advantage c f time bits]

theorem aggregationSoundness (c : ℕ) (hc : 16 ≤ c)
    -- Keccak-f is at most twice as easy as the average permutation in each of the four games,
    -- for programs of the same running time and length, at `c` steps a call.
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

with `game.advantage` the advantage for a general guest at the salted guest, `game.advantageFor saltedGuest`, and a game a structure with its own output and its own count of evaluations:

```lean
structure Game where
  Output : Type
  [decoding : MachineDecoding Output]
  Wins : Permutation → Salt → Output → Prop
  evaluations : Output → ℕ

/-- The most any oracle program of at most `bits` bits wins the game against `f`, over a uniformly
random salt, with its output counted only if its run and the evaluations of checking the output,
at `callPrice` steps each, take at most `time` steps together. -/
def Game.advantageFor (game : Game) (G : SaltedGuest) (callPrice : ℕ)
    (f : Permutation) (time bits : ℕ) : ℝ≥0∞ :=
  ⨆ P : OracleProgram, ⨆ _ : P.bits ≤ bits,
    Pr[salt | ∃ output ∈ P.checkedOutputFor G game callPrice f salt time, game.Wins f salt output]
```

The four games are `collisionGame`, `proofChallengeGame`, `batchingGame` and `membershipGame`; each counts the seed's evaluations (`seedEvaluations G`) and its own records'.

The model of computation:

- An oracle program is a program of leanVM's cost machine that may ask for the permutation at a state, forward or backward: its run returns a result, or a query with a continuation that is applied to the answer. A call costs `c` steps, the price of a call, and one step for each value its continuation captures; with the next round's price of at least one step, a program of `time` steps makes at most `time / (c + 1)` calls. Nothing is assumed or proved about what computing Keccak-f costs on the machine; who reads the theorem at `c` as a statement about all computations assumes that Keccak-f is not computed in fewer than `c` steps.
- The same programs run in both worlds, with the same two resources, `time` and `bits`, and the same `c`. In the real world the permutation is Keccak-f, in the ideal world a uniformly random `f`. Stored data needs no mention: on both sides the supremum over programs is taken knowing the permutation.
- The adversary outputs no list. Its output is a root statement, a root proof and a DA root; `size` bounds only that output. The run records each call with its answer, and the list of hash inputs is a fixed function of the record (`recordList`): chains of forward calls back to the key's state, read generously, without regard to the order of the calls. `Aware` is the condition at that list; the rest of the event is unchanged. The record has at most `time / (c + 1)` calls, so reading the list costs terms in `time`, counted by the number of calls.

What is proved inside the theorem and not assumed: the bound on each game's average advantage (through the adversary against a random permutation with stored bits and a number of queries in the game on whole records, `LocalGame.idealAdvantage`, and its bounds `2 * birthday + storedData` for collisions and `2 * (queries * share + 7 * birthday) + storedData` for a challenge game at the proved bound on its share of bad challenges), the extraction time and the checking work as closed formulas, and the exact bound `4 * work * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 88 * birthday work + 8 * storedData (A.bits + extractorBits) work`, at every `c ≥ 1`, of which the theorem's bound is the rounding under the range hypotheses.

- The factor `2` in the hypotheses: a fixed permutation can be above the average without any attack on it.
- `WitnessesExtracted`: the extractor's output holds a valid signature for every signature claim of the root statement, and the data matrix behind its data-availability root.
- The guest is the salted guest (`saltedGuest`), proved correct (`saltedGuest_correct`), so the statement has no guest parameter and no hypothesis about the guest. The names it shows are the definitions for a general guest (named with `For`, the guest an argument) at the salted guest, in `RecursionStatement/AggregationSoundness.lean`. The library's definitions and lemmas stay generic in the guest; the end theorems are the theorems for a general correct guest (`Recursion/Bounded/Soundness.lean`) at the salted guest.

- The conclusion's weights: `work` (`aggregationWork c time proofs size`) is the reduction's time `T` divided by `c + 1`, a bound on its calls, and by `c`, a bound on the evaluations of checking its records. The reduction forwards and records each of the adversary's calls at `33` steps, so the adversary's time enters `T` at `(c + 34) / (c + 1)`; the record reader enters at `readCallPrice D = 350 D + 13380` steps a recorded call at an index of `D` levels; the extraction time enters once, at `decoderBound + 2^51 - 2^47` steps a proof (the decoder's bound, the extraction of one proof and the visits of its children) and `4289` a unit of size; a game's check counts `6` evaluations a recorded call for the list's keyed hashes in the collision and proof games, and the other records' evaluations (`2^25` a proof and `1` a unit of size), the seed's and the preparation's calls (a `12`th of the size and `7`) enter at `c` steps each. Each game's check counts only its own records. The line has `4 * time / c` and `2^15 * time / c^2` for the adversary's calls and the record, and `2^-124`; the figures come from the exact bound.
- `SaltedGuest.Correct`, proved for the salted guest: the guest is knowledge sound; on valid executions of at most `2^30` steps (the most an extracted execution has) its decoder runs within `2^51` steps; a decoding's statement and its children's have at most `2^20` signature claims; its batching hints have at most `log₂ |bytecode|` rounds; and its decoder program has at most `2^64` bits. What else the theorem needs of a decoding follows from the node relation.

The numerals that follow from proofs and may change: the coefficients `4`, `2^51`, `2^12`, `2^15`, `2^25` and `1` and the exponent `124`, which the rounding sets; the least `c`, `16`; the threshold `2^100`; the bounds in `SaltedGuest.Correct`.

## Names

- `time` for a running time in steps, `salt`, `proofs`, `size`, `depth` where a depth is meant: binders are words, not letters.
- `P.output …`, `P.bits`: functions of a program live in the program type's namespace.
- No jargon from the notes in identifiers or docstrings ("fresh", "salted escape", "hint variant").

## Definitions the theorem mentions

- Each has a docstring that can be read without the theorem.
- Each reads top to bottom: named intermediate steps with `let` or a `do` block, in place of nested applications; a long conjunction or existential is split into named parts where a part has a meaning of its own.
- A program's run is a short definition on leanVM's cost machine that reads top to bottom: encode the input, run, answer each call for the permutation, check the steps against the time, parse. No redundant size-bound argument.
- Positive definitions in place of negated ones where there is a choice (`ClaimsHeld`, `Aware`).

## Documents

- The README is for an outside reader: it opens with what leanVM is, then the theorem itself, not a prose paraphrase of it. Simple language, every notion defined before it is used, lists in place of dense paragraphs, no internal file or theorem names in running text where a plain description does, no strengthening adjectives, no history.
- "Four hypotheses about Keccak" when counting them in prose.

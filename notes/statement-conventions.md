# Conventions for the end statement

Working note. It records what the project's owner asked of the end theorem and of the definitions it mentions, so that a later change to the statement does not undo it. Every brief for a task that touches statements includes this file.

## The shape

- One end theorem, `aggregationSoundness`. A replaced result is removed, not kept beside the new one.
- The hypothesis on Keccak is written out in the theorem as a direct comparison, symmetric between Keccak-f and a random permutation: one definition of the advantage in a game, at Keccak-f on the left and averaged over a uniformly random permutation on the right, for the same programs with the same running time and length. It reads as an assumption about the hash and does not mention the adversary, the tree or the extractor. Each game has a comment that says in words what it is.
- The model of computation is chosen for the statement, not inherited: a machine in which the permutation can be asked for at one step a call, so that the same program runs against Keccak-f and against a random permutation, and running time is the one resource on both sides.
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

with `game.advantage` the advantage for a general guest at the salted guest, `game.advantageFor saltedGuest`:

```lean
/-- The best any program of at most `bits` bits does in `game` within `time` steps, when the
permutation it may ask is `f`. Checking the win is part of the run: the permutation calls of the
check count as steps. -/
def Game.advantageFor (game : Game) (G : SaltedGuest) (f : Permutation) (time bits : ℕ) : ℝ≥0∞ :=
  ⨆ P : OracleProgram, ⨆ _ : P.bits ≤ bits,
    Pr[salt | ∃ records ∈ P.checkedOutputFor G f salt time, game.WonFor G f salt records]
```

The model of computation:

- An oracle program is a program of leanVM's cost machine that may ask for the permutation at a state, forward or backward: its run returns a result, or a query with a continuation that a driver applies to the answer. A call costs at least one step (the price of applying the continuation), so a program makes at most `time` evaluations whether it asks or computes Keccak-f itself. The unit of time is one permutation call; nothing is assumed about what a permutation costs to compute.
- The same programs run in both worlds, with the same two resources, `time` and `bits`. In the real world the permutation is Keccak-f, in the ideal world a uniformly random `f`. Stored data needs no mention: on both sides the supremum over programs is taken knowing the permutation.
- The adversary lists the hash inputs its proofs rely on in its output, and `Aware` says the list covers them. The list is not the log of the program's calls: the extractor's work grows with what is listed, and a program need not list the calls of a search.

What is proved inside the theorem and not assumed: the bound on each game's average advantage (through the adversary against a random permutation with stored bits and a number of queries, `Game.idealAdvantage`, and its bounds `2 * birthday + storedData` for collisions and `2 * (queries * share + 7 * birthday) + storedData` for a challenge game at the proved bound on its share of bad challenges), the extraction time and the checking work as closed formulas, and the exact bound `4 * work * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 88 * birthday work + 8 * storedData (A.bits + extractorBits) work` of which the theorem's bound is the rounding under `hWork` and `hBits`.

- The factor `2` in the hypothesis: a fixed permutation can be above the average without any attack on it.
- `WitnessesExtracted`: the extractor's output holds a valid signature for every signature claim of the root statement, and the data matrix behind its data-availability root.
- The guest is the salted guest (`saltedGuest`), proved correct (`saltedGuest_correct`), so the statement has no guest parameter and no hypothesis about the guest. The names it shows are the definitions for a general guest (named with `For`, the guest an argument) at the salted guest, in `RecursionStatement/AggregationSoundness.lean`. The library's definitions and lemmas stay generic in the guest; the end theorems are the theorems for a general correct guest (`Recursion/Bounded/Soundness.lean`) at the salted guest.

- The conclusion's weights: the exact bound is about `6 * T * 2⁻¹ ^ 128`, with `T` the reduction's running time. The reduction forwards each of the adversary's calls at a constant number of steps, so the adversary's time enters `T` at `19/2`; the extraction time enters once, at about `5 * 2^52` steps a proof (the decoder's bound and the extraction of one proof) and `2^17` a unit of size; the factor `6` is the `4` of the exact bound and the `3/2` of splitting a run's time into a bound on its calls and a bound on the checking. Dividing by `2^6` gives the adversary's time a coefficient below `1`. `hProofs` keeps the extractor's table of visited proofs, a term in `proofs ^ 2`, below the linear term; a larger bound on `proofs` goes with a larger coefficient (`2^55` at `2^19`).
- `SaltedGuest.Correct`, proved for the salted guest: the guest is knowledge sound; on valid executions of at most `2^30` steps (the most an extracted execution has) its decoder runs within `2^52` steps; a decoding's statement and its children's have at most `2^20` signature claims; its batching hints have at most `log₂ |bytecode|` rounds; and its decoder program has at most `2^64` bits. What else the theorem needs of a decoding follows from the node relation.

The numerals that follow from proofs and may change: the coefficients `2^52` of `proofs` and `2^14` of `size` and the exponent `122`, the least coefficients and the largest exponent for which the rounding holds; the thresholds `2^100` and `2^15`; the bounds in `SaltedGuest.Correct`.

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

# Conventions for the end statement

Working note. It records what the project's owner asked of the end theorem and of the definitions it mentions, so that a later change to the statement does not undo it. Every brief for a task that touches statements includes this file.

## The shape

- One end theorem, `aggregationSoundness`. A replaced result is removed, not kept beside the new one.
- The hypothesis on Keccak is written out in the theorem as a direct comparison: for each of the four games and every program, the program wins against Keccak-f at most twice as often as the best adversary wins against a random permutation with the same number of evaluations and the same stored bits. It is for every program, so that it reads as an assumption about the salted hash and does not mention the adversary, the tree or the extractor. Each game has a comment that says in words what it is.
- The hypothesis has no numbers. What can be proved is proved inside the theorem and not assumed: the ideal-model bounds of the four games, and the bounds on the densities of bad challenges, are theorems the proof uses. Their terms have a meaning and a name (`birthday`, `storedData`, a density times the number of evaluations), and they are not rounded before the conclusion.
- The comparison is in permutation queries and stored bits. A random permutation is not priced in machine steps.
- The extraction time and the checking work are spelled out in the theorem as closed formulas in `proofs` and `size` with numerals, not hidden behind a name. The guest's decoder bounds are numbers in `G.Correct`.
- The probability is written out with the notation `Pr[salt | …]`, in the same form for the hypothesis and the conclusion: `∃ output ∈ P.output G salt budget, …`.
- Awareness and collisions are conditions of the event on the left-hand side, in positive form (`Aware`).
- The bound is a formula in the adversary's budget, not one number. `keccakCost`, the steps one Keccak-f evaluation costs the adversary, is a parameter; no value of it is fixed in a statement, and leanVM's compiled price of Keccak-f is not used as one.
- No parameter that only one value ever fills (no decoder parameter, no depth where the node bound makes it redundant). The extractor is a definition, not an existential.
- The conclusion does not carry the proof's bookkeeping: its quantities are closed formulas with names.

## The target statement

The end theorem has this shape. A change to anything in it other than the numerals listed below goes through the project's owner first.

```lean
theorem aggregationSoundness (G : SaltedGuest) (hG : G.Correct) (keccakCost : ℕ)
    -- Each of the four games is won against Keccak-f at most twice as often as against a random
    -- permutation, at the same number of evaluations and the same stored bits.
    (hKeccak : ∀ (game : Game) (P : MachineProgram) (budget : ℕ),
      Pr[salt | ∃ output ∈ P.output G salt budget, game.Won G keccakF salt output] ≤
        2 * game.idealAdvantage G (P.keccakEvaluations G keccakCost budget) P.bits)
    (A : MachineProgram) (budget proofs size : ℕ) :
    -- Steps to extract the tree from the adversary's output.
    let extractionTime : ℕ := 2 ^ 58 * (proofs + 1) + 2 ^ 39 * proofs ^ 2 + 2 ^ 17 * size
    -- Keccak evaluations to check what was extracted.
    let checkingWork : ℕ := 2 ^ 34 * (proofs + 1) + 4 * size
    let evaluations : ℝ≥0∞ := (budget + extractionTime) / keccakCost + checkingWork
    Pr[salt | ∃ output ∈ A.output G salt budget,
        RootAccepted G salt output ∧ ¬ ClaimsHeld G salt output ∧ Aware G salt output ∧
        proofCount G salt output ≤ proofs ∧ output.size ≤ size] ≤
      4 * evaluations * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 88 * birthday evaluations +
        8 * storedData (A.bits + extractorBits G) evaluations
```

with

```lean
/-- The four games. -/
inductive Game
  /-- Collisions: two different salted hash inputs with one digest. -/
  | collision
  /-- A proof with a group of Fiat–Shamir challenges that is bad for the data committed before it. -/
  | badProofChallenge
  /-- Child claims for which the challenge that combines them is bad. -/
  | badBatchingChallenge
  /-- A data matrix that passes the membership test with a row that is not a codeword. -/
  | badMembershipChallenge

/-- The most any adversary wins `game` against a uniformly random permutation `f`, with at most
`queries` queries to `f`, those of checking its output included, and `storedBits` bits that may
depend on `f`. -/
def Game.idealAdvantage (game : Game) (queries : ℝ≥0∞) (storedBits : ℕ) : ℝ≥0∞ :=
  ⨆ adversary, Pr[f, salt | ∃ output ∈ adversary.output f salt, game.Won G f salt output]

/-- Among `evaluations` Keccak-f evaluations, two outputs agree on the 256 bits of a digest, or two
states agree on the part of the state a digest does not show. -/
def birthday (evaluations : ℝ≥0∞) : ℝ≥0∞ := evaluations ^ 2 * (2⁻¹ ^ 256 + 2⁻¹ ^ 508)

/-- What `bits` of data computed before the salt was drawn can add. -/
def storedData (bits : ℕ) (evaluations : ℝ≥0∞) : ℝ≥0∞ := 24 * (bits + 512) * evaluations * 2⁻¹ ^ 256
```

- The hypothesis compares like with like: one predicate `game.Won G f salt output` with Keccak-f on the left and a random `f` on the right, the same number of evaluations and the same stored bits. The two resources are permutation queries and stored bits. The cost machine appears on the Keccak side only, to turn a program's steps into evaluations through `keccakCost`; the ideal adversary is any function, its computation is not counted.
- The hypothesis has no numbers. The bounds on each game's ideal advantage (`2 * birthday + storedData` for collisions, `2 * (evaluations * density + 7 * birthday) + storedData` for a challenge game at its density of bad challenges) are theorems used inside the proof, and so are the bounds on the densities.
- The factor `2` in the hypothesis: the ideal advantage is an average over permutations, and a fixed permutation can be above the average without any attack on it.
- With the salted guest's own proofs in place, `G` and `hG` go, every name loses its argument `G`, and `extractorBits` is a number. Nothing else differs.

The numerals that follow from proofs and may change: the constants of `extractionTime` (`2^58`, `2^39`, `2^17`) and of `checkingWork` (`2^34`, `4`), each the least power of two, or small integer, that the price formulas give; the constants `4`, `88` and `8` of the conclusion, twice the sum of the four ideal-model bounds; the constant `24` and the offset `512` of `storedData`; the decoder bounds in `G.Correct`.

## Names

- `keccakEvaluations` for the number of Keccak-f evaluations in play (those the budget pays for, plus those of checking the output). Not `effort`, not `attempts`.
- `budget` for a running time, `salt`, `proofs`, `size`, `depth` where a depth is meant: binders are words, not letters.
- `P.output …`, `P.keccakEvaluations …`, `P.bits`: functions of a program live in the namespace of `Cost.MachineProgram`.
- No jargon from the notes in identifiers or docstrings ("fresh", "salted escape", "hint variant").

## Definitions the theorem mentions

- Each has a docstring that can be read without the theorem.
- Each reads top to bottom: named intermediate steps with `let` or a `do` block, in place of nested applications; a long conjunction or existential is split into named parts where a part has a meaning of its own.
- A program's run is a short `do` block on leanVM's `runMachineProgram`: encode the input, run, check the price against the budget, parse. No redundant size-bound argument.
- Positive definitions in place of negated ones where there is a choice (`ClaimsHeld`, `Aware`).

## Documents

- The README is for an outside reader: it opens with what leanVM is, then the theorem itself, not a prose paraphrase of it. Simple language, every notion defined before it is used, lists in place of dense paragraphs, no internal file or theorem names in running text where a plain description does, no strengthening adjectives, no history.
- "Four hypotheses about Keccak" when counting them in prose.

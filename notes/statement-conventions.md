# Conventions for the end statement

Working note. It records what the project's owner asked of the end theorem and of the definitions it mentions, so that a later change to the statement does not undo it. Every brief for a task that touches statements includes this file.

## The shape

- One end theorem, `aggregationSoundness`. A replaced result is removed, not kept beside the new one.
- The hypothesis on Keccak is written out in the theorem: one hypothesis with four conjuncts, one per game, each with a comment that says in words what the game is. It is for every program, so that it reads as an assumption about the salted hash and does not mention the adversary, the tree or the extractor.
- The three densities in the hypothesis are defined quantities (the largest chance that one try draws a bad challenge, for a proof's challenges with the proof of work before them counted in), each with a proved theorem that bounds it by a number. The conclusion has the numbers, so that the hypothesis assumes nothing about how rare bad challenges are and leanVM's analysis is used inside the theorem's proof.
- The bounds in the hypothesis are the ones a reader expects for each game, built from terms with a meaning (`birthday`, `storedData`, a density times the number of evaluations). They are not rounded and not merged into one term; rounding belongs in the conclusion.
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
    (hKeccak : ∀ (P : MachineProgram) (budget : ℕ),
      let evaluations := P.keccakEvaluations G keccakCost budget
      -- Collisions: two different salted hash inputs with one digest.
      Pr[salt | ∃ output ∈ P.output G salt budget, HasCollision G salt output] ≤
        2 * birthday evaluations + storedData P.bits evaluations ∧
      -- A proof with a group of Fiat–Shamir challenges that is bad for the data committed before it.
      Pr[salt | ∃ output ∈ P.output G salt budget, HasBadProofChallenge G salt output] ≤
        2 * (evaluations * badProofChallengeDensity G + 7 * birthday evaluations) +
          storedData P.bits evaluations ∧
      -- Child claims for which the challenge that combines them is bad.
      Pr[salt | ∃ output ∈ P.output G salt budget, HasBadBatchingChallenge G salt output] ≤
        2 * (evaluations * badBatchingChallengeDensity + 7 * birthday evaluations) +
          storedData P.bits evaluations ∧
      -- A data matrix that passes the membership test with a row that is not a codeword.
      Pr[salt | ∃ output ∈ P.output G salt budget, HasBadMembershipChallenge G salt output] ≤
        2 * (evaluations * badMembershipChallengeDensity + 7 * birthday evaluations) +
          storedData P.bits evaluations)
    (A : MachineProgram) (budget proofs size : ℕ) :
    -- Steps to extract the tree from the adversary's output.
    let extractionTime := 2 ^ 58 * (proofs + 1) + 2 ^ 39 * proofs ^ 2 + 2 ^ 17 * size
    -- Keccak evaluations to check what was extracted.
    let checkingWork := 2 ^ 24 * (proofs + 1) + 4 * size
    let evaluations := (budget + extractionTime) / keccakCost + checkingWork
    Pr[salt | ∃ output ∈ A.output G salt budget,
        RootAccepted G salt output ∧ ¬ ClaimsHeld G salt output ∧ Aware G salt output ∧
        proofCount G salt output ≤ proofs ∧ output.size ≤ size] ≤
      2 * evaluations * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * birthday evaluations +
        4 * storedData (A.bits + extractorBits G) evaluations
```

with

```lean
/-- Among `evaluations` Keccak-f evaluations, two outputs agree on the 256 bits of a digest, or two
states agree on the part of the state a digest does not show. -/
def birthday (evaluations : ℝ≥0∞) : ℝ≥0∞ := evaluations ^ 2 * (2⁻¹ ^ 256 + 2⁻¹ ^ 508)

/-- What `bits` of data computed before the salt was drawn can add. -/
def storedData (bits : ℕ) (evaluations : ℝ≥0∞) : ℝ≥0∞ := 24 * (bits + 512) * evaluations * 2⁻¹ ^ 256
```

- The factor `2` in each bound of the hypothesis is the factor of the transfer from preset edges to stored data; the bracket is the bound for an ideal permutation without stored data.
- With the salted guest's own proofs in place, `G` and `hG` go, every name loses its argument `G`, and `extractorBits` is a number. Nothing else differs.

The numerals that follow from proofs and may change: the constants of `extractionTime` (`2^58`, `2^39`, `2^17`) and of `checkingWork` (`2^24`, `4`), each the least power of two, or small integer, that the price formulas give; the `7`, the count of collision-type events in the ideal-model proof of a challenge game; the constant `24` and the offset `512` of `storedData`; the decoder bounds in `G.Correct`.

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

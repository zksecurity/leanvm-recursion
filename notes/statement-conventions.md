# Conventions for the end statement

Working note. It records what the project's owner asked of the end theorem and of the definitions it mentions, so that a later change to the statement does not undo it. Every brief for a task that touches statements includes this file.

## The shape

- One end theorem, `aggregationSoundness`. A replaced result is removed, not kept beside the new one.
- The hypothesis on Keccak is written out in the theorem: one hypothesis with four conjuncts, one per game, each with a comment that says in words what the game is. It is for every program, so that it reads as an assumption about the salted hash and does not mention the adversary, the tree or the extractor.
- The three errors in the hypothesis are defined quantities (the share of bad challenges), and the conclusion has the numbers, so that leanVM's analysis is used inside the theorem's proof.
- The probability is written out with the notation `Pr[salt | …]`, in the same form for the hypothesis and the conclusion: `∃ output ∈ P.output G salt budget, …`.
- Awareness and collisions are conditions of the event on the left-hand side, in positive form (`Aware`).
- The bound is a formula in the adversary's budget, not one number. `keccakCost`, the steps one Keccak-f evaluation costs the adversary, is a parameter; no value of it is fixed in a statement, and leanVM's compiled price of Keccak-f is not used as one.
- No parameter that only one value ever fills (no decoder parameter, no depth where the node bound makes it redundant). The extractor is a definition, not an existential.
- The conclusion does not carry the proof's bookkeeping: its quantities are closed formulas with names.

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

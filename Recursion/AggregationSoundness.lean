/-
  Recursion.AggregationSoundness

  The end statement: soundness of recursive aggregation for the salted leanVM, under one hypothesis
  on Keccak.
-/

import Recursion.Bounded.Soundness
import Recursion.GuestCorrect
import RecursionStatement.AggregationSoundness

/-!
# Soundness of aggregation

**The theorem** (`aggregationSoundness`). The guest is the salted aggregation program
(`saltedGuest`), which is correct (`saltedGuest_correct`); the names of the statement are the
definitions for a general guest at it (`RecursionStatement/AggregationSoundness.lean`). Programs
are oracle programs (`OracleProgram`): programs of leanVM's cost machine that may ask for a
permutation of the Keccak state, forward or backward, at one step a call. Assume that in each of
the four games (`Game`), for every running time and every number of bits, the advantage against
Keccak-f[1600] (`Game.advantage keccakF`: the most a program of at most that many bits wins the
game within that time, its records' check included) is at most twice the average advantage against
a uniformly random permutation (`𝔼[f | game.advantage f time bits]`).

Then for every adversary `A`, running time, number of proofs and size, under two range hypotheses
on them, the probability over the salt that `A`'s output (`AdversaryOutput`) has an accepted root
(`RootAccepted`), that `A` is aware (`Aware`), that the tree extracted from it has at most `proofs`
proofs (`proofCount`), that the output has size at most `size`, and that the extracted witnesses
are not valid (`WitnessesExtracted`) is at most the total work, the adversary's time and the
extractor's, times `2^-122`. The range hypotheses bound the total work and the adversary's bits by
`2^100` and the number of proofs by `2^15`.

**The exact bound** (`aggregationSoundnessExact`): under the same hypothesis, for an adversary of
at most `2^100` bits and a work of at most `2^120`, the probability is at most
`4 · work · (2^-128 + 2^-177) + 88 · birthday work + 8 · storedData (A.bits + extractorBits) work`,
with `work = aggregationWork time proofs size`, the reduction's time and half of it. The end theorem
is its rounding.

**The figures** (`aggregationFigures`): at `2^60` steps and at most `2^100` bits, at most `2^-61`
for `40` proofs and outputs of size at most `2^45`, `2^-59` for `273` and `2^48`, and `2^-57` for
`1,300` and `2^50`.

The three are the theorems for a general correct guest (`Recursion/Bounded/Soundness.lean`) at the
salted guest.

**The definitions it names here.**

* `aggregationExtractor`: the program that extracts the tree, the salted tree extractor
  (`treeProgramOf`) at the node extractor of the salted guest (`nodeExtractorOf`).
* `extractorBits`: the bits the reduction adds to the adversary's program, at that extractor
  (`oracleReductionBits`).
-/

namespace Recursion

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash Recursion.Salted Recursion.NodeExtractor Recursion.ErasureTree
open Recursion.Bounded
open LeanVM.SaltedGuest.End (saltedGuest)
open scoped ENNReal

/-- **The aggregation extractor**: the salted tree extractor's program (`treeProgramOf`) at the
node extractor of the salted guest (`nodeExtractorOf saltedGuest acceptedProofSize`, the program
`nodeProgramOf saltedGuest.program`). On the seed, a depth and the adversary's output, it outputs
the distinct nodes of the tree extracted under the seed to that depth. It is
`aggregationExtractorFor` at the salted guest. -/
noncomputable def aggregationExtractor : MachineProgram := aggregationExtractorFor saltedGuest

/-- **The bits the reduction adds to the adversary's program**: the bits of the aggregation
extractor's, the records writer's and the records checker's programs, of the reduction's entry,
resumption and finish, and of the index at which the adversary's program is placed
(`oracleReductionBits`). It is `extractorBitsFor` at the salted guest. -/
noncomputable def extractorBits : ℕ := extractorBitsFor saltedGuest

/-- **Soundness of aggregation, the exact bound.** Under the hypothesis on Keccak of
`aggregationSoundness`, for every adversary `A` of at most `2^100` bits and every running time,
number of proofs and size whose work (`aggregationWork`, the reduction's time and half of it) is at
most `2^120`, the event of `aggregationSoundness` has probability at most
`4 · work · (2^-128 + 2^-177) + 88 · birthday work + 8 · storedData (A.bits + extractorBits) work`.

The proof leaves slack that a sharper argument could recover: the reduction's `17` steps a call to
forward the adversary's calls, which make the adversary's time count `19/2` times in the reduction's;
the `3/2` of the ideal adversary's static split of the reduction's time into at most half of it in
calls and all of it in checking; and the rounding of the node extractor's price to `2^54` steps. -/
theorem aggregationSoundnessExact
    (hKeccak : ∀ (game : Game) (time bits : ℕ),
      game.advantage keccakF time bits ≤ 2 * 𝔼[f | game.advantage f time bits])
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : aggregationWork time proofs size ≤ 2 ^ 120) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.output keccakF salt time,
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted salt output] ≤
      4 * (aggregationWork time proofs size : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        88 * birthday (aggregationWork time proofs size) +
        8 * storedData (A.bits + extractorBits) (aggregationWork time proofs size) :=
  aggregationSoundnessExact_of_correct saltedGuest saltedGuest_correct hKeccak A time proofs size
    hWork hBits

/-- **Soundness of aggregation.** If in each of the four games, for every running time and number
of bits, Keccak-f[1600] is at most twice as easy as the average permutation, then for every
adversary `A`, running time, number of proofs and size within the range hypotheses, the root of
`A`'s output is accepted, `A` is aware, the extracted tree has at most `proofs` proofs, the output
has size at most `size` and the extracted witnesses are not valid with probability at most
`(time + 2^52 · proofs + 2^14 · size) · 2^-122`. The bound `2^15` on `proofs` goes with the
coefficient `2^52`; a larger bound goes with a larger coefficient (`2^55` at `2^19`). -/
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
      (time + 2 ^ 52 * proofs + 2 ^ 14 * size) * 2⁻¹ ^ 122 :=
  aggregationSoundness_of_correct saltedGuest saltedGuest_correct hKeccak A time proofs size hWork
    hBits hProofs

/-- **The figures**: under the hypothesis on Keccak, an adversary of at most `2^100` bits running
`2^60` steps passes the event with at most `40` proofs and an output of size at most `2^45` with
probability at most `2^-61`, with `273` proofs and `2^48` at most `2^-59`, and with `1,300` proofs
and `2^50` at most `2^-57`. -/
theorem aggregationFigures
    (hKeccak : ∀ (game : Game) (time bits : ℕ),
      game.advantage keccakF time bits ≤ 2 * 𝔼[f | game.advantage f time bits])
    (A : OracleProgram) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.output keccakF salt (2 ^ 60),
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ (40 : ℕ) ∧ output.size ≤ 2 ^ 45 ∧
        ¬ WitnessesExtracted salt output] ≤ 2⁻¹ ^ 61 ∧
    Pr[salt | ∃ output ∈ A.output keccakF salt (2 ^ 60),
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ (273 : ℕ) ∧ output.size ≤ 2 ^ 48 ∧
        ¬ WitnessesExtracted salt output] ≤ 2⁻¹ ^ 59 ∧
    Pr[salt | ∃ output ∈ A.output keccakF salt (2 ^ 60),
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ (1300 : ℕ) ∧ output.size ≤ 2 ^ 50 ∧
        ¬ WitnessesExtracted salt output] ≤ 2⁻¹ ^ 57 :=
  aggregationFigures_of_correct saltedGuest saltedGuest_correct hKeccak A hBits

end Recursion

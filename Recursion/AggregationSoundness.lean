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

**The model.** Programs are oracle programs (`OracleProgram`): programs of leanVM's cost machine
that may ask for a permutation of the Keccak state, forward or backward, at `c` steps a call, the
price of a call. The theorems hold at every price `c ≥ 1`. Nothing is assumed about what computing
Keccak-f[1600] on the machine costs; a reader who takes the theorems at a larger `c` as statements
about all computations assumes that Keccak-f[1600] is not computed on the machine in fewer than `c`
steps.

**The theorem** (`aggregationSoundness`). The guest is the salted aggregation program
(`saltedGuest`), which is correct (`saltedGuest_correct`); the names of the statement are the
definitions for a general guest at it (`RecursionStatement/AggregationSoundness.lean`). Assume that
in each of the four games (`collisionGame`, `proofChallengeGame`, `batchingGame`, `membershipGame`)
Keccak-f[1600] is at most twice as easy as the average permutation (`KeccakAsHardAsRandom c`): for
every running time and every number of bits, the advantage against Keccak-f[1600]
(`game.advantage c keccakF`: the most a program of at most that many bits wins the game within that
time, its output's check included) is at most twice the average advantage against a uniformly
random permutation.

Then for every adversary `A`, running time, number of proofs and size, under three range hypotheses
on them, the probability over the salt that `A`'s output (`AdversaryOutput`) has an accepted root
(`RootAccepted`), that `A` is aware (`Aware`), that the tree extracted from it has at most `proofs`
proofs (`proofCount`), that the output has size at most `size`, and that the extracted witnesses
are not valid (`WitnessesExtracted`) is at most
`(time + 2^52 · proofs + 2^14 · size + (c - 1) · (2^22 · proofs + size + 2^31)) / (c + 1) · 2^-121`:
the adversary's time and the extractor's steps divided by `c + 1`, the least a call costs with its
round, and the evaluations of checking the records counted once at every price above one step. At
`c = 1` it is `(time + 2^52 · proofs + 2^14 · size) · 2^-122`. The range hypotheses bound the
adversary's time and the extractor's steps, and the adversary's bits, by `2^100` and the number of
proofs by `2^15`.

**The exact bound** (`aggregationSoundnessExact`): under the same hypotheses on Keccak, for an
adversary of at most `2^100` bits and a work of at most `2^117`, the probability is at most
`4 · work · (2^-128 + 2^-177) + 88 · birthday work + 8 · storedData (A.bits + extractorBits) work`,
with `work = aggregationWork c time proofs size`, the reduction's time divided by `c + 1` and by `c`.
The end theorem is its rounding.

**The figures** (`aggregationFigures`, `aggregationFigures1024`): at `2^60` steps and at most
`2^100` bits, at a call price of one step at most `2^-61` for `40` proofs and outputs of size at
most `2^45`, `2^-59` for `273` and `2^48`, and `2^-57` for `1,300` and `2^50`; at a call price of
`2^10` steps, `2^-70`, `2^-68` and `2^-66`.

These are the theorems for a general correct guest (`Recursion/Bounded/Soundness.lean`) at the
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

/-- **Soundness of aggregation, the exact bound.** At a call price `c ≥ 1`, under the hypotheses
on Keccak of `aggregationSoundness`, for every adversary `A` of at most `2^100` bits and every
running time, number of proofs and size whose work (`aggregationWork`, the reduction's time divided
by `c + 1` and by `c`) is at most `2^117`, the event of `aggregationSoundness` has probability at
most `4 · work · (2^-128 + 2^-177) + 88 · birthday work + 8 · storedData (A.bits + extractorBits)
work`.

The proof leaves slack that a sharper argument could recover: the reduction's `17` steps a call to
forward the adversary's calls, which make the adversary's time count `(c + 18) / (c + 1)` times in
the reduction's; the static split of the reduction's time into at most `1 / (c + 1)` of it in calls
and `1 / c` of it in checking; and the rounding of the node extractor's price to `2^54` steps. -/
theorem aggregationSoundnessExact (c : ℕ) (hc : 1 ≤ c)
    (hCollision : KeccakAsHardAsRandom c collisionGame)
    (hProof : KeccakAsHardAsRandom c proofChallengeGame)
    (hBatching : KeccakAsHardAsRandom c batchingGame)
    (hMembership : KeccakAsHardAsRandom c membershipGame)
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : aggregationWork c time proofs size ≤ 2 ^ 117) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.output c keccakF salt time,
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted salt output] ≤
      4 * (aggregationWork c time proofs size : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        88 * birthday (aggregationWork c time proofs size) +
        8 * storedData (A.bits + extractorBits) (aggregationWork c time proofs size) :=
  aggregationSoundnessExact_of_correct saltedGuest saltedGuest_correct c hc hCollision hProof
    hBatching hMembership A time proofs size hWork hBits

/-- **Soundness of aggregation.** At a call price `c ≥ 1`: if in each of the four games, for every
running time and number of bits, Keccak-f[1600] is at most twice as easy as the average
permutation, then for every adversary `A`, running time, number of proofs and size within the range
hypotheses, the root of `A`'s output is accepted, `A` is aware, the extracted tree has at most
`proofs` proofs, the output has size at most `size` and the extracted witnesses are not valid with
probability at most
`(time + 2^52 · proofs + 2^14 · size + (c - 1) · (2^22 · proofs + size + 2^31)) / (c + 1) · 2^-121`,
which at `c = 1` is `(time + 2^52 · proofs + 2^14 · size) · 2^-122`. The bound `2^15` on `proofs`
goes with the coefficient `2^52`. -/
theorem aggregationSoundness (c : ℕ) (hc : 1 ≤ c)
    -- Keccak-f is at most twice as easy as the average permutation in each of the four games,
    -- for programs of the same running time and length, at `c` steps a call.
    (hCollision : KeccakAsHardAsRandom c collisionGame)
    (hProof : KeccakAsHardAsRandom c proofChallengeGame)
    (hBatching : KeccakAsHardAsRandom c batchingGame)
    (hMembership : KeccakAsHardAsRandom c membershipGame)
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : time + 2 ^ 52 * proofs + 2 ^ 14 * size ≤ 2 ^ 100) (hBits : A.bits ≤ 2 ^ 100)
    (hProofs : proofs ≤ 2 ^ 15) :
    Pr[salt | ∃ output ∈ A.output c keccakF salt time,
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted salt output] ≤
      (time + 2 ^ 52 * proofs + 2 ^ 14 * size + (c - 1) * (2 ^ 22 * proofs + size + 2 ^ 31)) /
        (c + 1) * 2⁻¹ ^ 121 :=
  aggregationSoundness_of_correct saltedGuest saltedGuest_correct c hc hCollision hProof hBatching
    hMembership A time proofs size hWork hBits hProofs

/-- **The figures at one step a call**: under the hypotheses on Keccak at a call price of one step,
an adversary of at most `2^100` bits running `2^60` steps passes the event with at most `40` proofs
and an output of size at most `2^45` with probability at most `2^-61`, with `273` proofs and `2^48`
at most `2^-59`, and with `1,300` proofs and `2^50` at most `2^-57`. -/
theorem aggregationFigures
    (hCollision : KeccakAsHardAsRandom 1 collisionGame)
    (hProof : KeccakAsHardAsRandom 1 proofChallengeGame)
    (hBatching : KeccakAsHardAsRandom 1 batchingGame)
    (hMembership : KeccakAsHardAsRandom 1 membershipGame)
    (A : OracleProgram) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.output 1 keccakF salt (2 ^ 60),
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ (40 : ℕ) ∧ output.size ≤ 2 ^ 45 ∧
        ¬ WitnessesExtracted salt output] ≤ 2⁻¹ ^ 61 ∧
    Pr[salt | ∃ output ∈ A.output 1 keccakF salt (2 ^ 60),
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ (273 : ℕ) ∧ output.size ≤ 2 ^ 48 ∧
        ¬ WitnessesExtracted salt output] ≤ 2⁻¹ ^ 59 ∧
    Pr[salt | ∃ output ∈ A.output 1 keccakF salt (2 ^ 60),
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ (1300 : ℕ) ∧ output.size ≤ 2 ^ 50 ∧
        ¬ WitnessesExtracted salt output] ≤ 2⁻¹ ^ 57 :=
  aggregationFigures_of_correct saltedGuest saltedGuest_correct hCollision hProof hBatching
    hMembership A hBits

/-- **The figures at `2^10` steps a call**: under the hypotheses on Keccak at a call price of `2^10`
steps, an adversary of at most `2^100` bits running `2^60` steps passes the event with at most `40`
proofs and an output of size at most `2^45` with probability at most `2^-70`, with `273` proofs and
`2^48` at most `2^-68`, and with `1,300` proofs and `2^50` at most `2^-66`. -/
theorem aggregationFigures1024
    (hCollision : KeccakAsHardAsRandom (2 ^ 10) collisionGame)
    (hProof : KeccakAsHardAsRandom (2 ^ 10) proofChallengeGame)
    (hBatching : KeccakAsHardAsRandom (2 ^ 10) batchingGame)
    (hMembership : KeccakAsHardAsRandom (2 ^ 10) membershipGame)
    (A : OracleProgram) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.output (2 ^ 10) keccakF salt (2 ^ 60),
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ (40 : ℕ) ∧ output.size ≤ 2 ^ 45 ∧
        ¬ WitnessesExtracted salt output] ≤ 2⁻¹ ^ 70 ∧
    Pr[salt | ∃ output ∈ A.output (2 ^ 10) keccakF salt (2 ^ 60),
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ (273 : ℕ) ∧ output.size ≤ 2 ^ 48 ∧
        ¬ WitnessesExtracted salt output] ≤ 2⁻¹ ^ 68 ∧
    Pr[salt | ∃ output ∈ A.output (2 ^ 10) keccakF salt (2 ^ 60),
        RootAccepted salt output ∧ Aware salt output ∧
        proofCount salt output ≤ (1300 : ℕ) ∧ output.size ≤ 2 ^ 50 ∧
        ¬ WitnessesExtracted salt output] ≤ 2⁻¹ ^ 66 :=
  aggregationFigures1024_of_correct saltedGuest saltedGuest_correct hCollision hProof hBatching
    hMembership A hBits

end Recursion

/-
  Recursion.Bounded.Soundness

  Soundness of aggregation for a general correct salted guest: the exact bound, its rounding and
  the figures, of which the end theorems are the instances at the salted guest.
-/

import Recursion.Bounded.Assembly

/-!
# Soundness of aggregation for a general correct guest

For a salted guest `G` that is correct (`SaltedGuest.Correct`), at a call price `c ≥ 1`, under the
hypotheses on Keccak at `G` for its four games (`KeccakAsHardAsRandomFor G c`):

* `aggregationSoundnessExact_of_correct`: for an adversary of at most `2^100` bits and a work of
  at most `2^117`, the event has probability at most
  `4 · work · (2^-128 + 2^-177) + 88 · birthday work +
  8 · storedData (A.bits + extractorBitsFor G) work`, with `work = aggregationWork c time proofs size`;
* `aggregationSoundness_of_correct`: under the range hypotheses, at most
  `(time + 2^52 · proofs + 2^14 · size + (c - 1) · (2^22 · proofs + size + 2^31)) / (c + 1) ·
  2^-121`;
* `aggregationFigures_of_correct`: at one step a call and `2^60` steps, `2^-61`, `2^-59` and
  `2^-57` for `40`, `273` and `1,300` proofs and outputs of size at most `2^45`, `2^48` and `2^50`;
  `aggregationFigures1024_of_correct`: the same at `2^10` steps a call, `2^-70`, `2^-68` and
  `2^-66`.

The definitions for a general guest:

* `aggregationExtractorFor G`: the salted tree extractor (`treeProgramOf`) at the node extractor
  of `G` (`nodeExtractorOf G acceptedProofSize`).
* `extractorBitsFor G`: the bits the reduction adds to the adversary's program, at that extractor
  (`oracleReductionBits`).
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash Recursion.Salted Recursion.NodeExtractor Recursion.ErasureTree
open scoped ENNReal

/-- **The aggregation extractor** of a guest `G`: the salted tree extractor's program
(`treeProgramOf`) at the node extractor of `G` (`nodeExtractorOf G acceptedProofSize`, the program
`nodeProgramOf G.program`). On the seed, a depth and the adversary's output, it outputs the
distinct nodes of the tree extracted under the seed to that depth. -/
def aggregationExtractorFor (G : SaltedGuest) : MachineProgram :=
  treeProgramOf G (nodeExtractorOf G acceptedProofSize)

/-- **The bits the reduction adds to the adversary's program** for a guest `G`: the bits of the
aggregation extractor's, the records writer's and the records checker's programs, of the
reduction's entry, resumption and finish, and of the index at which the adversary's program is
placed (`oracleReductionBits`). -/
def extractorBitsFor (G : SaltedGuest) : ℕ := oracleReductionBits (aggregationExtractorFor G)

/-- **Soundness of aggregation for a correct guest, the exact bound.** For a correct salted guest
`G`, at a call price `c ≥ 1`, under the hypotheses on Keccak at `G`, for every adversary `A` of at
most `2^100` bits and every running time, number of proofs and size whose work (`aggregationWork`,
the reduction's time divided by `c + 1` and by `c`) is at most `2^117`, the event has probability at
most `4 · work · (2^-128 + 2^-177) + 88 · birthday work + 8 · storedData (A.bits + extractorBitsFor
G) work`.

The proof leaves slack that a sharper argument could recover: the reduction's `17` steps a call to
forward the adversary's calls, which make the adversary's time count `(c + 18) / (c + 1)` times in
the reduction's; the static split of the reduction's time into at most `1 / (c + 1)` of it in calls
and `1 / c` of it in checking; and the rounding of the node extractor's price to `2^54` steps. -/
theorem aggregationSoundnessExact_of_correct (G : SaltedGuest) (hG : G.Correct) (c : ℕ)
    (hc : 1 ≤ c)
    (hCollision : KeccakAsHardAsRandomFor G c (collisionGameFor G))
    (hProof : KeccakAsHardAsRandomFor G c (proofChallengeGameFor G))
    (hBatching : KeccakAsHardAsRandomFor G c (batchingGameFor G))
    (hMembership : KeccakAsHardAsRandomFor G c (membershipGameFor G))
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : aggregationWork c time proofs size ≤ 2 ^ 117) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.outputFor G c keccakF salt time,
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤
      4 * (aggregationWork c time proofs size : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        88 * birthday (aggregationWork c time proofs size) +
        8 * storedData (A.bits + extractorBitsFor G) (aggregationWork c time proofs size) :=
  event_le_exact G hG c hc hCollision hProof hBatching hMembership A time proofs size hWork hBits

/-- **Soundness of aggregation for a correct guest.** For a correct salted guest `G`, at a call
price `c ≥ 1`: if in each of the four games at `G`, for every running time and number of bits,
Keccak-f[1600] is at most twice as easy as the average permutation, then for every adversary `A`,
running time, number of proofs and size within the range hypotheses, the event has probability at
most `(time + 2^52 · proofs + 2^14 · size + (c - 1) · (2^22 · proofs + size + 2^31)) / (c + 1) ·
2^-121`. The bound `2^15` on `proofs` goes with the coefficient `2^52`. -/
theorem aggregationSoundness_of_correct (G : SaltedGuest) (hG : G.Correct) (c : ℕ) (hc : 1 ≤ c)
    (hCollision : KeccakAsHardAsRandomFor G c (collisionGameFor G))
    (hProof : KeccakAsHardAsRandomFor G c (proofChallengeGameFor G))
    (hBatching : KeccakAsHardAsRandomFor G c (batchingGameFor G))
    (hMembership : KeccakAsHardAsRandomFor G c (membershipGameFor G))
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : time + 2 ^ 52 * proofs + 2 ^ 14 * size ≤ 2 ^ 100) (hBits : A.bits ≤ 2 ^ 100)
    (hProofs : proofs ≤ 2 ^ 15) :
    Pr[salt | ∃ output ∈ A.outputFor G c keccakF salt time,
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤
      (time + 2 ^ 52 * proofs + 2 ^ 14 * size + (c - 1) * (2 ^ 22 * proofs + size + 2 ^ 31)) /
        (c + 1) * 2⁻¹ ^ 121 := by
  sorry

/-- **The figures for a correct guest at one step a call**: for a correct salted guest `G` under
the hypotheses on Keccak at `G` at a call price of one step, an adversary of at most `2^100` bits
running `2^60` steps passes the event with at most `40` proofs and an output of size at most `2^45`
with probability at most `2^-61`, with `273` proofs and `2^48` at most `2^-59`, and with `1,300`
proofs and `2^50` at most `2^-57`. -/
theorem aggregationFigures_of_correct (G : SaltedGuest) (hG : G.Correct)
    (hCollision : KeccakAsHardAsRandomFor G 1 (collisionGameFor G))
    (hProof : KeccakAsHardAsRandomFor G 1 (proofChallengeGameFor G))
    (hBatching : KeccakAsHardAsRandomFor G 1 (batchingGameFor G))
    (hMembership : KeccakAsHardAsRandomFor G 1 (membershipGameFor G))
    (A : OracleProgram) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.outputFor G 1 keccakF salt (2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (40 : ℕ) ∧ output.size ≤ 2 ^ 45 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 61 ∧
    Pr[salt | ∃ output ∈ A.outputFor G 1 keccakF salt (2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (273 : ℕ) ∧ output.size ≤ 2 ^ 48 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 59 ∧
    Pr[salt | ∃ output ∈ A.outputFor G 1 keccakF salt (2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (1300 : ℕ) ∧ output.size ≤ 2 ^ 50 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 57 := by
  sorry

/-- **The figures for a correct guest at `2^10` steps a call**: for a correct salted guest `G`
under the hypotheses on Keccak at `G` at a call price of `2^10` steps, an adversary of at most
`2^100` bits running `2^60` steps passes the event with at most `40` proofs and an output of size at
most `2^45` with probability at most `2^-70`, with `273` proofs and `2^48` at most `2^-68`, and with
`1,300` proofs and `2^50` at most `2^-66`. -/
theorem aggregationFigures1024_of_correct (G : SaltedGuest) (hG : G.Correct)
    (hCollision : KeccakAsHardAsRandomFor G (2 ^ 10) (collisionGameFor G))
    (hProof : KeccakAsHardAsRandomFor G (2 ^ 10) (proofChallengeGameFor G))
    (hBatching : KeccakAsHardAsRandomFor G (2 ^ 10) (batchingGameFor G))
    (hMembership : KeccakAsHardAsRandomFor G (2 ^ 10) (membershipGameFor G))
    (A : OracleProgram) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 10) keccakF salt (2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (40 : ℕ) ∧ output.size ≤ 2 ^ 45 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 70 ∧
    Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 10) keccakF salt (2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (273 : ℕ) ∧ output.size ≤ 2 ^ 48 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 68 ∧
    Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 10) keccakF salt (2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (1300 : ℕ) ∧ output.size ≤ 2 ^ 50 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 66 := by
  sorry

end Recursion.Bounded

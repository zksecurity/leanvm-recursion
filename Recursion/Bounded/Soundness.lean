/-
  Recursion.Bounded.Soundness

  Soundness of aggregation for a general correct salted guest: the exact bound, its rounding and
  the figures, of which the end theorems are the instances at the salted guest.
-/

import Recursion.Bounded.Assembly

/-!
# Soundness of aggregation for a general correct guest

For a salted guest `G` that is correct (`SaltedGuest.Correct`), at a call price `c`, under the
hypotheses on Keccak at `G` for its four games (`KeccakAsHardAsRandomFor G c`):

* `aggregationSoundnessExact_of_correct`: at `c ≥ 1`, for an adversary of at most `2^100` bits and
  a work of at most `2^117`, the event has probability at most
  `4 · work · (2^-128 + 2^-177) + 88 · birthday work +
  8 · storedData (A.bits + extractorBitsFor G) work`, with
  `work = aggregationWorkFor G c time proofs size`;
* `aggregationSoundness_of_correct`: at `c ≥ 16`, for a guest whose seed takes at most `2^21`
  evaluations, under the range hypotheses, at most
  `((4 · time + 2^51 · proofs + 2^12 · size) / c + 2^15 · time / c^2 + 2^25 · proofs + size) ·
  2^-124`;
* `aggregationFigures_of_correct`: an adversary of `2^12 · 2^60` steps at `c = 2^12`, for `40`,
  `273` and `1,300` proofs and outputs of size at most `2^45`, `2^48` and `2^50`: at most `2^-61`
  in each of the three, by the exact bound.

The definitions for a general guest:

* `aggregationExtractorFor G`: the salted tree extractor (`treeProgramOf`) at the node extractor
  of `G` (`nodeExtractorOf G acceptedProofSize`).
* `extractorBitsFor G`: the bits the reduction adds to the adversary's program, at the preparation's
  program, the record reader and that extractor (`oracleReductionBits`).
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash Recursion.Salted Recursion.NodeExtractor Recursion.ErasureTree
open scoped ENNReal

/-- **The aggregation extractor** of a guest `G`: the salted tree extractor's program
(`treeProgramOf`) at the node extractor of `G` (`nodeExtractorOf G acceptedProofSize`, the program
`nodeProgramOf G.program`). On the seed, a depth and the prepared output (`preparedOutput`), it
outputs the distinct nodes of the tree extracted under the seed to that depth. -/
def aggregationExtractorFor (G : SaltedGuest) : MachineProgram :=
  treeProgramOf G (nodeExtractorOf G acceptedProofSize)

/-- **The bits the reduction adds to the adversary's program** for a guest `G`: the bits of the
preparation's, the record reader's, the aggregation extractor's and the records writer's
programs, of the reduction's entry, resumption, finish and its rest, and of the index at which the
adversary's program is placed (`oracleReductionBits`). -/
def extractorBitsFor (G : SaltedGuest) : ℕ :=
  oracleReductionBits Prepare.preparationProgram Record.readerProgram (aggregationExtractorFor G)

/-- **Soundness of aggregation for a correct guest, the exact bound.** For a correct salted guest
`G`, at a call price `c ≥ 1`, under the hypotheses on Keccak at `G`, for every adversary `A` of at
most `2^100` bits and every running time, number of proofs and size whose work
(`aggregationWorkFor`, the reduction's time divided by `c + 1` and by `c`) is at most `2^117`, the
event has probability at most `4 · work · (2^-128 + 2^-177) + 88 · birthday work +
8 · storedData (A.bits + extractorBitsFor G) work`.

The adversary's recorded calls, at most `time / (c + 1)`, each cost the reduction `33` steps to
forward and record, the record reader's `readCallPrice` steps at the index's levels, and `6`
evaluations of the list's keyed hashes in the collision and proof games. The proof leaves slack
that a sharper argument could recover: the static split of the reduction's time into at most
`1 / (c + 1)` of it in calls and `1 / c` of it in checking, and the rounding of a node's extraction
to `2^51` steps. -/
theorem aggregationSoundnessExact_of_correct (G : SaltedGuest) (hG : G.Correct) (c : ℕ)
    (hc : 1 ≤ c)
    (hCollision : KeccakAsHardAsRandomFor G c (collisionGameFor G))
    (hProof : KeccakAsHardAsRandomFor G c (proofChallengeGameFor G))
    (hBatching : KeccakAsHardAsRandomFor G c (batchingGameFor G))
    (hMembership : KeccakAsHardAsRandomFor G c (membershipGameFor G))
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : aggregationWorkFor G c time proofs size ≤ 2 ^ 117) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.outputFor G c keccakF salt time,
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤
      4 * (aggregationWorkFor G c time proofs size : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        88 * birthday (aggregationWorkFor G c time proofs size) +
        8 * storedData (A.bits + extractorBitsFor G) (aggregationWorkFor G c time proofs size) :=
  event_le_exact G hG c hc hCollision hProof hBatching hMembership A time proofs size hWork hBits

/-- **Soundness of aggregation for a correct guest.** For a correct salted guest `G` whose seed
takes at most `2^21` evaluations, at a call price `c ≥ 16`: if in each of the four games at `G`, for
every running time and number of bits, Keccak-f[1600] is at most twice as easy as the average
permutation, then for every adversary `A`, running time, number of proofs and size within the
range hypotheses, the event has probability at most
`((4 · time + 2^51 · proofs + 2^12 · size) / c + 2^15 · time / c^2 + 2^25 · proofs + size) ·
2^-124`: the adversary's time and the extractor's steps divided by `c`; the record reader's steps
for the adversary's recorded calls, at most `time / (c + 1)`, divided by `c` twice; the
evaluations of checking the records, `6` a recorded call in `4 · time / c` and the rest in full,
and the preparation's calls for the permutation, at most a `12`th of the size and `7`. -/
theorem aggregationSoundness_of_correct (G : SaltedGuest) (hG : G.Correct)
    (hSeed : seedEvaluations G ≤ 2 ^ 21) (c : ℕ) (hc : 16 ≤ c)
    (hCollision : KeccakAsHardAsRandomFor G c (collisionGameFor G))
    (hProof : KeccakAsHardAsRandomFor G c (proofChallengeGameFor G))
    (hBatching : KeccakAsHardAsRandomFor G c (batchingGameFor G))
    (hMembership : KeccakAsHardAsRandomFor G c (membershipGameFor G))
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : (4 * time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 15 * time / c ^ 2 +
      2 ^ 25 * proofs + size ≤ 2 ^ 100)
    (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.outputFor G c keccakF salt time,
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤
      ((4 * time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 15 * time / c ^ 2 +
        2 ^ 25 * proofs + size) * 2⁻¹ ^ 124 := by
  rcases Nat.eq_zero_or_pos proofs with rfl | hp1
  · rw [event_empty_of_zero]
    exact bot_le
  · have hW := aggregationWork_le G hc hp1 hSeed hWork
    have hE : extractorBitsFor G ≤ 2 ^ 65 := by
      have := oracleReductionBits_le G acceptedProofSize hG.decoderBits
      have h := hG.decoderBits
      unfold extractorBitsFor aggregationExtractorFor
      omega
    refine (aggregationSoundnessExact_of_correct G hG c (by omega) hCollision hProof hBatching
      hMembership A time proofs size (hW.trans (by norm_num)) hBits).trans ?_
    exact exact_le_line G hc hp1 hSeed hWork (by omega)

/-- **The figures for a correct guest**: for a correct salted guest `G` whose seed takes at most
`2^21` evaluations, under the hypotheses on Keccak at `G` at the call price `2^12`, an adversary of
at most `2^100` bits running `2^12 · 2^60` steps, which affords `2^60` calls, passes the event with
at most `40` proofs and an output of size at most `2^45` with probability at most `2^-61`, and
likewise with `273` proofs and `2^48`, and with `1,300` proofs and `2^50`. -/
theorem aggregationFigures_of_correct (G : SaltedGuest) (hG : G.Correct)
    (hSeed : seedEvaluations G ≤ 2 ^ 21)
    (hCollision : KeccakAsHardAsRandomFor G (2 ^ 12) (collisionGameFor G))
    (hProof : KeccakAsHardAsRandomFor G (2 ^ 12) (proofChallengeGameFor G))
    (hBatching : KeccakAsHardAsRandomFor G (2 ^ 12) (batchingGameFor G))
    (hMembership : KeccakAsHardAsRandomFor G (2 ^ 12) (membershipGameFor G))
    (A : OracleProgram) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 12) keccakF salt (2 ^ 12 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (40 : ℕ) ∧ output.size ≤ 2 ^ 45 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 61 ∧
    Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 12) keccakF salt (2 ^ 12 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (273 : ℕ) ∧ output.size ≤ 2 ^ 48 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 61 ∧
    Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 12) keccakF salt (2 ^ 12 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (1300 : ℕ) ∧ output.size ≤ 2 ^ 50 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 61 := by
  have hE : extractorBitsFor G ≤ 2 ^ 65 := by
    have := oracleReductionBits_le G acceptedProofSize hG.decoderBits
    have h := hG.decoderBits
    unfold extractorBitsFor aggregationExtractorFor
    omega
  have row : ∀ (proofs size : ℕ), proofs ≤ 1300 → size ≤ 2 ^ 50 →
      Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 12) keccakF salt (2 ^ 12 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 61 := by
    intro proofs size hp hs
    have hW := figures_work_le G hSeed hp hs
    refine (aggregationSoundnessExact_of_correct G hG (2 ^ 12) (by norm_num) hCollision hProof
      hBatching hMembership A (2 ^ 12 * 2 ^ 60) proofs size (by omega) hBits).trans ?_
    exact exact_le_figures G hSeed hp hs (by omega)
  exact ⟨row 40 (2 ^ 45) (by norm_num) (by norm_num), row 273 (2 ^ 48) (by norm_num) (by norm_num),
    row 1300 (2 ^ 50) (by norm_num) (by norm_num)⟩

end Recursion.Bounded

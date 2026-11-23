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
  `((time + 2^55 · proofs + 2^12 · size) / c + 2^25 · proofs + 2 · size) · 2^-124`;
* `aggregationFigures_of_correct`: an adversary of `c · 2^60` steps, at `c = 16` and at
  `c = 2^10`, for `40`, `273` and `1,300` proofs and outputs of size at most `2^45`, `2^48` and
  `2^50`: at `c = 16` at most `2^-63`, `2^-63` and `2^-62`, at `c = 2^10` at most `2^-63`.

The definitions for a general guest:

* `aggregationExtractorFor G`: the salted tree extractor (`treeProgramOf`) at the node extractor
  of `G` (`nodeExtractorOf G acceptedProofSize`).
* `extractorBitsFor G`: the bits the reduction adds to the adversary's program, at the preparation's
  program and that extractor (`oracleReductionBits`).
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
preparation's, the aggregation extractor's, the records writer's and the records checker's
programs, of the reduction's entry, resumption, finish and its rest, and of the index at which the
adversary's program is placed (`oracleReductionBits`). -/
def extractorBitsFor (G : SaltedGuest) : ℕ :=
  oracleReductionBits Prepare.preparationProgram (aggregationExtractorFor G)

/-- **Soundness of aggregation for a correct guest, the exact bound.** For a correct salted guest
`G`, at a call price `c ≥ 1`, under the hypotheses on Keccak at `G`, for every adversary `A` of at
most `2^100` bits and every running time, number of proofs and size whose work
(`aggregationWorkFor`, the reduction's time divided by `c + 1` and by `c`) is at most `2^117`, the
event has probability at most `4 · work · (2^-128 + 2^-177) + 88 · birthday work +
8 · storedData (A.bits + extractorBitsFor G) work`.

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
`((time + 2^55 · proofs + 2^12 · size) / c + 2^25 · proofs + 2 · size) · 2^-124`: the adversary's
time and the extractor's steps divided by `c`, the evaluations of checking the records and the
preparation's calls for the permutation, at most a `12`th of the size and `7`, counted in full. -/
theorem aggregationSoundness_of_correct (G : SaltedGuest) (hG : G.Correct)
    (hSeed : seedEvaluations G ≤ 2 ^ 21) (c : ℕ) (hc : 16 ≤ c)
    (hCollision : KeccakAsHardAsRandomFor G c (collisionGameFor G))
    (hProof : KeccakAsHardAsRandomFor G c (proofChallengeGameFor G))
    (hBatching : KeccakAsHardAsRandomFor G c (batchingGameFor G))
    (hMembership : KeccakAsHardAsRandomFor G c (membershipGameFor G))
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : (time + 2 ^ 55 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size ≤ 2 ^ 100)
    (hBits : A.bits ≤ 2 ^ 100) (hProofs : proofs ≤ 2 ^ 15) :
    Pr[salt | ∃ output ∈ A.outputFor G c keccakF salt time,
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤
      ((time + 2 ^ 55 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size) * 2⁻¹ ^ 124 := by
  rcases Nat.eq_zero_or_pos proofs with rfl | hp1
  · rw [event_empty_of_zero]
    exact bot_le
  · have hW := aggregationWork_le G hc hp1 hProofs hSeed hWork
    have hE : extractorBitsFor G ≤ 2 ^ 65 := by
      have := oracleReductionBits_le G acceptedProofSize hG.decoderBits
      have h := hG.decoderBits
      unfold extractorBitsFor aggregationExtractorFor
      omega
    refine (aggregationSoundnessExact_of_correct G hG c (by omega) hCollision hProof hBatching
      hMembership A time proofs size (hW.trans (by norm_num)) hBits).trans ?_
    exact exact_le_line G hc hp1 hProofs hSeed hWork (by omega)

/-- **A line within a power of two**: where `V ≤ c · (2^k - Y)`, the line
`(V / c + Y) · 2^-124` is at most `2^-(124 - k)`. -/
theorem line_le_pow {c V Y k : ℕ} (hk : k ≤ 124) (hY : Y ≤ 2 ^ k)
    (hV : V ≤ c * (2 ^ k - Y)) :
    ((V : ℝ≥0∞) / c + Y) * 2⁻¹ ^ 124 ≤ 2⁻¹ ^ (124 - k) := by
  have hdiv : (V : ℝ≥0∞) / c ≤ ((2 ^ k - Y : ℕ) : ℝ≥0∞) := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [mul_comm]
    exact_mod_cast hV
  have hsum : (V : ℝ≥0∞) / c + Y ≤ 2 ^ k := by
    calc (V : ℝ≥0∞) / c + Y ≤ ((2 ^ k - Y : ℕ) : ℝ≥0∞) + Y := by gcongr
      _ = ((2 ^ k - Y + Y : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ = 2 ^ k := by rw [Nat.sub_add_cancel hY]; push_cast; ring
  rw [two_inv_pow_eq_mul (124 - k) k, show 124 - k + k = 124 by omega]
  gcongr

/-- **The figures for a correct guest**: for a correct salted guest `G` whose seed takes at most
`2^21` evaluations, under the hypotheses on Keccak at `G` at the call prices `16` and `2^10`, an
adversary of at most `2^100` bits running `c · 2^60` steps, which affords `2^60` calls, passes the
event at `c = 16` with at most `40` proofs and an output of size at most `2^45` with probability at
most `2^-63`, with `273` proofs and `2^48` at most `2^-63`, with `1,300` proofs and `2^50` at most
`2^-62`; at `c = 2^10` with at most `2^-63` in each of the three. -/
theorem aggregationFigures_of_correct (G : SaltedGuest) (hG : G.Correct)
    (hSeed : seedEvaluations G ≤ 2 ^ 21)
    (hKeccak : ∀ c ∈ [16, 2 ^ 10], KeccakAsHardAsRandomFor G c (collisionGameFor G) ∧
      KeccakAsHardAsRandomFor G c (proofChallengeGameFor G) ∧
      KeccakAsHardAsRandomFor G c (batchingGameFor G) ∧
      KeccakAsHardAsRandomFor G c (membershipGameFor G))
    (A : OracleProgram) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.outputFor G 16 keccakF salt (16 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (40 : ℕ) ∧ output.size ≤ 2 ^ 45 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 63 ∧
    Pr[salt | ∃ output ∈ A.outputFor G 16 keccakF salt (16 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (273 : ℕ) ∧ output.size ≤ 2 ^ 48 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 63 ∧
    Pr[salt | ∃ output ∈ A.outputFor G 16 keccakF salt (16 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (1300 : ℕ) ∧ output.size ≤ 2 ^ 50 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 62 ∧
    Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 10) keccakF salt (2 ^ 10 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (40 : ℕ) ∧ output.size ≤ 2 ^ 45 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 63 ∧
    Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 10) keccakF salt (2 ^ 10 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (273 : ℕ) ∧ output.size ≤ 2 ^ 48 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 63 ∧
    Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 10) keccakF salt (2 ^ 10 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (1300 : ℕ) ∧ output.size ≤ 2 ^ 50 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 63 := by
  have line : ∀ (c proofs size k : ℕ), c ∈ [16, 2 ^ 10] → 16 ≤ c →
      (c * 2 ^ 60 + 2 ^ 55 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size ≤ 2 ^ 100 →
      proofs ≤ 2 ^ 15 → k ≤ 124 → 2 ^ 25 * proofs + 2 * size ≤ 2 ^ k →
      c * 2 ^ 60 + 2 ^ 55 * proofs + 2 ^ 12 * size ≤ c * (2 ^ k - (2 ^ 25 * proofs + 2 * size)) →
      Pr[salt | ∃ output ∈ A.outputFor G c keccakF salt (c * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ (124 - k) := by
    intro c proofs size k hmem hc hW hP hk hY hV
    obtain ⟨h1, h2, h3, h4⟩ := hKeccak c hmem
    refine (aggregationSoundness_of_correct G hG hSeed c hc h1 h2 h3 h4 A (c * 2 ^ 60) proofs size
      hW hBits hP).trans ?_
    have e : (((c * 2 ^ 60 : ℕ) : ℝ≥0∞) + 2 ^ 55 * proofs + 2 ^ 12 * size) / c +
        2 ^ 25 * proofs + 2 * size =
        ((c * 2 ^ 60 + 2 ^ 55 * proofs + 2 ^ 12 * size : ℕ) : ℝ≥0∞) / c +
          ((2 ^ 25 * proofs + 2 * size : ℕ) : ℝ≥0∞) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_assoc]
    rw [e]
    exact line_le_pow hk hY hV
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact line 16 40 (2 ^ 45) 61 (by simp) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact line 16 273 (2 ^ 48) 61 (by simp) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact line 16 1300 (2 ^ 50) 62 (by simp) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact line (2 ^ 10) 40 (2 ^ 45) 61 (by simp) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact line (2 ^ 10) 273 (2 ^ 48) 61 (by simp) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact line (2 ^ 10) 1300 (2 ^ 50) 61 (by simp) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

end Recursion.Bounded

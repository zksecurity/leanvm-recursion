/-
  Recursion.Bounded.Soundness

  Soundness of aggregation for a general correct salted guest: the exact bound, its rounding and
  the figures, of which the end theorems are the instances at the salted guest.
-/

import Recursion.Bounded.Assembly

/-!
# Soundness of aggregation for a general correct guest

For a salted guest `G` that is correct (`SaltedGuest.Correct`), under the hypothesis on Keccak at
`G` (`Game.advantageFor G`):

* `aggregationSoundnessExact_of_correct`: for an adversary of at most `2^100` bits and a work of
  at most `2^120`, the event has probability at most
  `4 · work · (2^-128 + 2^-177) + 88 · birthday work +
  8 · storedData (A.bits + extractorBitsFor G) work`, with `work = aggregationWork time proofs size`;
* `aggregationSoundness_of_correct`: under the range hypotheses, at most
  `(time + 2^52 · proofs + 2^10 · size) · 2^-122`;
* `aggregationFigures_of_correct`: at `2^60` steps, `2^-61`, `2^-59` and `2^-57` for `40`, `273`
  and `1,300` proofs and outputs of size at most `2^45`, `2^48` and `2^50`.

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
`nodeProgramOf G.program`). On the seed, a depth and the adversary's output, it outputs the
distinct nodes of the tree extracted under the seed to that depth. -/
def aggregationExtractorFor (G : SaltedGuest) : MachineProgram :=
  treeProgramOf G (nodeExtractorOf G acceptedProofSize)

/-- **The bits the reduction adds to the adversary's program** for a guest `G`: the bits of the
preparation's, the aggregation extractor's, the records writer's and the records checker's
programs, of the reduction's entry, resumption, finish and its rest, and of the index at which the
adversary's program is placed (`oracleReductionBits`). -/
def extractorBitsFor (G : SaltedGuest) : ℕ :=
  oracleReductionBits Prepare.preparationProgram (aggregationExtractorFor G)

/-- **Soundness of aggregation for a correct guest, the exact bound.** For a correct salted guest
`G`, under the hypothesis on Keccak at `G`, for every adversary `A` of at most `2^100` bits and
every running time, number of proofs and size whose work (`aggregationWork`, the reduction's time
and half of it) is at most `2^120`, the event has probability at most
`4 · work · (2^-128 + 2^-177) + 88 · birthday work + 8 · storedData (A.bits + extractorBitsFor G)
work`.

The proof leaves slack that a sharper argument could recover: the reduction's `17` steps a call to
forward the adversary's calls, which make the adversary's time count `19/2` times in the reduction's;
the `3/2` of the ideal adversary's static split of the reduction's time into at most half of it in
calls and all of it in checking; and the rounding of the node extractor's price to `2^54` steps. -/
theorem aggregationSoundnessExact_of_correct (G : SaltedGuest) (hG : G.Correct)
    (hKeccak : ∀ (game : Game) (time bits : ℕ),
      game.advantageFor G keccakF time bits ≤ 2 * 𝔼[f | game.advantageFor G f time bits])
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : aggregationWork time proofs size ≤ 2 ^ 120) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.outputFor G keccakF salt time,
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤
      4 * (aggregationWork time proofs size : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        88 * birthday (aggregationWork time proofs size) +
        8 * storedData (A.bits + extractorBitsFor G) (aggregationWork time proofs size) :=
  event_le_exact G hG hKeccak A time proofs size hWork hBits

/-- **Soundness of aggregation for a correct guest.** For a correct salted guest `G`: if in each
of the four games at `G`, for every running time and number of bits, Keccak-f[1600] is at most
twice as easy as the average permutation, then for every adversary `A`, running time, number of
proofs and size within the range hypotheses, the event has probability at most
`(time + 2^52 · proofs + 2^10 · size) · 2^-122`. The bound `2^15` on `proofs` goes with the
coefficient `2^52`; a larger bound goes with a larger coefficient (`2^55` at `2^19`). -/
theorem aggregationSoundness_of_correct (G : SaltedGuest) (hG : G.Correct)
    (hKeccak : ∀ (game : Game) (time bits : ℕ),
      game.advantageFor G keccakF time bits ≤ 2 * 𝔼[f | game.advantageFor G f time bits])
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : time + 2 ^ 52 * proofs + 2 ^ 10 * size ≤ 2 ^ 100) (hBits : A.bits ≤ 2 ^ 100)
    (hProofs : proofs ≤ 2 ^ 15) :
    Pr[salt | ∃ output ∈ A.outputFor G keccakF salt time,
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤
      (time + 2 ^ 52 * proofs + 2 ^ 10 * size) * 2⁻¹ ^ 122 := by
  rcases Nat.eq_zero_or_pos proofs with rfl | hp1
  · rw [event_empty_of_zero]
    exact bot_le
  · have hW := aggregationWork_le hWork hProofs
    have hE : extractorBitsFor G ≤ 2 ^ 65 := by
      have := oracleReductionBits_le G acceptedProofSize hG.decoderBits
      have h := hG.decoderBits
      unfold extractorBitsFor aggregationExtractorFor
      omega
    refine (aggregationSoundnessExact_of_correct G hG hKeccak A time proofs size
      (hW.trans (by norm_num : (2 : ℕ) ^ 106 ≤ 2 ^ 120)) hBits).trans ?_
    exact exact_le_line hWork hProofs hp1 (by omega)


/-- A one-line bound at a total work of at most `2^k`: at most `2^-(122 - k)`. -/
theorem line_le_of_le {V k : ℕ} (hk : k ≤ 122) (hV : V ≤ 2 ^ k) :
    (V : ℝ≥0∞) * 2⁻¹ ^ 122 ≤ 2⁻¹ ^ (122 - k) := by
  rw [two_inv_pow_eq_mul (122 - k) k, show 122 - k + k = 122 by omega]
  gcongr
  exact_mod_cast hV

/-- **The figures for a correct guest**: for a correct salted guest `G` under the hypothesis on
Keccak at `G`, an adversary of at most `2^100` bits running `2^60` steps passes the event with at
most `40` proofs and an output of size at most `2^45` with probability at most `2^-61`, with `273`
proofs and `2^48` at most `2^-59`, and with `1,300` proofs and `2^50` at most `2^-57`. -/
theorem aggregationFigures_of_correct (G : SaltedGuest) (hG : G.Correct)
    (hKeccak : ∀ (game : Game) (time bits : ℕ),
      game.advantageFor G keccakF time bits ≤ 2 * 𝔼[f | game.advantageFor G f time bits])
    (A : OracleProgram) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.outputFor G keccakF salt (2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (40 : ℕ) ∧ output.size ≤ 2 ^ 45 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 61 ∧
    Pr[salt | ∃ output ∈ A.outputFor G keccakF salt (2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (273 : ℕ) ∧ output.size ≤ 2 ^ 48 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 59 ∧
    Pr[salt | ∃ output ∈ A.outputFor G keccakF salt (2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (1300 : ℕ) ∧ output.size ≤ 2 ^ 50 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 57 := by
  have line : ∀ (proofs size k : ℕ), 2 ^ 60 + 2 ^ 52 * proofs + 2 ^ 10 * size ≤ 2 ^ 100 →
      proofs ≤ 2 ^ 15 → k ≤ 122 → 2 ^ 60 + 2 ^ 52 * proofs + 2 ^ 10 * size ≤ 2 ^ k →
      Pr[salt | ∃ output ∈ A.outputFor G keccakF salt (2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ (122 - k) := by
    intro proofs size k hW hP hk hV
    refine (aggregationSoundness_of_correct G hG hKeccak A (2 ^ 60) proofs size hW hBits
      hP).trans ?_
    have e : (((2 ^ 60 : ℕ) : ℝ≥0∞) + 2 ^ 52 * proofs + 2 ^ 10 * size) =
        ((2 ^ 60 + 2 ^ 52 * proofs + 2 ^ 10 * size : ℕ) : ℝ≥0∞) := by push_cast; ring
    rw [e]
    exact line_le_of_le hk hV
  exact ⟨line 40 (2 ^ 45) 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    line 273 (2 ^ 48) 63 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    line 1300 (2 ^ 50) 65 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Recursion.Bounded

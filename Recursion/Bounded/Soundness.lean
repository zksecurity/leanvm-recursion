/-
  Recursion.Bounded.Soundness

  Soundness of aggregation for a general correct salted guest: the exact bound, its rounding and
  the figures, of which the end theorems are the instances at the salted guest.
-/

import Recursion.Bounded.Assembly

/-!
# Soundness of aggregation for a general correct guest

For a salted guest `G` that is correct (`SaltedGuest.Correct`) and whose seed takes at most `2^21`
evaluations, at a call price `c`, under the hypotheses on Keccak at `G` for its collision, batching
and membership games (`KeccakAsHardAsRandomFor G c`) and on Keccak-f's halves for its
proof-challenge game (`KeccakHalvesAsHardAsRandomFor G c (proofGameFor G)`):

* `aggregationSoundnessExact_of_correct`: at `c ≥ 1`, for an adversary of at most `2^63` bits and
  a work of at most `2^88`, the event has probability at most
  `4 · work · (2^-128 + 2^-177) + 320 · birthday work +
  2^48 · storedData (A.bits + extractorBitsFor G) work`, with
  `work = aggregationWorkFor G c time proofs size`;
* `aggregationSoundness_of_correct`: at `c ≥ 32`, under the range hypotheses, at most
  `((time + 2^51 · proofs + 2^12 · size) / c + 2^25 · proofs + 2 · size) · 2^-125`;
* `aggregationFigures_of_correct`: an adversary of `2^12 · 2^60` steps at `c = 2^12`, for `40`,
  `273` and `1,300` proofs and outputs of size at most `2^45`, `2^48` and `2^50`: at most `2^-65`
  in each of the three, from the exact bound (`exact_le_figures`).

The definitions for a general guest:

* `aggregationExtractorFor G`: the salted tree extractor (`treeProgramOf`) at the node extractor
  of `G` (`nodeExtractorOf G acceptedProofSize`).
* `extractorBitsFor G`: the bits the reduction adds to the adversary's program, at the preparation's
  program and that extractor (`oracleReductionBits`), at most `2^47` (`extractorBitsFor_le`).
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash Recursion.Salted Recursion.NodeExtractor Recursion.ErasureTree
open scoped ENNReal

/-- **The aggregation extractor** of a guest `G`: the salted tree extractor's program
(`treeProgramOf`) at the node extractor of `G` (`nodeExtractorOf G acceptedProofSize`, the program
`nodeProgramOf G.program`). On the seed, a number of nodes and the prepared output
(`preparedOutput`), it outputs that many first nodes of the tree extracted under the seed. -/
def aggregationExtractorFor (G : SaltedGuest) : MachineProgram :=
  treeProgramOf G (nodeExtractorOf G acceptedProofSize)

/-- **The bits the reduction adds to the adversary's program** for a guest `G`: the bits of the
preparation's, the aggregation extractor's, the records writer's and the records checker's
programs, of the reduction's entry, resumption, finish and its rest, and of the index at which the
adversary's program is placed (`oracleReductionBits`). -/
def extractorBitsFor (G : SaltedGuest) : ℕ :=
  oracleReductionBits Prepare.preparationProgram (aggregationExtractorFor G)

/-- **The reduction adds at most `2^47` bits** for a correct guest: at most its decoder's `2^26`
bits and `2^46` (`oracleReductionBits_le`). -/
theorem extractorBitsFor_le (G : SaltedGuest) (hG : G.Correct) : extractorBitsFor G ≤ 2 ^ 47 := by
  have h := hG.decoderBits
  have := oracleReductionBits_le G acceptedProofSize (h.trans (by norm_num))
  unfold extractorBitsFor aggregationExtractorFor
  omega

/-- **Soundness of aggregation for a correct guest, the exact bound.** For a correct salted guest
`G` whose seed takes at most `2^21` evaluations, at a call price `c ≥ 1`, under the hypotheses on
Keccak at `G`, for every adversary `A` of at most `2^63` bits and every running time, number of
proofs and size whose work (`aggregationWorkFor`, the reduction's time divided by `c`) is at most
`2^88`, the event has probability at most `4 · work · (2^-128 + 2^-177) + 320 · birthday work +
2^48 · storedData (A.bits + extractorBitsFor G) work`.

The proof leaves slack that a sharper argument could recover: the reduction's `17` steps a call to
forward the adversary's calls, which make the adversary's time count `(c + 18) / (c + 1)` times in
the reduction's, and the rounding of a node's extraction to `2^51` steps. -/
theorem aggregationSoundnessExact_of_correct (G : SaltedGuest) (hG : G.Correct)
    (hSeed : seedEvaluations G ≤ 2 ^ 21) (c : ℕ) (hc : 1 ≤ c)
    (hCollision : KeccakAsHardAsRandomFor G c (collisionGameFor G))
    (hProof : KeccakHalvesAsHardAsRandomFor G c (proofGameFor G))
    (hBatching : KeccakAsHardAsRandomFor G c (batchingGameFor G))
    (hMembership : KeccakAsHardAsRandomFor G c (membershipGameFor G))
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : aggregationWorkFor G c time proofs size ≤ 2 ^ 88) (hBits : A.bits ≤ 2 ^ 63) :
    Pr[salt | ∃ output ∈ A.outputFor G c keccakF salt time,
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        output.nodeCount ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤
      4 * (aggregationWorkFor G c time proofs size : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        320 * birthday (aggregationWorkFor G c time proofs size) +
        2 ^ 48 * storedData (A.bits + extractorBitsFor G)
          (aggregationWorkFor G c time proofs size) := by
  have hrw := recordsBound_le_work G hc time proofs size
  have hp : proofs < 2 ^ 64 - 2 := by
    unfold recordsBound at hrw
    omega
  exact event_le_exact G hG hSeed c hc hCollision hProof hBatching hMembership A time proofs size
    (hWork.trans (by norm_num)) hp hBits

/-- **Soundness of aggregation for a correct guest.** For a correct salted guest `G` whose seed
takes at most `2^21` evaluations, at a call price `c ≥ 32`: if in each of the collision, batching
and membership games at `G`, for every running time and number of bits up to `2^64`,
Keccak-f[1600] is at most twice as easy as the average permutation up to `2^-200`, and in the
proof-challenge game Keccak-f's halves are at most twice as easy as the average pair of
permutations up to `2^-200`, then for every adversary `A` of at most `2^63` bits, running
time, number of proofs and size within the range hypothesis, the event has probability at most
`((time + 2^51 · proofs + 2^12 · size) / c + 2^25 · proofs + 2 · size) · 2^-125`: the adversary's
time and the extractor's steps divided by `c`, the evaluations of checking the records and the
preparation's calls for the permutation, at most a `12`th of the size and `7`, counted in full. -/
theorem aggregationSoundness_of_correct (G : SaltedGuest) (hG : G.Correct)
    (hSeed : seedEvaluations G ≤ 2 ^ 21) (c : ℕ) (hc : 32 ≤ c)
    (hCollision : KeccakAsHardAsRandomFor G c (collisionGameFor G))
    (hProof : KeccakHalvesAsHardAsRandomFor G c (proofGameFor G))
    (hBatching : KeccakAsHardAsRandomFor G c (batchingGameFor G))
    (hMembership : KeccakAsHardAsRandomFor G c (membershipGameFor G))
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : (time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size ≤ 2 ^ 88)
    (hBits : A.bits ≤ 2 ^ 63) :
    Pr[salt | ∃ output ∈ A.outputFor G c keccakF salt time,
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        output.nodeCount ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤
      ((time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size) * 2⁻¹ ^ 125 := by
  rcases Nat.eq_zero_or_pos proofs with rfl | hp1
  · rw [event_empty_of_zero]
    exact bot_le
  · have hW := aggregationWork_le G hc hp1 hSeed hWork
    have hE : oracleReductionBits Prepare.preparationProgram
        (treeProgramOf G (nodeExtractorOf G acceptedProofSize)) ≤ 2 ^ 47 := extractorBitsFor_le G hG
    have hp : proofs < 2 ^ 64 - 2 := by
      have := Nat.zero_le ((time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c)
      omega
    refine (event_le_exact G hG hSeed c (by omega) hCollision hProof hBatching
      hMembership A time proofs size (hW.trans (by norm_num)) hp hBits).trans ?_
    exact exact_le_line G hc hp1 hSeed hWork (by omega)

/-- **The figures for a correct guest**: for a correct salted guest `G` whose seed takes at most
`2^21` evaluations, under the hypotheses on Keccak at `G` at the call price `2^12`, an adversary of
at most `2^63` bits running `2^12 · 2^60` steps, which affords `2^60` calls, passes the event with
at most `40` proofs and an output of size at most `2^45` with probability at most `2^-65`, and
likewise with `273` proofs and `2^48`, and with `1,300` proofs and `2^50`. -/
theorem aggregationFigures_of_correct (G : SaltedGuest) (hG : G.Correct)
    (hSeed : seedEvaluations G ≤ 2 ^ 21)
    (hCollision : KeccakAsHardAsRandomFor G (2 ^ 12) (collisionGameFor G))
    (hProof : KeccakHalvesAsHardAsRandomFor G (2 ^ 12) (proofGameFor G))
    (hBatching : KeccakAsHardAsRandomFor G (2 ^ 12) (batchingGameFor G))
    (hMembership : KeccakAsHardAsRandomFor G (2 ^ 12) (membershipGameFor G))
    (A : OracleProgram) (hBits : A.bits ≤ 2 ^ 63) :
    Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 12) keccakF salt (2 ^ 12 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        output.nodeCount ≤ 40 ∧ output.size ≤ 2 ^ 45 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 65 ∧
    Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 12) keccakF salt (2 ^ 12 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        output.nodeCount ≤ 273 ∧ output.size ≤ 2 ^ 48 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 65 ∧
    Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 12) keccakF salt (2 ^ 12 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        output.nodeCount ≤ 1300 ∧ output.size ≤ 2 ^ 50 ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 65 := by
  have hE := extractorBitsFor_le G hG
  have row : ∀ (proofs size : ℕ), proofs ≤ 1300 → size ≤ 2 ^ 50 →
      Pr[salt | ∃ output ∈ A.outputFor G (2 ^ 12) keccakF salt (2 ^ 12 * 2 ^ 60),
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        output.nodeCount ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤ 2⁻¹ ^ 65 := by
    intro proofs size hp hs
    have hW := figures_work_le G hSeed hp hs
    refine (aggregationSoundnessExact_of_correct G hG hSeed (2 ^ 12) (by norm_num) hCollision
      hProof hBatching hMembership A (2 ^ 12 * 2 ^ 60) proofs size (by omega) hBits).trans ?_
    exact exact_le_figures G hSeed hp hs (by omega)
  exact ⟨row 40 (2 ^ 45) (by norm_num) (by norm_num), row 273 (2 ^ 48) (by norm_num) (by norm_num),
    row 1300 (2 ^ 50) (by norm_num) (by norm_num)⟩

end Recursion.Bounded

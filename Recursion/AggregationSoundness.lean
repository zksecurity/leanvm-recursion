/-
  Recursion.AggregationSoundness

  The end statement: soundness of recursive aggregation for the salted leanVM, under one hypothesis
  on Keccak, for a correct salted guest.
-/

import Recursion.Bounded.Assembly

/-!
# Soundness of aggregation

**The theorem** (`aggregationSoundness`). Take a salted guest `G` that is correct
(`SaltedGuest.Correct`). Programs are oracle programs (`OracleProgram`): programs of leanVM's cost
machine that may ask for a permutation of the Keccak state, forward or backward, at one step a
call. Assume that in each of the four games (`Game`), for every running time and every number of
bits, the advantage against Keccak-f[1600] (`Game.advantage G keccakF`: the most a program of at
most that many bits wins the game within that time, its records' check included) is at most twice
the average advantage against a uniformly random permutation (`𝔼[f | game.advantage G f time bits]`).

Then for every adversary `A`, running time, number of proofs and size, under two range hypotheses
on them, the probability over the salt that `A`'s output (`AdversaryOutput`) has an accepted root
(`RootAccepted`), that `A` is aware (`Aware`), that the tree extracted from it has at most `proofs`
proofs (`proofCount`), that the output has size at most `size`, and that the extracted witnesses are
not valid (`WitnessesExtracted`) is at most the total work, the adversary's time and the extractor's,
times `2^-122`. The range hypotheses bound the total work and the adversary's bits by `2^100` and
the number of proofs by `2^15`.

**The exact bound** (`aggregationSoundnessExact`): under the same hypothesis, for an adversary of
at most `2^100` bits and a work of at most `2^120`, the probability is at most
`4 · work · (2^-128 + 2^-177) + 88 · birthday work + 8 · storedData (A.bits + extractorBits G) work`,
with `work = aggregationWork time proofs size`, the reduction's time and half of it. The end theorem
is its rounding.

**The figures** (`aggregationFigures`): at `2^60` steps and at most `2^100` bits, at most `2^-61`
for `40` proofs and outputs of size at most `2^45`, `2^-59` for `273` and `2^48`, and `2^-57` for
`1,300` and `2^50`.

**The definitions it names here.**

* `aggregationExtractor G`: the program that extracts the tree, the salted tree extractor
  (`treeProgramOf`) at the node extractor of the guest (`nodeExtractorOf G acceptedProofSize`).
* `extractorBits G`: the bits the reduction adds to the adversary's program, at that extractor
  (`oracleReductionBits`).
-/

namespace Recursion

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash Recursion.Salted Recursion.NodeExtractor Recursion.ErasureTree
open Recursion.Bounded
open scoped ENNReal

/-- **The aggregation extractor** of the guest `G`: the salted tree extractor's program
(`treeProgramOf`) at the node extractor of `G` (`nodeExtractorOf G acceptedProofSize`, the program
`nodeProgramOf G.program`). On the seed, a depth and the adversary's output, it outputs the
distinct nodes of the tree extracted under the seed to that depth. -/
def aggregationExtractor (G : SaltedGuest) : MachineProgram :=
  treeProgramOf G (nodeExtractorOf G acceptedProofSize)

/-- **The bits the reduction adds to the adversary's program**: the bits of the aggregation
extractor's, the records writer's and the records checker's programs, of the reduction's entry,
resumption and finish, and of the index at which the adversary's program is placed
(`oracleReductionBits`). -/
def extractorBits (G : SaltedGuest) : ℕ := oracleReductionBits (aggregationExtractor G)

/-- **Soundness of aggregation, the exact bound.** For a correct salted guest `G`, under the
hypothesis on Keccak of `aggregationSoundness`, for every adversary `A` of at most `2^100` bits and
every running time, number of proofs and size whose work (`aggregationWork`, the reduction's time
and half of it) is at most `2^120`, the event of `aggregationSoundness` has probability at most
`4 · work · (2^-128 + 2^-177) + 88 · birthday work + 8 · storedData (A.bits + extractorBits G) work`.

The proof leaves slack that a sharper argument could recover: the reduction's `17` steps a call to
forward the adversary's calls, which make the adversary's time count `19/2` times in the reduction's;
the `3/2` of the ideal adversary's static split of the reduction's time into at most half of it in
calls and all of it in checking; and the rounding of the node extractor's price to `2^54` steps. -/
theorem aggregationSoundnessExact (G : SaltedGuest) (hG : G.Correct)
    (hKeccak : ∀ (game : Game) (time bits : ℕ),
      game.advantage G keccakF time bits ≤ 2 * 𝔼[f | game.advantage G f time bits])
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : aggregationWork time proofs size ≤ 2 ^ 120) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.output G keccakF salt time,
        RootAccepted G salt output ∧ Aware G salt output ∧
        proofCount G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted G salt output] ≤
      4 * (aggregationWork time proofs size : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        88 * birthday (aggregationWork time proofs size) +
        8 * storedData (A.bits + extractorBits G) (aggregationWork time proofs size) :=
  Bounded.event_le_exact G hG hKeccak A time proofs size hWork hBits

/-- **Soundness of aggregation.** For a correct salted guest `G`: if in each of the four games,
for every running time and number of bits, Keccak-f[1600] is at most twice as easy as the average
permutation, then for every adversary `A`, running time, number of proofs and size within the range
hypotheses, the root of `A`'s output is accepted, `A` is aware, the extracted tree has at most
`proofs` proofs, the output has size at most `size` and the extracted witnesses are not valid with
probability at most `(time + 2^52 · proofs + 2^14 · size) · 2^-122`. The bound `2^15` on `proofs`
goes with the coefficient `2^52`; a larger bound goes with a larger coefficient (`2^55` at
`2^19`). -/
theorem aggregationSoundness (G : SaltedGuest) (hG : G.Correct)
    -- Keccak-f is at most twice as easy as the average permutation, in each of the four games,
    -- for programs of the same running time and length.
    (hKeccak : ∀ (game : Game) (time bits : ℕ),
      game.advantage G keccakF time bits ≤ 2 * 𝔼[f | game.advantage G f time bits])
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : time + 2 ^ 52 * proofs + 2 ^ 14 * size ≤ 2 ^ 100) (hBits : A.bits ≤ 2 ^ 100)
    (hProofs : proofs ≤ 2 ^ 15) :
    Pr[salt | ∃ output ∈ A.output G keccakF salt time,
        RootAccepted G salt output ∧ Aware G salt output ∧
        proofCount G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted G salt output] ≤
      (time + 2 ^ 52 * proofs + 2 ^ 14 * size) * 2⁻¹ ^ 122 := by
  rcases Nat.eq_zero_or_pos proofs with rfl | hp1
  · rw [Bounded.event_empty_of_zero]
    exact bot_le
  · have hW := Bounded.aggregationWork_le hWork hProofs
    have hE : extractorBits G ≤ 2 ^ 65 := by
      have := Bounded.oracleReductionBits_le G acceptedProofSize hG.decoderBits
      have h := hG.decoderBits
      unfold extractorBits aggregationExtractor
      omega
    refine (aggregationSoundnessExact G hG hKeccak A time proofs size
      (hW.trans (by norm_num : (2 : ℕ) ^ 106 ≤ 2 ^ 120)) hBits).trans ?_
    exact Bounded.exact_le_line hWork hProofs hp1 (by omega)

/-- A one-line bound at a total work of at most `2^k`: at most `2^-(122 - k)`. -/
theorem line_le_of_le {V k : ℕ} (hk : k ≤ 122) (hV : V ≤ 2 ^ k) :
    (V : ℝ≥0∞) * 2⁻¹ ^ 122 ≤ 2⁻¹ ^ (122 - k) := by
  rw [two_inv_pow_eq_mul (122 - k) k, show 122 - k + k = 122 by omega]
  gcongr
  exact_mod_cast hV

/-- **The figures**: for a correct salted guest under the hypothesis on Keccak, an adversary of at
most `2^100` bits running `2^60` steps passes the event with at most `40` proofs and an output of
size at most `2^45` with probability at most `2^-61`, with `273` proofs and `2^48` at most
`2^-59`, and with `1,300` proofs and `2^50` at most `2^-57`. -/
theorem aggregationFigures (G : SaltedGuest) (hG : G.Correct)
    (hKeccak : ∀ (game : Game) (time bits : ℕ),
      game.advantage G keccakF time bits ≤ 2 * 𝔼[f | game.advantage G f time bits])
    (A : OracleProgram) (hBits : A.bits ≤ 2 ^ 100) :
    Pr[salt | ∃ output ∈ A.output G keccakF salt (2 ^ 60),
        RootAccepted G salt output ∧ Aware G salt output ∧
        proofCount G salt output ≤ (40 : ℕ) ∧ output.size ≤ 2 ^ 45 ∧
        ¬ WitnessesExtracted G salt output] ≤ 2⁻¹ ^ 61 ∧
    Pr[salt | ∃ output ∈ A.output G keccakF salt (2 ^ 60),
        RootAccepted G salt output ∧ Aware G salt output ∧
        proofCount G salt output ≤ (273 : ℕ) ∧ output.size ≤ 2 ^ 48 ∧
        ¬ WitnessesExtracted G salt output] ≤ 2⁻¹ ^ 59 ∧
    Pr[salt | ∃ output ∈ A.output G keccakF salt (2 ^ 60),
        RootAccepted G salt output ∧ Aware G salt output ∧
        proofCount G salt output ≤ (1300 : ℕ) ∧ output.size ≤ 2 ^ 50 ∧
        ¬ WitnessesExtracted G salt output] ≤ 2⁻¹ ^ 57 := by
  have line : ∀ (proofs size k : ℕ), 2 ^ 60 + 2 ^ 52 * proofs + 2 ^ 14 * size ≤ 2 ^ 100 →
      proofs ≤ 2 ^ 15 → k ≤ 122 → 2 ^ 60 + 2 ^ 52 * proofs + 2 ^ 14 * size ≤ 2 ^ k →
      Pr[salt | ∃ output ∈ A.output G keccakF salt (2 ^ 60),
        RootAccepted G salt output ∧ Aware G salt output ∧
        proofCount G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted G salt output] ≤ 2⁻¹ ^ (122 - k) := by
    intro proofs size k hW hP hk hV
    refine (aggregationSoundness G hG hKeccak A (2 ^ 60) proofs size hW hBits hP).trans ?_
    have e : (((2 ^ 60 : ℕ) : ℝ≥0∞) + 2 ^ 52 * proofs + 2 ^ 14 * size) =
        ((2 ^ 60 + 2 ^ 52 * proofs + 2 ^ 14 * size : ℕ) : ℝ≥0∞) := by push_cast; ring
    rw [e]
    exact line_le_of_le hk hV
  exact ⟨line 40 (2 ^ 45) 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    line 273 (2 ^ 48) 63 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    line 1300 (2 ^ 50) 65 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Recursion

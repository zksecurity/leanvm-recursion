/-
  Recursion.Bounded.Assembly

  The event of the end statement within the four games, each within twice its ideal advantage,
  and the four bounds summed.
-/

import Recursion.Bounded.Average
import Recursion.Bounded.Bits
import Recursion.Bounded.Event

/-!
# The assembly

`aggregationWork time proofs size` is the work behind the bound: the reduction's time
`reductionTime` and half of it, the calls and the checking of the ideal adversary that runs the
reduction (`average_le_idealAdvantage`).

**`event_le_exact`**: for a correct guest, under the hypothesis on Keccak, for an adversary of at
most `2^100` bits and a work of at most `2^120`, the event of the end statement has probability at
most `4 · work · (2^-128 + 2^-177) + 88 · birthday work + 8 · storedData (A.bits + E) work`, with
`E` the bits the reduction adds at the aggregation extractor. On the event the reduction's checked
output wins one of the four games (`event_wins`); each game is won with probability at most the
advantage against Keccak-f[1600] at the reduction's time and bits, so at most twice the average
advantage (the hypothesis), so at most twice the ideal advantage (`average_le_idealAdvantage`); the
four ideal bounds (`idealAdvantage_collision_le`, `idealAdvantage_challenge_le`) sum to the bound,
the reduction's extra bits (at most `440`) absorbed by the gap between the errors of batching and
membership and `2^-177` (`bounds_sum_le`).
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node Recursion Recursion.Salted Recursion.NodeExtractor
open Recursion.ErasureTree
open scoped ENNReal

/-! ## Probabilities -/

theorem uniformProbability_le_four {α : Type} [Fintype α] [Nonempty α]
    (E E₁ E₂ E₃ E₄ : α → Prop) (h : ∀ x, E x → E₁ x ∨ E₂ x ∨ E₃ x ∨ E₄ x) :
    uniformProbability E ≤ uniformProbability E₁ + uniformProbability E₂ +
      uniformProbability E₃ + uniformProbability E₄ := by
  unfold uniformProbability
  dsimp only
  set μ := (Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure
  have hsub : {x | E x} ⊆ {x | E₁ x} ∪ {x | E₂ x} ∪ {x | E₃ x} ∪ {x | E₄ x} := by
    intro x hx
    rcases h x hx with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inr h3)
    · exact Or.inr h4
  refine (MeasureTheory.measure_mono hsub).trans ?_
  refine (MeasureTheory.measure_union_le _ _).trans ?_
  refine (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl).trans ?_
  exact add_le_add (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl) le_rfl

/-! ## The arithmetic -/

theorem birthday_mono {a b : ℝ≥0∞} (h : a ≤ b) : birthday a ≤ birthday b := by
  unfold birthday; gcongr

theorem storedData_mono {m n : ℕ} {a b : ℝ≥0∞} (hmn : m ≤ n) (h : a ≤ b) :
    storedData m a ≤ storedData n b := by
  unfold storedData; gcongr

theorem storedData_add (S δ : ℕ) (e : ℝ≥0∞) :
    storedData (S + δ) e = storedData S e + 25 * δ * e * 2⁻¹ ^ 256 := by
  unfold storedData; push_cast; ring

theorem gap_le : 4 * (16417 * (2 : ℝ≥0∞)⁻¹ ^ 192) + 8 * 25 * 440 * 2⁻¹ ^ 256 ≤
    4 * 2⁻¹ ^ 177 := by
  rw [two_inv_pow_eq_mul 192 64, two_inv_pow_eq_mul 177 79]
  have h : (4 * (16417 * 2 ^ 64) + 8 * 25 * 440 : ℝ≥0∞) ≤ 4 * 2 ^ 79 := by
    have : (4 * (16417 * 2 ^ 64) + 8 * 25 * 440 : ℕ) ≤ 4 * 2 ^ 79 := by norm_num
    exact_mod_cast this
  calc 4 * (16417 * (2 ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 256)) + 8 * 25 * 440 * 2⁻¹ ^ 256
      = (4 * (16417 * 2 ^ 64) + 8 * 25 * 440) * 2⁻¹ ^ 256 := by ring
    _ ≤ 4 * 2 ^ 79 * 2⁻¹ ^ 256 := by gcongr
    _ = 4 * (2 ^ 79 * 2⁻¹ ^ 256) := by ring

/-- **The four bounds sum to the exact bound**, at evaluations and bits at most its own, the extra
`440` bits absorbed by the errors' gap. -/
theorem bounds_sum_le {eP e : ℝ≥0∞} {bitsP S : ℕ} {dP dB dM : ℝ≥0∞} (he : eP ≤ e)
    (hbits : bitsP ≤ S + 440) (hdP : dP ≤ 2⁻¹ ^ 128) (hdBM : dB + dM ≤ 16417 * 2⁻¹ ^ 192) :
    2 * (2 * birthday eP + storedData bitsP eP) +
        2 * (2 * (eP * dP + 7 * birthday eP) + storedData bitsP eP) +
        2 * (2 * (eP * dB + 7 * birthday eP) + storedData bitsP eP) +
        2 * (2 * (eP * dM + 7 * birthday eP) + storedData bitsP eP) ≤
      4 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 88 * birthday e + 8 * storedData S e := by
  have hb := birthday_mono he
  have hs := storedData_mono hbits he
  rw [storedData_add] at hs
  simp only [Nat.cast_ofNat] at hs
  calc 2 * (2 * birthday eP + storedData bitsP eP) +
        2 * (2 * (eP * dP + 7 * birthday eP) + storedData bitsP eP) +
        2 * (2 * (eP * dB + 7 * birthday eP) + storedData bitsP eP) +
        2 * (2 * (eP * dM + 7 * birthday eP) + storedData bitsP eP)
      = 4 * eP * dP + 4 * eP * (dB + dM) + 88 * birthday eP + 8 * storedData bitsP eP := by ring
    _ ≤ 4 * e * 2⁻¹ ^ 128 + 4 * e * (16417 * 2⁻¹ ^ 192) + 88 * birthday e +
        8 * (storedData S e + 25 * 440 * e * 2⁻¹ ^ 256) := by gcongr
    _ = 4 * e * 2⁻¹ ^ 128 + e * (4 * (16417 * 2⁻¹ ^ 192) + 8 * 25 * 440 * 2⁻¹ ^ 256) +
        88 * birthday e + 8 * storedData S e := by ring
    _ ≤ 4 * e * 2⁻¹ ^ 128 + e * (4 * 2⁻¹ ^ 177) + 88 * birthday e + 8 * storedData S e := by
        gcongr; exact gap_le
    _ = 4 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 88 * birthday e + 8 * storedData S e := by ring

theorem errors_le : batchingError + membershipError ≤ 16417 * (2 : ℝ≥0∞)⁻¹ ^ 192 := by
  rw [batchingError_eq]
  have h14 : (2 ^ 14 - 1 : ℝ≥0∞) = 16383 :=
    ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num)
  calc 17 * (2 : ℝ≥0∞)⁻¹ ^ 191 + membershipError ≤ 17 * 2⁻¹ ^ 191 + (2 ^ 14 - 1) * 2⁻¹ ^ 192 :=
        add_le_add le_rfl membershipError_le
    _ = 16417 * 2⁻¹ ^ 192 := by
        rw [h14, two_inv_pow_eq_mul 191 1]
        ring

/-! ## The tree has a root -/

theorem one_le_proofCount (G : SaltedGuest) (salt : Salt) (output : AdversaryOutput) :
    1 ≤ proofCountFor G salt output := by
  unfold proofCountFor
  rw [Set.one_le_encard_iff_nonempty]
  refine ⟨⟨0, output.statement, output.proof, nodeDecodingAt G (seedOfSalt G.program salt)
    output.list output.statement output.proof⟩, 0, ?_⟩
  simp [saltedTree, extractNodes]

/-! ## The exact bound -/

/-- **The work behind the bound**: the reduction's time and half of it. -/
def aggregationWork (time proofs size : ℕ) : ℕ :=
  reductionTime time proofs size / 2 + reductionTime time proofs size

theorem two_pow_34_le_reductionTime (time proofs size : ℕ) :
    2 ^ 34 ≤ reductionTime time proofs size := by
  unfold reductionTime
  omega

/-- **The event within the exact bound**, for an adversary of at most `2^100` bits and a work of at
most `2^120`. -/
theorem event_le_exact (G : SaltedGuest) (hG : G.Correct)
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
        8 * storedData (A.bits + oracleReductionBits Prepare.preparationProgram
          (treeProgramOf G (nodeExtractorOf G acceptedProofSize))) (aggregationWork time proofs size) := by
  set E := oracleReductionBits Prepare.preparationProgram
    (treeProgramOf G (nodeExtractorOf G acceptedProofSize))
  set T := reductionTime time proofs size
  set W := aggregationWork time proofs size
  set R := aggregationReduction G A proofs size
  have hTW : T ≤ W := Nat.le_add_left _ _
  have hT34 := two_pow_34_le_reductionTime time proofs size
  have hW1 : 1 ≤ W := by omega
  -- The ranges.
  have hext : 3 * 2 ^ 37 * proofs ^ 2 + 2 ^ 12 * size ≤ T := by
    have hu : 2 ^ 12 * size ≤ sizeUnitPrice (indexLevels size) * size :=
      Nat.mul_le_mul_right _ (by unfold sizeUnitPrice; omega)
    show _ ≤ reductionTime time proofs size
    unfold reductionTime extractionTime
    omega
  have hp : proofs < 2 ^ 92 := by
    by_contra hc
    have : 2 ^ 92 * 2 ^ 92 ≤ proofs ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h184 : (2 : ℕ) ^ 120 < 3 * 2 ^ 37 * (2 ^ 92 * 2 ^ 92) := by norm_num
    nlinarith
  have hs : size < 2 ^ 124 := by
    by_contra hc
    have h136 : (2 : ℕ) ^ 120 < 2 ^ 12 * 2 ^ 124 := by norm_num
    nlinarith
  -- The reduction's bits.
  have hE : E ≤ 2 ^ 65 := by
    have := oracleReductionBits_le G acceptedProofSize hG.decoderBits
    have h := hG.decoderBits
    omega
  have hrb : recordsBound proofs size < 2 ^ 127 := by
    unfold recordsBound
    omega
  have hRbits : R.bits ≤ A.bits + E + 439 := by
    have h := bits_oracleReductionProgram_le A Prepare.preparationProgram (aggregationTree G).program
      proofs (recordsBound proofs size)
    have h1 := bits_length_le hp
    have h2 := bits_length_le hrb
    have hE' : oracleReductionBits Prepare.preparationProgram (aggregationTree G).program = E := rfl
    rw [hE'] at h
    exact h.trans (by omega)
  have hcond : (R.bits + 1 + 512) * W ≤ 2 ^ 250 := by
    have h1 : R.bits + 1 + 512 ≤ 2 ^ 101 := by omega
    calc (R.bits + 1 + 512) * W ≤ 2 ^ 101 * 2 ^ 120 := Nat.mul_le_mul h1 hWork
      _ ≤ 2 ^ 250 := by norm_num
  -- Each game within twice its ideal advantage.
  have hgame : ∀ g : Game,
      Pr[salt | ∃ r ∈ R.checkedOutputFor G keccakF salt T, g.WonFor G keccakF salt r] ≤
        2 * g.idealAdvantage G W (R.bits + 1) := by
    intro g
    have h1 : Pr[salt | ∃ r ∈ R.checkedOutputFor G keccakF salt T, g.WonFor G keccakF salt r] ≤
        g.advantageFor G keccakF T R.bits :=
      le_iSup₂ (f := fun (P : OracleProgram) (_ : P.bits ≤ R.bits) ↦
        Pr[salt | ∃ r ∈ P.checkedOutputFor G keccakF salt T, g.WonFor G keccakF salt r]) R le_rfl
    exact h1.trans ((hKeccak g T R.bits).trans
      (by gcongr; exact average_le_idealAdvantage g G T R.bits))
  refine (uniformProbability_le_four _ _ _ _ _ fun salt h ↦
    event_wins G hG A hp hs salt h).trans ?_
  have hc := idealAdvantage_collision_le G W (R.bits + 1) hW1 hcond
  have hpr := idealAdvantage_challenge_le .badProofChallenge G W (R.bits + 1) hW1 hcond
    (fun h ↦ by cases h)
  have hba := idealAdvantage_challenge_le .badBatchingChallenge G W (R.bits + 1) hW1 hcond
    (fun h ↦ by cases h)
  have hme := idealAdvantage_challenge_le .badMembershipChallenge G W (R.bits + 1) hW1 hcond
    (fun h ↦ by cases h)
  calc _ ≤ 2 * Game.collision.idealAdvantage G W (R.bits + 1) +
        2 * Game.badProofChallenge.idealAdvantage G W (R.bits + 1) +
        2 * Game.badBatchingChallenge.idealAdvantage G W (R.bits + 1) +
        2 * Game.badMembershipChallenge.idealAdvantage G W (R.bits + 1) :=
        add_le_add (add_le_add (add_le_add (hgame _) (hgame _)) (hgame _)) (hgame _)
    _ ≤ 2 * (2 * birthday W + storedData (R.bits + 1) W) +
        2 * (2 * (W * proofError + 7 * birthday W) + storedData (R.bits + 1) W) +
        2 * (2 * (W * batchingError + 7 * birthday W) + storedData (R.bits + 1) W) +
        2 * (2 * (W * membershipError + 7 * birthday W) + storedData (R.bits + 1) W) := by
        gcongr
        · exact hpr
        · exact hba
        · exact hme
    _ ≤ _ := bounds_sum_le le_rfl (by omega) le_rfl errors_le

/-! ## The rounding -/

/-- **A unit of the size** at an output of size at most `2^89`, an index of at most `90` levels:
at most `18321`. -/
theorem sizeUnitPrice_le {size : ℕ} (h : size ≤ 2 ^ 89) :
    sizeUnitPrice (indexLevels size) ≤ 18321 := by
  have hD : indexLevels size ≤ 90 := by
    unfold indexLevels
    have h1 : size + 2 < 2 ^ 90 := by omega
    have h2 : Nat.log2 (size + 2) < 90 := (Nat.log2_lt (by omega)).mpr h1
    omega
  have hp := preimageStepPrice_mono (W := 2) (W' := 2) hD le_rfl
  have hv : LeanVM.Cost.preimageStepPrice 512 90 2 = 1525951 := by
    unfold LeanVM.Cost.preimageStepPrice; norm_num
  unfold sizeUnitPrice
  omega

/-- **The work's range** under the end statement's range hypotheses. -/
theorem aggregationWork_le {time proofs size : ℕ}
    (hWork : time + 2 ^ 52 * proofs + 2 ^ 11 * size ≤ 2 ^ 100) (hProofs : proofs ≤ 2 ^ 15) :
    aggregationWork time proofs size ≤ 2 ^ 106 := by
  have hq : proofs ^ 2 ≤ 2 ^ 15 * proofs := by rw [sq]; exact Nat.mul_le_mul_right _ hProofs
  have hs : size ≤ 2 ^ 89 := by omega
  have hu := Nat.mul_le_mul_right size (sizeUnitPrice_le hs)
  unfold aggregationWork reductionTime extractionTime recordsBound decoderBound
  omega

/-- **The work within the one line**: `(2^16 + 1) · work ≤ 2^20 · (time + 2^52 proofs + 2^11 size)`
for `1 ≤ proofs ≤ 2^15` and an output of size at most `2^89`. -/
theorem aggregationWork_mul_le {time proofs size : ℕ} (hProofs : proofs ≤ 2 ^ 15)
    (hp1 : 1 ≤ proofs) (hs : size ≤ 2 ^ 89) :
    (2 ^ 16 + 1) * aggregationWork time proofs size ≤
      2 ^ 20 * (time + 2 ^ 52 * proofs + 2 ^ 11 * size) := by
  have hu := Nat.mul_le_mul_right size (sizeUnitPrice_le hs)
  unfold aggregationWork reductionTime extractionTime recordsBound decoderBound
  generalize sizeUnitPrice (indexLevels size) * size = U at hu ⊢
  rcases (by omega : proofs = 1 ∨ 2 ≤ proofs) with h | h
  · subst h
    simp only [one_pow, mul_one]
    omega
  · have hq : proofs ^ 2 ≤ 2 ^ 15 * proofs := by rw [sq]; exact Nat.mul_le_mul_right _ hProofs
    omega

/-- **The exact bound within the one line**, for `1 ≤ proofs ≤ 2^15`, the work's range and at most
`2^101` bits. -/
theorem exact_le_line {time proofs size S : ℕ}
    (hWork : time + 2 ^ 52 * proofs + 2 ^ 11 * size ≤ 2 ^ 100) (hProofs : proofs ≤ 2 ^ 15)
    (hp1 : 1 ≤ proofs) (hS : S + 512 ≤ 2 ^ 101) :
    4 * (aggregationWork time proofs size : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        88 * birthday (aggregationWork time proofs size) +
        8 * storedData S (aggregationWork time proofs size) ≤
      ((time : ℝ≥0∞) + 2 ^ 52 * proofs + 2 ^ 11 * size) * 2⁻¹ ^ 122 := by
  set W := aggregationWork time proofs size
  set V := time + 2 ^ 52 * proofs + 2 ^ 11 * size
  have hW := aggregationWork_le hWork hProofs
  have hWV := aggregationWork_mul_le (time := time) (size := size) hProofs hp1 (by omega)
  have key : 4 * W * 2 ^ 128 + 4 * W * 2 ^ 79 + 176 * (W * W) + 200 * ((S + 512) * W) ≤
      V * 2 ^ 134 := by
    have h1 : W * W ≤ 2 ^ 106 * W := Nat.mul_le_mul_right _ hW
    have h2 : (S + 512) * W ≤ 2 ^ 101 * W := Nat.mul_le_mul_right _ hS
    calc 4 * W * 2 ^ 128 + 4 * W * 2 ^ 79 + 176 * (W * W) + 200 * ((S + 512) * W)
        ≤ 4 * W * 2 ^ 128 + 4 * W * 2 ^ 79 + 176 * (2 ^ 106 * W) + 200 * (2 ^ 101 * W) := by
          gcongr
      _ ≤ 4 * 2 ^ 112 * ((2 ^ 16 + 1) * W) := by ring_nf; omega
      _ ≤ 4 * 2 ^ 112 * (2 ^ 20 * V) := by gcongr
      _ = V * 2 ^ 134 := by ring
  have h508 : (2 : ℝ≥0∞)⁻¹ ^ 508 ≤ 2⁻¹ ^ 256 :=
    pow_le_pow_right_of_le_one' (by norm_num) (by norm_num)
  have hV : ((time : ℝ≥0∞) + 2 ^ 52 * proofs + 2 ^ 11 * size) = (V : ℝ≥0∞) := by
    simp only [V]; push_cast; ring
  rw [hV]
  unfold birthday storedData
  rw [two_inv_pow_eq_mul 128 128, two_inv_pow_eq_mul 177 79, two_inv_pow_eq_mul 122 134]
  simp only [show 128 + 128 = 256 from rfl]
  calc 4 * (W : ℝ≥0∞) * (2 ^ 128 * 2⁻¹ ^ 256 + 2 ^ 79 * 2⁻¹ ^ 256) +
        88 * ((W : ℝ≥0∞) ^ 2 * (2⁻¹ ^ 256 + 2⁻¹ ^ 508)) +
        8 * (25 * ((S : ℝ≥0∞) + 512) * W * 2⁻¹ ^ 256)
      ≤ 4 * (W : ℝ≥0∞) * (2 ^ 128 * 2⁻¹ ^ 256 + 2 ^ 79 * 2⁻¹ ^ 256) +
        88 * ((W : ℝ≥0∞) ^ 2 * (2⁻¹ ^ 256 + 2⁻¹ ^ 256)) +
        8 * (25 * ((S : ℝ≥0∞) + 512) * W * 2⁻¹ ^ 256) := by gcongr
    _ = (4 * W * 2 ^ 128 + 4 * W * 2 ^ 79 + 176 * (W * W) + 200 * ((S + 512) * W)) *
        (2 : ℝ≥0∞)⁻¹ ^ 256 := by ring
    _ ≤ (V * 2 ^ 134) * 2⁻¹ ^ 256 := by gcongr; exact_mod_cast key
    _ = V * (2 ^ 134 * 2⁻¹ ^ 256) := by ring

/-- **The event is empty at no proofs**: the root is a node of the extracted tree. -/
theorem event_empty_of_zero (G : SaltedGuest) (A : OracleProgram) (time size : ℕ) :
    Pr[salt | ∃ output ∈ A.outputFor G keccakF salt time,
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ (0 : ℕ) ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] = 0 := by
  refine le_antisymm ((uniformProbability_mono (Q := fun _ ↦ False) fun salt h ↦ ?_).trans
    (le_of_eq ?_)) bot_le
  · obtain ⟨output, -, -, -, hc, -⟩ := h
    have := (one_le_proofCount G salt output).trans hc
    simp at this
  · unfold uniformProbability
    simp

end Recursion.Bounded

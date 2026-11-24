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

`aggregationWorkFor G c time proofs size` is the work behind the bound at `c` steps a call: the
reduction's time `reductionTime` divided by `c + 1` and by `c`, the calls and the checking of the
ideal adversary that runs the reduction (`average_le_idealAdvantage`).

**`event_le_exact`**: for a correct guest, at a call price `c ≥ 1`, under the hypotheses on Keccak
for the four games, for an adversary of at most `2^100` bits and a work of at most `2^117`, the
event of the end statement has probability at most
`4 · work · (2^-128 + 2^-177) + 88 · birthday work + 8 · storedData (A.bits + E) work`, with `E` the
bits the reduction adds at the preparation's program, the record reader and the aggregation
extractor. On the event one of the four games is won by the checked output of the reduction at that
game's part of the records (`event_wins`); each game is won with probability at most the advantage
against Keccak-f[1600] at the reduction's time and bits, so at most twice the average advantage
(the hypothesis), so at most twice the ideal advantage of its local game
(`average_le_idealAdvantage`); the four ideal bounds (`idealAdvantage_collision_le`,
`idealAdvantage_challenge_le`) sum to the bound, the reductions' extra bits (at most `440`) absorbed
by the gap between the errors of batching and membership and `2^-177` (`bounds_sum_le`).

**The rounding** (`exact_le_line`): at `16 ≤ c`, `1 ≤ proofs`, at most `2^21` evaluations of the
seed and within the range hypothesis, the exact bound is at most
`((4 · time + 2^51 · proofs + 2^12 · size) / c + 2^15 · time / c^2 + 2^25 · proofs + size) ·
2^-124`.
The coefficients come from `work_mul_le_of`, whose four inequalities, of the adversary's time, of
the recorded calls, of the terms in `proofs` and of the terms in `size`, `aggregationWork_mul_le`
checks at these numbers. A recorded call, at most `time / (c + 1)` of them, costs the reduction
`33` steps to forward and record, at most `48030` steps of the record reader at an index of at
most `99` levels (`readCallPrice`), and `6` evaluations of the list's keyed hashes at `c` steps
each; these make the terms `4 · time / c` and `2^15 · time / c^2`. A unit of the size costs at
most `4289` steps of the extraction, and one evaluation of the records and a `12`th of the
preparation's call at `c` steps each.

**The figures** (`figures_work_le`): at `c = 2^12` and `time = 2^12 · 2^60`, with at most `1300`
proofs and a size of at most `2^50`, `(2^12 + 1) · work ≤ 2^77`, so the exact bound is at most
`2^-61`.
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

/-! ## The exact bound -/

/-- **The work behind the bound** for the guest `G` at `callPrice` steps a call: the reduction's
time divided by `callPrice + 1`, the most calls it makes, and by `callPrice`, the most evaluations
of checking its records. -/
def aggregationWorkFor (G : SaltedGuest) (callPrice time proofs size : ℕ) : ℕ :=
  reductionTime G callPrice time proofs size / (callPrice + 1) +
    reductionTime G callPrice time proofs size / callPrice

theorem reductionTime_eq (G : SaltedGuest) (c time proofs size : ℕ) :
    reductionTime G c time proofs size = (c + 34) * time / (c + 1) +
      Record.readCallPrice (indexLevels (time / (c + 1))) * (time / (c + 1)) +
      extractionTime proofs size + c * (6 * (time / (c + 1)) + recordsBound proofs size +
        seedEvaluations G + preparationCallsBound size) := rfl

/-- **The list's evaluations, the records' bound, the seed's evaluations and the preparation's calls
are within the work.** -/
theorem terms_le_work (G : SaltedGuest) {c : ℕ} (hc : 1 ≤ c) (time proofs size : ℕ) :
    6 * (time / (c + 1)) + recordsBound proofs size + seedEvaluations G +
        preparationCallsBound size ≤ aggregationWorkFor G c time proofs size := by
  have h : 6 * (time / (c + 1)) + recordsBound proofs size + seedEvaluations G +
      preparationCallsBound size ≤ reductionTime G c time proofs size / c :=
    (Nat.le_div_iff_mul_le hc).mpr (by
      rw [Nat.mul_comm, reductionTime_eq]
      exact Nat.le_add_left _ _)
  exact h.trans (Nat.le_add_left _ _)

/-- **A game played by the reduction**: under the hypothesis on Keccak for a game on the whole
records, the reduction at a part wins the game within the reduction's time with at most twice the
ideal advantage of the local game, at the work and the reduction's bits and one. -/
theorem game_le_ideal {G : SaltedGuest} {game : Game} {localGame : LocalGame}
    (embedding : GameOnRecords G game localGame) {c : ℕ} (hc : 1 ≤ c)
    (hKeccak : KeccakAsHardAsRandomFor G c game) (R : OracleProgram) (time proofs size : ℕ) :
    Pr[salt | ∃ r ∈ R.checkedOutputFor G game c keccakF salt (reductionTime G c time proofs size),
        game.Wins keccakF salt r] ≤
      2 * localGame.idealAdvantage G (aggregationWorkFor G c time proofs size) (R.bits + 1) := by
  set T := reductionTime G c time proofs size
  have h1 : Pr[salt | ∃ r ∈ R.checkedOutputFor G game c keccakF salt T, game.Wins keccakF salt r] ≤
      game.advantageFor G c keccakF T R.bits :=
    le_iSup₂ (f := fun (P : OracleProgram) (_ : P.bits ≤ R.bits) ↦
      Pr[salt | ∃ r ∈ P.checkedOutputFor G game c keccakF salt T, game.Wins keccakF salt r]) R
      le_rfl
  refine h1.trans ((hKeccak T R.bits).trans ?_)
  gcongr
  exact average_le_idealAdvantage embedding hc T R.bits

/-- **The event within the exact bound**, at a call price `c ≥ 1`, for an adversary of at most
`2^100` bits and a work of at most `2^117`. -/
theorem event_le_exact (G : SaltedGuest) (hG : G.Correct) (c : ℕ) (hc : 1 ≤ c)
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
        8 * storedData (A.bits + oracleReductionBits Prepare.preparationProgram
          Record.readerProgram (treeProgramOf G (nodeExtractorOf G acceptedProofSize)))
          (aggregationWorkFor G c time proofs size) := by
  set E := oracleReductionBits Prepare.preparationProgram Record.readerProgram
    (treeProgramOf G (nodeExtractorOf G acceptedProofSize))
  set W := aggregationWorkFor G c time proofs size
  -- The ranges.
  have hrw := terms_le_work G hc time proofs size
  have hp : proofs < 2 ^ 92 := by
    unfold recordsBound at hrw
    omega
  have hN : time / (c + 1) < 2 ^ 124 := by omega
  have hW1 : 1 ≤ W := by
    unfold recordsBound at hrw
    omega
  -- The reductions' bits.
  have hE : E ≤ 2 ^ 65 := by
    have := oracleReductionBits_le G acceptedProofSize hG.decoderBits
    have h := hG.decoderBits
    omega
  have hRbits : ∀ part, part ≤ 3 →
      (aggregationReduction G A proofs part).bits + 1 ≤ A.bits + E + 440 := by
    intro part hpart
    have h := bits_oracleReductionProgram_le A Prepare.preparationProgram Record.readerProgram
      (aggregationTree G).program proofs part hpart
    have h1 := bits_length_le hp
    have hE' : oracleReductionBits Prepare.preparationProgram Record.readerProgram
        (aggregationTree G).program = E := rfl
    rw [hE'] at h
    show (oracleReductionProgram A Prepare.preparationProgram Record.readerProgram
      (aggregationTree G).program proofs part).bits + 1 ≤ _
    omega
  have hcond : ∀ part, part ≤ 3 →
      ((aggregationReduction G A proofs part).bits + 1 + 512) * W ≤ 2 ^ 250 := by
    intro part hpart
    have h1 : (aggregationReduction G A proofs part).bits + 1 + 512 ≤ 2 ^ 101 := by
      have := hRbits part hpart
      omega
    calc ((aggregationReduction G A proofs part).bits + 1 + 512) * W ≤ 2 ^ 101 * 2 ^ 117 :=
          Nat.mul_le_mul h1 hWork
      _ ≤ 2 ^ 250 := by norm_num
  set B := A.bits + E + 440
  -- Each game within twice the bound of its local game.
  have hchallenge : ∀ (part : ℕ) (game : Game) (localGame : LocalGame),
      GameOnRecords G game localGame → part ≤ 3 → localGame ≠ .collision →
      KeccakAsHardAsRandomFor G c game →
      Pr[salt | ∃ r ∈ (aggregationReduction G A proofs part).checkedOutputFor G game c keccakF
          salt (reductionTime G c time proofs size), game.Wins keccakF salt r] ≤
        2 * (2 * (W * localGame.error + 7 * birthday W) + storedData B W) := by
    intro part game localGame embedding hpart hne hK
    refine (game_le_ideal embedding hc hK _ time proofs size).trans ?_
    gcongr
    refine (idealAdvantage_challenge_le localGame G W _ hW1 (hcond part hpart) hne).trans ?_
    gcongr
    exact storedData_mono (hRbits part hpart) le_rfl
  have h0 : Pr[salt | ∃ r ∈ (aggregationReduction G A proofs 0).checkedOutputFor G
      (collisionGameFor G) c keccakF salt (reductionTime G c time proofs size),
        (collisionGameFor G).Wins keccakF salt r] ≤ 2 * (2 * birthday W + storedData B W) := by
    refine (game_le_ideal (collisionOnRecords G) hc hCollision _ time proofs size).trans ?_
    gcongr
    refine (idealAdvantage_collision_le G W _ hW1 (hcond 0 (by norm_num))).trans ?_
    gcongr
    exact storedData_mono (hRbits 0 (by norm_num)) le_rfl
  have h1 := hchallenge 1 _ _ (proofChallengeOnRecords G) (by norm_num) (fun h ↦ by cases h) hProof
  have h2 := hchallenge 2 _ _ (batchingOnRecords G) (by norm_num) (fun h ↦ by cases h) hBatching
  have h3 := hchallenge 3 _ _ (membershipOnRecords G) (by norm_num) (fun h ↦ by cases h)
    hMembership
  have hev := fun salt h ↦ event_wins G hG A (c := c) (time := time) (size := size) hp hN salt h
  refine (uniformProbability_le_four _ _ _ _ _ hev).trans ?_
  refine (add_le_add (add_le_add (add_le_add h0 h1) h2) h3).trans ?_
  exact bounds_sum_le le_rfl le_rfl (le_of_eq rfl) errors_le

/-! ## The rounding -/

/-- **The exact bound in the work**: at a work of at most `2^106` and at most `2^101 - 512` bits,
the exact bound is at most `(2^12 + 1) · work · 2^-138`. -/
theorem exact_le_work {W S : ℕ} (hW : W ≤ 2 ^ 106) (hS : S + 512 ≤ 2 ^ 101) :
    4 * (W : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 88 * birthday W + 8 * storedData S W ≤
      (2 ^ 12 + 1) * (W : ℝ≥0∞) * 2⁻¹ ^ 138 := by
  have key : 4 * W * 2 ^ 128 + 4 * W * 2 ^ 79 + 176 * (W * W) + 200 * ((S + 512) * W) ≤
      (2 ^ 12 + 1) * W * 2 ^ 118 := by
    have h1 : W * W ≤ 2 ^ 106 * W := Nat.mul_le_mul_right _ hW
    have h2 : (S + 512) * W ≤ 2 ^ 101 * W := Nat.mul_le_mul_right _ hS
    calc 4 * W * 2 ^ 128 + 4 * W * 2 ^ 79 + 176 * (W * W) + 200 * ((S + 512) * W)
        ≤ 4 * W * 2 ^ 128 + 4 * W * 2 ^ 79 + 176 * (2 ^ 106 * W) + 200 * (2 ^ 101 * W) := by
          gcongr
      _ ≤ (2 ^ 12 + 1) * W * 2 ^ 118 := by ring_nf; omega
  have h508 : (2 : ℝ≥0∞)⁻¹ ^ 508 ≤ 2⁻¹ ^ 256 :=
    pow_le_pow_right_of_le_one' (by norm_num) (by norm_num)
  unfold birthday storedData
  rw [two_inv_pow_eq_mul 128 128, two_inv_pow_eq_mul 177 79, two_inv_pow_eq_mul 138 118]
  simp only [show 128 + 128 = 256 from rfl]
  calc 4 * (W : ℝ≥0∞) * (2 ^ 128 * 2⁻¹ ^ 256 + 2 ^ 79 * 2⁻¹ ^ 256) +
        88 * ((W : ℝ≥0∞) ^ 2 * (2⁻¹ ^ 256 + 2⁻¹ ^ 508)) +
        8 * (25 * ((S : ℝ≥0∞) + 512) * W * 2⁻¹ ^ 256)
      ≤ 4 * (W : ℝ≥0∞) * (2 ^ 128 * 2⁻¹ ^ 256 + 2 ^ 79 * 2⁻¹ ^ 256) +
        88 * ((W : ℝ≥0∞) ^ 2 * (2⁻¹ ^ 256 + 2⁻¹ ^ 256)) +
        8 * (25 * ((S : ℝ≥0∞) + 512) * W * 2⁻¹ ^ 256) := by gcongr
    _ = (4 * W * 2 ^ 128 + 4 * W * 2 ^ 79 + 176 * (W * W) + 200 * ((S + 512) * W)) *
        (2 : ℝ≥0∞)⁻¹ ^ 256 := by ring
    _ ≤ ((2 ^ 12 + 1) * W * 2 ^ 118) * 2⁻¹ ^ 256 := by gcongr; exact_mod_cast key
    _ = (2 ^ 12 + 1) * (W : ℝ≥0∞) * (2 ^ 118 * 2⁻¹ ^ 256) := by ring

/-- **The work's floors**: `(c + 1)² · c · work ≤ (2c + 1) · ((7c + 34 + R) · time + (c + 1) · X +
c (c + 1) · Y)` for the reduction's time `F + R · N + X + c · (6 · N + Y)` with
`(c + 1) · F ≤ (c + 34) · time` and at most `(c + 1) · N ≤ time` recorded calls, `R` the reader's
price a call. -/
theorem work_floors (G : SaltedGuest) (c time proofs size : ℕ) :
    (c + 1) * (c + 1) * c * aggregationWorkFor G c time proofs size ≤
      (2 * c + 1) * ((7 * c + 34 + Record.readCallPrice (indexLevels (time / (c + 1)))) * time +
        (c + 1) * extractionTime proofs size +
        c * (c + 1) * (recordsBound proofs size + seedEvaluations G +
          preparationCallsBound size)) := by
  set T := reductionTime G c time proofs size
  set N := time / (c + 1)
  set R := Record.readCallPrice (indexLevels N)
  set F := (c + 34) * time / (c + 1)
  set X := extractionTime proofs size
  set Y := recordsBound proofs size + seedEvaluations G + preparationCallsBound size
  have hT : T = F + R * N + X + c * (6 * N + Y) := by
    simp only [T, F, X, Y, R, N, reductionTime]
    ring
  have hF : (c + 1) * F ≤ (c + 34) * time := Nat.mul_div_le _ _
  have hN : (c + 1) * N ≤ time := Nat.mul_div_le _ _
  have hq1 : (c + 1) * (T / (c + 1)) ≤ T := Nat.mul_div_le _ _
  have hq2 : c * (T / c) ≤ T := Nat.mul_div_le _ _
  -- `c (c + 1) · work ≤ (2c + 1) · T`.
  have hW : (c + 1) * c * aggregationWorkFor G c time proofs size ≤ (2 * c + 1) * T := by
    unfold aggregationWorkFor
    nlinarith
  have hRN : (c + 1) * (R * N) ≤ R * time := by
    calc (c + 1) * (R * N) = R * ((c + 1) * N) := by ring
      _ ≤ R * time := Nat.mul_le_mul_left _ hN
  have hcN : 6 * c * ((c + 1) * N) ≤ 6 * c * time := Nat.mul_le_mul_left _ hN
  have hTc : (c + 1) * T ≤ (7 * c + 34 + R) * time + (c + 1) * X + c * (c + 1) * Y := by
    have e1 : (c + 1) * T = (c + 1) * F + (c + 1) * (R * N) + (c + 1) * X +
        6 * c * ((c + 1) * N) + c * (c + 1) * Y := by
      rw [hT]; ring
    have e2 : (7 * c + 34 + R) * time = (c + 34) * time + R * time + 6 * c * time := by ring
    rw [e1, e2]
    omega
  calc (c + 1) * (c + 1) * c * aggregationWorkFor G c time proofs size
      = (c + 1) * ((c + 1) * c * aggregationWorkFor G c time proofs size) := by ring
    _ ≤ (c + 1) * ((2 * c + 1) * T) := Nat.mul_le_mul_left _ hW
    _ = (2 * c + 1) * ((c + 1) * T) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hTc

/-- **The work within the line, by coefficients**: where the reader's price a recorded call is at
most `Rb`, the extraction time at most `eP · proofs + eS · size`, `q` times the records' bound, the
seed's evaluations and the preparation's calls at most `rP · proofs + rS · size`, and the
coefficients satisfy the three inequalities below, the work is within
`(2^14 / (2^12 + 1)) · ((k₁ · time + a · proofs + b · size) / c + k₂ · time / c^2 + d · proofs +
e · size)`. The inequalities are those of the adversary's time and its recorded calls, of the terms
in `proofs` and of the terms in `size`; a change of the reader's price changes `Rb`, and with it
`k₁` and `k₂`, a change of the extractor's prices changes `eP` and `eS`, and with them `a` and
`b`, and a change of the evaluations or the calls changes `rP` and `rS`, and with them `d` and
`e`. -/
theorem work_mul_le_of (G : SaltedGuest)
    {c time proofs size Rb eP eS q rP rS k₁ k₂ a b d e : ℕ}
    (hR : Record.readCallPrice (indexLevels (time / (c + 1))) ≤ Rb)
    (hX : extractionTime proofs size ≤ eP * proofs + eS * size)
    (hY : q * (recordsBound proofs size + seedEvaluations G + preparationCallsBound size) ≤
      rP * proofs + rS * size)
    (hq : 0 < q)
    (hTime : (2 ^ 12 + 1) * c * (2 * c + 1) * (7 * c + 34 + Rb) ≤
      2 ^ 14 * ((c + 1) * (c + 1)) * (k₁ * c + k₂))
    (hProofs : (2 ^ 12 + 1) * (2 * c + 1) * (q * eP + c * rP) ≤
      2 ^ 14 * q * ((c + 1) * (a + c * d)))
    (hSize : (2 ^ 12 + 1) * (2 * c + 1) * (q * eS + c * rS) ≤
      2 ^ 14 * q * ((c + 1) * (b + c * e))) :
    (2 ^ 12 + 1) * c ^ 2 * aggregationWorkFor G c time proofs size ≤
      2 ^ 14 * (c * (k₁ * time + a * proofs + b * size) + k₂ * time +
        c ^ 2 * (d * proofs + e * size)) := by
  have hf := work_floors G c time proofs size
  set R := Record.readCallPrice (indexLevels (time / (c + 1)))
  set X := extractionTime proofs size
  set Y := recordsBound proofs size + seedEvaluations G + preparationCallsBound size
  set W := aggregationWorkFor G c time proofs size
  have hpos : 0 < q * ((c + 1) * (c + 1)) := Nat.mul_pos hq (by positivity)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  have hRt : (7 * c + 34 + R) * time ≤ (7 * c + 34 + Rb) * time :=
    Nat.mul_le_mul_right _ (by omega)
  calc q * ((c + 1) * (c + 1)) * ((2 ^ 12 + 1) * c ^ 2 * W)
      = (2 ^ 12 + 1) * c * (q * ((c + 1) * (c + 1) * c * W)) := by ring
    _ ≤ (2 ^ 12 + 1) * c * (q * ((2 * c + 1) * ((7 * c + 34 + R) * time + (c + 1) * X +
          c * (c + 1) * Y))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hf)
    _ = (2 ^ 12 + 1) * c * ((2 * c + 1) * (q * ((7 * c + 34 + R) * time) +
          (c + 1) * (q * X) + c * (c + 1) * (q * Y))) := by ring
    _ ≤ (2 ^ 12 + 1) * c * ((2 * c + 1) * (q * ((7 * c + 34 + Rb) * time) +
          (c + 1) * (q * (eP * proofs + eS * size)) + c * (c + 1) * (rP * proofs + rS * size))) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hRt) (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ hX))) (Nat.mul_le_mul_left _ hY)
    _ = q * time * ((2 ^ 12 + 1) * c * (2 * c + 1) * (7 * c + 34 + Rb)) +
          c * (c + 1) * proofs * ((2 ^ 12 + 1) * (2 * c + 1) * (q * eP + c * rP)) +
          c * (c + 1) * size * ((2 ^ 12 + 1) * (2 * c + 1) * (q * eS + c * rS)) := by ring
    _ ≤ q * time * (2 ^ 14 * ((c + 1) * (c + 1)) * (k₁ * c + k₂)) +
          c * (c + 1) * proofs * (2 ^ 14 * q * ((c + 1) * (a + c * d))) +
          c * (c + 1) * size * (2 ^ 14 * q * ((c + 1) * (b + c * e))) := by
        refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
        · exact Nat.mul_le_mul_left _ hTime
        · exact Nat.mul_le_mul_left _ hProofs
        · exact Nat.mul_le_mul_left _ hSize
    _ = q * ((c + 1) * (c + 1)) * (2 ^ 14 * (c * (k₁ * time + a * proofs + b * size) +
          k₂ * time + c ^ 2 * (d * proofs + e * size))) := by ring

/-- **The index's levels** at the recorded calls of a time whose quarter is at most `2^98` steps a
call price: at most `99`. -/
theorem indexLevels_calls_le {c time : ℕ} (hc : 1 ≤ c) (h : 4 * time / c ≤ 2 ^ 100) :
    indexLevels (time / (c + 1)) ≤ 99 := by
  have h1 : time / (c + 1) ≤ time / c := Nat.div_le_div_left (by omega) (by omega)
  have h2 : 4 * (time / c) ≤ 4 * time / c := Nat.mul_div_le_mul_div_assoc 4 time c
  unfold indexLevels
  generalize time / (c + 1) = M at h1 ⊢
  generalize time / c = K at h1 h2
  generalize 4 * time / c = L at h h2
  have h3 : M + 2 < 2 ^ 99 := by omega
  have h4 : Nat.log2 (M + 2) < 99 := (Nat.log2_lt (by omega)).mpr h3
  omega

/-- **The work within the line**, at `16 ≤ c`, `1 ≤ proofs`, an index of at most `99` levels at
the recorded calls and at most `2^21` evaluations of the seed: `(2^12 + 1) · c^2 · work ≤
2^14 · (c · (4 · time + 2^51 · proofs + 2^12 · size) + 2^15 · time +
c^2 · (2^25 · proofs + size))`. -/
theorem aggregationWork_mul_le (G : SaltedGuest) {c time proofs size : ℕ}
    (hp1 : 1 ≤ proofs) (hD : indexLevels (time / (c + 1)) ≤ 99)
    (hSeed : seedEvaluations G ≤ 2 ^ 21) :
    (2 ^ 12 + 1) * c ^ 2 * aggregationWorkFor G c time proofs size ≤
      2 ^ 14 * (c * (4 * time + 2 ^ 51 * proofs + 2 ^ 12 * size) + 2 ^ 15 * time +
        c ^ 2 * (2 ^ 25 * proofs + size)) := by
  have h := work_mul_le_of G (c := c) (time := time) (proofs := proofs) (size := size)
    (Rb := 48030) (eP := 2 ^ 52 - 2 ^ 47) (eS := 4289) (q := 12) (rP := 12 * (2 ^ 25 + 2 ^ 22))
    (rS := 13) (k₁ := 4) (k₂ := 2 ^ 15) (a := 2 ^ 51) (b := 2 ^ 12) (d := 2 ^ 25) (e := 1)
    (by unfold Record.readCallPrice; omega)
    (by unfold extractionTime decoderBound; omega)
    (by unfold recordsBound preparationCallsBound; omega)
    (by norm_num) (by ring_nf; omega) (by ring_nf; omega) (by ring_nf; omega)
  simpa only [Nat.one_mul] using h

/-- **The line's parts**: where the line is at most `2^100`, its terms in the time and the size. -/
theorem line_parts {c time proofs size : ℕ}
    (hWork : (4 * time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 15 * time / c ^ 2 +
      2 ^ 25 * proofs + size ≤ 2 ^ 100) :
    4 * time / c ≤ 2 ^ 100 := by
  have : 4 * time / c ≤ (4 * time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c :=
    Nat.div_le_div_right (by omega)
  generalize 4 * time / c = L at this ⊢
  generalize (4 * time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c = V at this hWork
  generalize 2 ^ 15 * time / c ^ 2 = Z at hWork
  omega

/-- **The work's range** under the end statement's range hypotheses. -/
theorem aggregationWork_le (G : SaltedGuest) {c time proofs size : ℕ} (hc : 16 ≤ c)
    (hp1 : 1 ≤ proofs) (hSeed : seedEvaluations G ≤ 2 ^ 21)
    (hWork : (4 * time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 15 * time / c ^ 2 +
      2 ^ 25 * proofs + size ≤ 2 ^ 100) :
    aggregationWorkFor G c time proofs size ≤ 2 ^ 106 := by
  have hD := indexLevels_calls_le (by omega) (line_parts hWork)
  have h := aggregationWork_mul_le G (time := time) (size := size) hp1 hD hSeed
  set V := 4 * time + 2 ^ 51 * proofs + 2 ^ 12 * size
  set C := c ^ 2
  have hC : 0 < C := by positivity
  have hV : V < c * (V / c + 1) := Nat.lt_mul_div_succ V (by omega)
  have hZ : 2 ^ 15 * time < C * (2 ^ 15 * time / C + 1) := Nat.lt_mul_div_succ _ hC
  have hcV : c * V ≤ C * (V / c + 1) := by
    have := Nat.mul_le_mul_left c hV.le
    calc c * V ≤ c * (c * (V / c + 1)) := this
      _ = C * (V / c + 1) := by simp only [C]; ring
  have hsum : c * V + 2 ^ 15 * time + C * (2 ^ 25 * proofs + size) ≤ C * (2 ^ 100 + 2) := by
    have e : C * (2 ^ 100 + 2) ≥ C * (V / c + 1) + C * (2 ^ 15 * time / C + 1) +
        C * (2 ^ 25 * proofs + size) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h2 : C * ((2 ^ 12 + 1) * aggregationWorkFor G c time proofs size) ≤
      C * (2 ^ 14 * (2 ^ 100 + 2)) := by
    calc C * ((2 ^ 12 + 1) * aggregationWorkFor G c time proofs size)
        = (2 ^ 12 + 1) * C * aggregationWorkFor G c time proofs size := by ring
      _ ≤ 2 ^ 14 * (c * V + 2 ^ 15 * time + C * (2 ^ 25 * proofs + size)) := h
      _ ≤ 2 ^ 14 * (C * (2 ^ 100 + 2)) := Nat.mul_le_mul_left _ hsum
      _ = C * (2 ^ 14 * (2 ^ 100 + 2)) := by ring
  have h3 := Nat.le_of_mul_le_mul_left h2 hC
  omega

/-- **The exact bound within the one line**, at `16 ≤ c`, `1 ≤ proofs`, at most `2^21` evaluations
of the seed, the work's range and at most `2^101 - 512` bits. -/
theorem exact_le_line (G : SaltedGuest) {c time proofs size S : ℕ} (hc : 16 ≤ c)
    (hp1 : 1 ≤ proofs) (hSeed : seedEvaluations G ≤ 2 ^ 21)
    (hWork : (4 * time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 15 * time / c ^ 2 +
      2 ^ 25 * proofs + size ≤ 2 ^ 100) (hS : S + 512 ≤ 2 ^ 101) :
    4 * (aggregationWorkFor G c time proofs size : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        88 * birthday (aggregationWorkFor G c time proofs size) +
        8 * storedData S (aggregationWorkFor G c time proofs size) ≤
      ((4 * (time : ℝ≥0∞) + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 15 * time / c ^ 2 +
        2 ^ 25 * proofs + size) * 2⁻¹ ^ 124 := by
  set W := aggregationWorkFor G c time proofs size
  have hW := aggregationWork_le G hc hp1 hSeed hWork
  have hD := indexLevels_calls_le (by omega) (line_parts hWork)
  have hmul := aggregationWork_mul_le G (time := time) (size := size) hp1 hD hSeed
  refine (exact_le_work hW hS).trans ?_
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have hct : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top c
  have hc20 : (c : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have hc2t : (c : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hct
  set V : ℝ≥0∞ := 4 * (time : ℝ≥0∞) + 2 ^ 51 * proofs + 2 ^ 12 * size
  have hdiv : (c : ℝ≥0∞) ^ 2 * (V / c) = c * V := by
    rw [pow_two, mul_assoc, ENNReal.mul_div_cancel hc0 hct]
  have hdiv2 : (c : ℝ≥0∞) ^ 2 * (2 ^ 15 * time / c ^ 2) = 2 ^ 15 * time :=
    ENNReal.mul_div_cancel hc20 hc2t
  have hmul' : (c : ℝ≥0∞) ^ 2 * ((2 ^ 12 + 1) * W) ≤
      (c : ℝ≥0∞) ^ 2 * (2 ^ 14 * (V / c + 2 ^ 15 * time / c ^ 2 + (2 ^ 25 * proofs + size))) := by
    calc (c : ℝ≥0∞) ^ 2 * ((2 ^ 12 + 1) * W) = (((2 ^ 12 + 1) * c ^ 2 * W : ℕ) : ℝ≥0∞) := by
          push_cast; ring
      _ ≤ ((2 ^ 14 * (c * (4 * time + 2 ^ 51 * proofs + 2 ^ 12 * size) + 2 ^ 15 * time +
            c ^ 2 * (2 ^ 25 * proofs + size)) : ℕ) : ℝ≥0∞) := by exact_mod_cast hmul
      _ = 2 ^ 14 * ((c : ℝ≥0∞) ^ 2 * (V / c) + (c : ℝ≥0∞) ^ 2 * (2 ^ 15 * time / c ^ 2) +
            (c : ℝ≥0∞) ^ 2 * (2 ^ 25 * proofs + size)) := by
          rw [hdiv, hdiv2]; push_cast; ring
      _ = _ := by ring
  have hle := (ENNReal.mul_le_mul_iff_right hc20 hc2t).mp hmul'
  calc (2 ^ 12 + 1) * (W : ℝ≥0∞) * 2⁻¹ ^ 138
      ≤ 2 ^ 14 * (V / c + 2 ^ 15 * time / c ^ 2 + (2 ^ 25 * proofs + size)) * 2⁻¹ ^ 138 := by
        gcongr
    _ = (V / c + 2 ^ 15 * time / c ^ 2 + 2 ^ 25 * proofs + size) *
          (2 ^ 14 * 2⁻¹ ^ (124 + 14)) := by ring
    _ = _ := by rw [← two_inv_pow_eq_mul 124 14]

/-! ## The figures -/

/-- **The work at the figures**: at `c = 2^12` and `time = 2^12 · 2^60`, with at most `1300`
proofs, a size of at most `2^50` and at most `2^21` evaluations of the seed,
`(2^12 + 1) · work ≤ 2^77`. -/
theorem figures_work_le (G : SaltedGuest) (hSeed : seedEvaluations G ≤ 2 ^ 21) {proofs size : ℕ}
    (hp : proofs ≤ 1300) (hs : size ≤ 2 ^ 50) :
    (2 ^ 12 + 1) * aggregationWorkFor G (2 ^ 12) (2 ^ 12 * 2 ^ 60) proofs size ≤ 2 ^ 77 := by
  have hR : ∀ D, D ≤ 60 → Record.readCallPrice D ≤ 34380 := fun D hD ↦ by
    unfold Record.readCallPrice; omega
  have hD : indexLevels (2 ^ 12 * 2 ^ 60 / (2 ^ 12 + 1)) ≤ 60 := by
    unfold indexLevels
    have h3 : 2 ^ 12 * 2 ^ 60 / (2 ^ 12 + 1) + 2 < 2 ^ 60 := by norm_num
    generalize 2 ^ 12 * 2 ^ 60 / (2 ^ 12 + 1) = M at h3 ⊢
    have h4 := (Nat.log2_lt (by omega)).mpr h3
    omega
  have hR' := hR _ hD
  unfold aggregationWorkFor
  rw [reductionTime_eq]
  generalize Record.readCallPrice (indexLevels (2 ^ 12 * 2 ^ 60 / (2 ^ 12 + 1))) = R at hR' ⊢
  unfold extractionTime recordsBound preparationCallsBound decoderBound
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv]
  omega

/-- **The event at the figures**: at `c = 2^12` and `time = 2^12 · 2^60`, with at most `1300`
proofs and a size of at most `2^50`, the exact bound is at most `2^-61`. -/
theorem exact_le_figures (G : SaltedGuest) (hSeed : seedEvaluations G ≤ 2 ^ 21) {proofs size S : ℕ}
    (hp : proofs ≤ 1300) (hs : size ≤ 2 ^ 50) (hS : S + 512 ≤ 2 ^ 101) :
    4 * (aggregationWorkFor G (2 ^ 12) (2 ^ 12 * 2 ^ 60) proofs size : ℝ≥0∞) *
        (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        88 * birthday (aggregationWorkFor G (2 ^ 12) (2 ^ 12 * 2 ^ 60) proofs size) +
        8 * storedData S (aggregationWorkFor G (2 ^ 12) (2 ^ 12 * 2 ^ 60) proofs size) ≤
      2⁻¹ ^ 61 := by
  have h := figures_work_le G hSeed hp hs
  set W := aggregationWorkFor G (2 ^ 12) (2 ^ 12 * 2 ^ 60) proofs size
  refine (exact_le_work (by omega) hS).trans ?_
  have h' : (2 ^ 12 + 1) * (W : ℝ≥0∞) ≤ 2 ^ 77 := by exact_mod_cast h
  calc (2 ^ 12 + 1) * (W : ℝ≥0∞) * 2⁻¹ ^ 138 ≤ 2 ^ 77 * 2⁻¹ ^ 138 := by gcongr
    _ = 2⁻¹ ^ 61 := by rw [two_inv_pow_eq_mul 61 77]

/-- **The event is empty at no proofs**: the root is a node of the extracted tree. -/
theorem event_empty_of_zero (G : SaltedGuest) (A : OracleProgram) (c time size : ℕ) :
    Pr[salt | ∃ output ∈ A.outputFor G c keccakF salt time,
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

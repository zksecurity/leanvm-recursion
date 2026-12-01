/-
  Recursion.Bounded.Assembly

  The event of the end statement within the four games, each within twice its ideal bound, and the
  four bounds summed.
-/

import Recursion.Bounded.Average
import Recursion.Bounded.Bits
import Recursion.Bounded.Event
import Recursion.Bounded.HalvesBound

/-!
# The assembly

`aggregationWorkFor G c time proofs size` is the work behind the bound at `c` steps a call: the
reduction's time `reductionTime` divided by `c`, the most calls and evaluations of checking together
on every run of the ideal adversary that runs the reduction (`average_le_idealAdvantage`).

**`event_le_exact`**: for a correct guest whose seed takes at most `2^21` evaluations, at a call
price `c ≥ 1`, under the hypotheses on Keccak for the collision, batching and membership games and
on Keccak-f's halves for the proof-challenge game, for an adversary of at most `2^63` bits, a work
of at most `2^117` and fewer than `2^64 - 2` proofs, the event of the end statement has probability
at most `4 · work · (2^-128 + 2^-177) + 320 · birthday work + 2^48 · storedData (A.bits + E) work`,
with `E` the bits the reduction adds at the preparation's program and the aggregation extractor, at
most `2^47`. On the event one of the four games is won by the checked output of the reduction at
that game's part of the records (`event_wins`). Each of the three games against Keccak-f[1600] is
won with probability at most the advantage at the reduction's time and bits, at most `2^64`, so at
most twice the average advantage and `2^-200` (the hypothesis), so at most twice the ideal advantage
of its local game and `2^-200` (`average_le_idealAdvantage`, `idealAdvantage_collision_le`,
`idealAdvantage_challenge_le`). The proof-challenge game over Keccak's halves is won with
probability at most twice the average advantage over pairs and `2^-200`, so at most twice the bound
against the reduction's bits stored about a pair at `Q = 2 (time' - c · seedEvaluations G) / c`
half queries (`halvesGame_le`); with `Q + 4k ≤ 2 · work` (`halfQueries_le`) its term is at most
`4 · work · 2^-128 + 256 · birthday work + 2^47 · storedData (A.bits + E) work + work · 2^-190`
(`halvesTerm_le`). The four bounds sum to the exact bound, the reductions' extra bits (at most
`440`), the proof game's last term and the three `2^-200` absorbed by the gap between the errors of
batching and membership and `2^-177`, at a work of at least one (`bounds_sum_le`).

**The rounding** (`exact_le_line`): at `32 ≤ c`, `1 ≤ proofs`, at most `2^21` evaluations of the
seed and within the range hypothesis, the exact bound is at most
`((time + 2^51 · proofs + 2^12 · size) / c + 2^25 · proofs + 2 · size) · 2^-125`. The extraction and
the records are of at most `proofs` nodes. The coefficients come from `work_mul_le_of`, whose three
inequalities, of the adversary's time, of the terms in `proofs` and of the terms in `size`,
`aggregationWork_mul_le` checks at these numbers: a
unit of the size costs at most `5158` steps of the extraction (`sizeUnitPrice_le`) and `3`
evaluations of the records and a `12`th of the preparation's call, at `c` steps each. The
coefficient of `time / c` in the exact bound is about `4 · (c + 18) / (c + 1)`, which is `8` at
`c = 16` and below `8` with room for the bound's other terms from `c = 17` on.

**The figures** (`figures_work_le`): at `c = 2^12` and `time = 2^12 · 2^60`, with at most `1300`
proofs and a size of at most `2^50`, `(2^12 + 1) · work ≤ 2^73`, so the exact bound is at most
`2^-65` (`exact_le_figures`). Both roundings go through `exact_le_work`: at a work of at most
`2^100` and at most `2^64 - 512` bits, the exact bound is at most `(2^12 + 1) · work · 2^-138`.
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

/-- **The gap below `4 · 2^-177`**: it holds the errors of batching and membership, the stored data
of `440` bits in three games, the proof game's rest and the three slacks `2^-200` of the
hypotheses. -/
theorem gap_le : 4 * (16417 * (2 : ℝ≥0∞)⁻¹ ^ 192) + 6 * 25 * 440 * 2⁻¹ ^ 256 + 2⁻¹ ^ 190 +
    3 * 2⁻¹ ^ 200 ≤ 4 * 2⁻¹ ^ 177 := by
  rw [two_inv_pow_eq_mul 192 64, two_inv_pow_eq_mul 190 66, two_inv_pow_eq_mul 200 56,
    two_inv_pow_eq_mul 177 79]
  have h : (4 * (16417 * 2 ^ 64) + 6 * 25 * 440 + 2 ^ 66 + 3 * 2 ^ 56 : ℝ≥0∞) ≤ 4 * 2 ^ 79 := by
    have : (4 * (16417 * 2 ^ 64) + 6 * 25 * 440 + 2 ^ 66 + 3 * 2 ^ 56 : ℕ) ≤ 4 * 2 ^ 79 := by
      norm_num
    exact_mod_cast this
  calc 4 * (16417 * (2 ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 256)) + 6 * 25 * 440 * 2⁻¹ ^ 256 +
        2 ^ 66 * 2⁻¹ ^ 256 + 3 * (2 ^ 56 * 2⁻¹ ^ 256)
      = (4 * (16417 * 2 ^ 64) + 6 * 25 * 440 + 2 ^ 66 + 3 * 2 ^ 56) * 2⁻¹ ^ 256 := by ring
    _ ≤ 4 * 2 ^ 79 * 2⁻¹ ^ 256 := by gcongr
    _ = 4 * (2 ^ 79 * 2⁻¹ ^ 256) := by ring

/-- **The four bounds sum to the exact bound**, at bits at most its own and `440` and at least
one evaluation: the proof game's term `X` within its bound in the work, the extra `440` bits,
the proof game's rest and the three slacks `2^-200` of the hypotheses absorbed by the errors'
gap. -/
theorem bounds_sum_le {e : ℝ≥0∞} {bitsP S : ℕ} {dB dM X : ℝ≥0∞} (he1 : 1 ≤ e)
    (hbits : bitsP ≤ S + 440) (hdBM : dB + dM ≤ 16417 * 2⁻¹ ^ 192)
    (hX : X ≤ 4 * e * 2⁻¹ ^ 128 + 256 * birthday e + 2 ^ 47 * storedData S e +
      e * 2⁻¹ ^ 190) :
    (2 * (2 * birthday e + storedData bitsP e) + 2⁻¹ ^ 200) + X +
        (2 * (2 * (e * dB + 7 * birthday e) + storedData bitsP e) + 2⁻¹ ^ 200) +
        (2 * (2 * (e * dM + 7 * birthday e) + storedData bitsP e) + 2⁻¹ ^ 200) ≤
      4 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 320 * birthday e + 2 ^ 48 * storedData S e := by
  have hs := storedData_mono hbits (le_refl e)
  rw [storedData_add] at hs
  simp only [Nat.cast_ofNat] at hs
  calc (2 * (2 * birthday e + storedData bitsP e) + 2⁻¹ ^ 200) + X +
        (2 * (2 * (e * dB + 7 * birthday e) + storedData bitsP e) + 2⁻¹ ^ 200) +
        (2 * (2 * (e * dM + 7 * birthday e) + storedData bitsP e) + 2⁻¹ ^ 200)
      ≤ (2 * (2 * birthday e + storedData bitsP e) + 2⁻¹ ^ 200) +
        (4 * e * 2⁻¹ ^ 128 + 256 * birthday e + 2 ^ 47 * storedData S e + e * 2⁻¹ ^ 190) +
        (2 * (2 * (e * dB + 7 * birthday e) + storedData bitsP e) + 2⁻¹ ^ 200) +
        (2 * (2 * (e * dM + 7 * birthday e) + storedData bitsP e) + 2⁻¹ ^ 200) := by gcongr
    _ = 4 * e * 2⁻¹ ^ 128 + 4 * e * (dB + dM) + 316 * birthday e +
        (2 ^ 47 * storedData S e + 6 * storedData bitsP e) + e * 2⁻¹ ^ 190 +
        1 * (3 * 2⁻¹ ^ 200) := by ring
    _ ≤ 4 * e * 2⁻¹ ^ 128 + 4 * e * (16417 * 2⁻¹ ^ 192) + 320 * birthday e +
        (2 ^ 47 * storedData S e + 6 * (storedData S e + 25 * 440 * e * 2⁻¹ ^ 256)) +
        e * 2⁻¹ ^ 190 + e * (3 * 2⁻¹ ^ 200) := by
        gcongr
        norm_num
    _ = 4 * e * 2⁻¹ ^ 128 + e * (4 * (16417 * 2⁻¹ ^ 192) + 6 * 25 * 440 * 2⁻¹ ^ 256 +
          2⁻¹ ^ 190 + 3 * 2⁻¹ ^ 200) + 320 * birthday e +
        (2 ^ 47 + 6) * storedData S e := by ring
    _ ≤ 4 * e * 2⁻¹ ^ 128 + e * (4 * 2⁻¹ ^ 177) + 320 * birthday e + 2 ^ 48 * storedData S e := by
        gcongr
        · exact gap_le
        · norm_num
    _ = 4 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 320 * birthday e + 2 ^ 48 * storedData S e := by ring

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
time divided by `callPrice`, the most calls it makes and evaluations of checking its records
together, a call costing it at least `callPrice + 1` steps and an evaluation `callPrice`. -/
def aggregationWorkFor (G : SaltedGuest) (callPrice time proofs size : ℕ) : ℕ :=
  reductionTime G callPrice time proofs size / callPrice

/-- **The records' bound, the seed's evaluations and the preparation's calls are within the
work.** -/
theorem recordsBound_le_work (G : SaltedGuest) {c : ℕ} (hc : 1 ≤ c) (time proofs size : ℕ) :
    recordsBound proofs size + seedEvaluations G + preparationCallsBound size ≤
      aggregationWorkFor G c time proofs size := by
  exact (Nat.le_div_iff_mul_le hc).mpr (by
    rw [Nat.mul_comm]
    unfold reductionTime
    exact Nat.le_add_left _ _)

/-- **A game played by the reduction**: under the hypothesis on Keccak for a game on the whole
records, the reduction at a part, of at most `2^64` bits, wins the game within the reduction's time
with at most twice the ideal advantage of the local game, at the work and the reduction's bits and
one, and `2^-200`. -/
theorem game_le_ideal {G : SaltedGuest} {game : Game} {localGame : LocalGame}
    (embedding : GameOnRecords G game localGame) {c : ℕ} (hc : 1 ≤ c)
    (hKeccak : KeccakAsHardAsRandomFor G c game) (R : OracleProgram) (hR : R.bits ≤ 2 ^ 64)
    (time proofs size : ℕ) :
    Pr[salt | ∃ r ∈ R.checkedOutputFor G game c keccakF salt (reductionTime G c time proofs size),
        game.Wins keccakF salt r] ≤
      2 * localGame.idealAdvantage G (aggregationWorkFor G c time proofs size) (R.bits + 1) +
        2⁻¹ ^ 200 := by
  set T := reductionTime G c time proofs size
  have h1 : Pr[salt | ∃ r ∈ R.checkedOutputFor G game c keccakF salt T, game.Wins keccakF salt r] ≤
      game.advantageFor G c keccakF T R.bits :=
    le_iSup₂ (f := fun (P : OracleProgram) (_ : P.bits ≤ R.bits) ↦
      Pr[salt | ∃ r ∈ P.checkedOutputFor G game c keccakF salt T, game.Wins keccakF salt r]) R
      le_rfl
  refine h1.trans ((hKeccak T R.bits hR).trans ?_)
  gcongr
  exact average_le_idealAdvantage embedding hc T R.bits

/-- **The proof game played by the reduction**: under the hypothesis on Keccak-f's halves, the
reduction at a part, of at most `2^64` bits, wins the proof-challenge game over Keccak's halves
within the reduction's time with at most twice the bound against its bits and one stored about a
uniformly random pair, at `2 (time' - c · seedEvaluations G) / c` half queries, and `2^-200`. -/
theorem halvesGame_le {G : SaltedGuest} {c : ℕ} (hc : 1 ≤ c)
    (hKeccak : KeccakHalvesAsHardAsRandomFor G c (proofGameFor G)) (R : OracleProgram)
    (hR : R.bits ≤ 2 ^ 64) (time' : ℕ) :
    let Q := 2 * (time' - c * seedEvaluations G) / c
    Pr[salt | ∃ r ∈ R.pairOutputFor G (proofGameFor G) c keccakHalves salt time',
        WinsProofAt G keccakHalves salt r] ≤
      2 * (2 * Split.presetProofBound (Split.saltBlocks G) (Q + 4 * Split.saltBlocks G)
          (6 * (R.bits + 1 + 512) * (4 * Split.saltBlocks G + (2 ^ 23 + 2) * Q)) +
        2 * 2⁻¹ ^ 256) + 2⁻¹ ^ 200 := by
  intro Q
  have h1 : Pr[salt | ∃ r ∈ R.pairOutputFor G (proofGameFor G) c keccakHalves salt time',
      WinsProofAt G keccakHalves salt r] ≤
      (proofGameFor G).advantageFor G c keccakHalves time' R.bits :=
    le_iSup₂ (f := fun (P : OracleProgram) (_ : P.bits ≤ R.bits) ↦
      Pr[salt | ∃ r ∈ P.pairOutputFor G (proofGameFor G) c keccakHalves salt time',
        WinsProofAt G keccakHalves salt r]) R le_rfl
  refine h1.trans ((hKeccak time' R.bits hR).trans ?_)
  gcongr
  exact pairAverage_le G hc time' R.bits

/-- **The half queries are within twice the work**: at `Q = 2 (time' - c · seedEvaluations G) / c`
for the reduction's time `time'`, `Q + 4k ≤ 2 · work`, the seed's evaluations being at least
`2k + 1` and at most the work. -/
theorem halfQueries_le (G : SaltedGuest) {c : ℕ} (hc : 1 ≤ c) (time proofs size : ℕ) :
    2 * (reductionTime G c time proofs size - c * seedEvaluations G) / c +
        4 * Split.saltBlocks G ≤ 2 * aggregationWorkFor G c time proofs size := by
  set T := reductionTime G c time proofs size
  set W := aggregationWorkFor G c time proofs size
  set sE := seedEvaluations G
  set Q := 2 * (T - c * sE) / c
  have hk : 2 * Split.saltBlocks G + 1 ≤ sE := by
    simp only [sE, seedEvaluations, Split.saltBlocks, keccakBlocks]
    omega
  have hW : sE ≤ W := by
    have := recordsBound_le_work G hc time proofs size
    omega
  have hQ : Q * c ≤ 2 * (T - c * sE) := Nat.div_mul_le_self _ _
  have hT : T < c * (W + 1) := Nat.lt_mul_div_succ T (by omega)
  rw [Nat.mul_succ] at hT
  by_cases hs : c * sE ≤ T
  · have h1 : c * (Q + 2 * sE) < c * (2 * W + 2) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm c Q]
      have : c * (2 * sE) = 2 * (c * sE) := by ring
      have : c * (2 * W) = 2 * (c * W) := by ring
      omega
    have h2 := Nat.lt_of_mul_lt_mul_left h1
    omega
  · have hQ0 : Q = 0 := by
      simp only [Q]
      rw [show T - c * sE = 0 by omega]
      simp
    omega

/-- **The event within the exact bound**, at a call price `c ≥ 1`, for a guest whose seed takes at
most `2^21` evaluations, an adversary of at most `2^63` bits, a work of at most `2^117` and fewer
than `2^64 - 2` proofs. -/
theorem event_le_exact (G : SaltedGuest) (hG : G.Correct) (hSeed : seedEvaluations G ≤ 2 ^ 21)
    (c : ℕ) (hc : 1 ≤ c)
    (hCollision : KeccakAsHardAsRandomFor G c (collisionGameFor G))
    (hProof : KeccakHalvesAsHardAsRandomFor G c (proofGameFor G))
    (hBatching : KeccakAsHardAsRandomFor G c (batchingGameFor G))
    (hMembership : KeccakAsHardAsRandomFor G c (membershipGameFor G))
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : aggregationWorkFor G c time proofs size ≤ 2 ^ 117) (hp : proofs < 2 ^ 64 - 2)
    (hBits : A.bits ≤ 2 ^ 63) :
    Pr[salt | ∃ output ∈ A.outputFor G c keccakF salt time,
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        output.nodeCount ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] ≤
      4 * (aggregationWorkFor G c time proofs size : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        320 * birthday (aggregationWorkFor G c time proofs size) +
        2 ^ 48 * storedData (A.bits + oracleReductionBits Prepare.preparationProgram
          (treeProgramOf G (nodeExtractorOf G acceptedProofSize)))
          (aggregationWorkFor G c time proofs size) := by
  set E := oracleReductionBits Prepare.preparationProgram
    (treeProgramOf G (nodeExtractorOf G acceptedProofSize))
  set W := aggregationWorkFor G c time proofs size
  -- The ranges.
  have hrw := recordsBound_le_work G hc time proofs size
  have hs : size < 2 ^ 124 := by
    unfold recordsBound at hrw
    omega
  have hW1 : 1 ≤ W := by
    unfold recordsBound at hrw
    omega
  -- The reductions' bits.
  have hE : E ≤ 2 ^ 47 := by
    have h := hG.decoderBits
    have := oracleReductionBits_le G acceptedProofSize (h.trans (by norm_num))
    omega
  have hrb : recordsBound proofs size < 2 ^ 127 := by
    unfold recordsBound
    omega
  have hRbits : ∀ part, part ≤ 3 →
      (aggregationReduction G A proofs size part).bits + 1 ≤ A.bits + E + 440 := by
    intro part hpart
    have h := bits_oracleReductionProgram_le A Prepare.preparationProgram
      (aggregationTree G).program proofs (recordsBound proofs size) part hpart
    have h1 := bits_length_le (show proofs < 2 ^ 92 by omega)
    have h2 := bits_length_le hrb
    have hE' : oracleReductionBits Prepare.preparationProgram (aggregationTree G).program = E := rfl
    rw [hE'] at h
    show (oracleReductionProgram A Prepare.preparationProgram (aggregationTree G).program
      proofs (recordsBound proofs size) part).bits + 1 ≤ _
    omega
  have hRb : ∀ part, part ≤ 3 → (aggregationReduction G A proofs size part).bits ≤ 2 ^ 64 := by
    intro part hpart
    have := hRbits part hpart
    omega
  have hcond : ∀ part, part ≤ 3 →
      ((aggregationReduction G A proofs size part).bits + 1 + 512) * W ≤ 2 ^ 250 := by
    intro part hpart
    have h1 : (aggregationReduction G A proofs size part).bits + 1 + 512 ≤ 2 ^ 101 := by
      have := hRbits part hpart
      omega
    calc ((aggregationReduction G A proofs size part).bits + 1 + 512) * W ≤ 2 ^ 101 * 2 ^ 117 :=
          Nat.mul_le_mul h1 hWork
      _ ≤ 2 ^ 250 := by norm_num
  set B := A.bits + E + 440
  -- Each game against Keccak-f within twice the bound of its local game.
  have hchallenge : ∀ (part : ℕ) (game : Game) (localGame : LocalGame),
      GameOnRecords G game localGame → part ≤ 3 → localGame ≠ .collision →
      KeccakAsHardAsRandomFor G c game →
      Pr[salt | ∃ r ∈ (aggregationReduction G A proofs size part).checkedOutputFor G game c keccakF
          salt (reductionTime G c time proofs size), game.Wins keccakF salt r] ≤
        2 * (2 * (W * localGame.error + 7 * birthday W) + storedData B W) + 2⁻¹ ^ 200 := by
    intro part game localGame embedding hpart hne hK
    refine (game_le_ideal embedding hc hK _ (hRb part hpart) time proofs size).trans ?_
    gcongr
    refine (idealAdvantage_challenge_le localGame G W _ hW1 (hcond part hpart) hne).trans ?_
    gcongr
    exact storedData_mono (hRbits part hpart) le_rfl
  have h0 : Pr[salt | ∃ r ∈ (aggregationReduction G A proofs size 0).checkedOutputFor G
      (collisionGameFor G) c keccakF salt (reductionTime G c time proofs size),
        (collisionGameFor G).Wins keccakF salt r] ≤
      2 * (2 * birthday W + storedData B W) + 2⁻¹ ^ 200 := by
    refine (game_le_ideal (collisionOnRecords G) hc hCollision _ (hRb 0 (by norm_num)) time proofs
      size).trans ?_
    gcongr
    refine (idealAdvantage_collision_le G W _ hW1 (hcond 0 (by norm_num))).trans ?_
    gcongr
    exact storedData_mono (hRbits 0 (by norm_num)) le_rfl
  -- The proof game over Keccak's halves within its bound in the work.
  have h1 := halvesGame_le hc hProof _ (hRb 1 (by norm_num)) (reductionTime G c time proofs size)
  have hk : 4 * Split.saltBlocks G + 1 ≤ 2 ^ 22 := by
    have : 2 * Split.saltBlocks G + 1 ≤ seedEvaluations G := by
      simp only [seedEvaluations, Split.saltBlocks, keccakBlocks]
      omega
    omega
  have hn := halfQueries_le G hc time proofs size
  have hp1 : 6 * ((aggregationReduction G A proofs size 1).bits + 1 + 512) *
      (4 * Split.saltBlocks G + (2 ^ 23 + 2) *
        (2 * (reductionTime G c time proofs size - c * seedEvaluations G) / c)) ≤
      12 * (2 ^ 23 + 2) * (A.bits + E + 952) * W := by
    have hb : (aggregationReduction G A proofs size 1).bits + 1 + 512 ≤ A.bits + E + 952 := by
      have := hRbits 1 (by norm_num)
      omega
    have hq : 4 * Split.saltBlocks G + (2 ^ 23 + 2) *
        (2 * (reductionTime G c time proofs size - c * seedEvaluations G) / c) ≤
        (2 ^ 23 + 2) * (2 * W) := by
      nlinarith
    calc 6 * ((aggregationReduction G A proofs size 1).bits + 1 + 512) *
          (4 * Split.saltBlocks G + (2 ^ 23 + 2) *
            (2 * (reductionTime G c time proofs size - c * seedEvaluations G) / c))
        ≤ 6 * (A.bits + E + 952) * ((2 ^ 23 + 2) * (2 * W)) := by gcongr
      _ = 12 * (2 ^ 23 + 2) * (A.bits + E + 952) * W := by ring
  have hX := halvesTerm_le hW1 hWork hn hk hp1 (by omega)
  have h2 := hchallenge 2 _ _ (batchingOnRecords G) (by norm_num) (fun h ↦ by cases h) hBatching
  have h3 := hchallenge 3 _ _ (membershipOnRecords G) (by norm_num) (fun h ↦ by cases h)
    hMembership
  refine (uniformProbability_le_four _ _ _ _ _ fun salt h ↦
    event_wins G hG A hp hs salt h).trans ?_
  refine (add_le_add (add_le_add (add_le_add h0 h1) h2) h3).trans ?_
  have hW1' : (1 : ℝ≥0∞) ≤ W := by exact_mod_cast hW1
  exact bounds_sum_le hW1' le_rfl errors_le hX

/-! ## The rounding -/

/-- **The exact bound in the work**: at a work of at most `2^100` and at most `2^64 - 512` bits,
the exact bound is at most `(2^12 + 1) · work · 2^-138`. -/
theorem exact_le_work {W S : ℕ} (hW : W ≤ 2 ^ 100) (hS : S + 512 ≤ 2 ^ 64) :
    4 * (W : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 320 * birthday W + 2 ^ 48 * storedData S W ≤
      (2 ^ 12 + 1) * (W : ℝ≥0∞) * 2⁻¹ ^ 138 := by
  have key : 4 * W * 2 ^ 128 + 4 * W * 2 ^ 79 + 640 * (W * W) + 2 ^ 48 * 25 * ((S + 512) * W) ≤
      (2 ^ 12 + 1) * W * 2 ^ 118 := by
    have h1 : W * W ≤ 2 ^ 100 * W := Nat.mul_le_mul_right _ hW
    have h2 : (S + 512) * W ≤ 2 ^ 64 * W := Nat.mul_le_mul_right _ hS
    calc 4 * W * 2 ^ 128 + 4 * W * 2 ^ 79 + 640 * (W * W) + 2 ^ 48 * 25 * ((S + 512) * W)
        ≤ 4 * W * 2 ^ 128 + 4 * W * 2 ^ 79 + 640 * (2 ^ 100 * W) +
            2 ^ 48 * 25 * (2 ^ 64 * W) := by
          gcongr
      _ ≤ (2 ^ 12 + 1) * W * 2 ^ 118 := by ring_nf; omega
  have h508 : (2 : ℝ≥0∞)⁻¹ ^ 508 ≤ 2⁻¹ ^ 256 :=
    pow_le_pow_right_of_le_one' (by norm_num) (by norm_num)
  unfold birthday storedData
  rw [two_inv_pow_eq_mul 128 128, two_inv_pow_eq_mul 177 79, two_inv_pow_eq_mul 138 118]
  simp only [show 128 + 128 = 256 from rfl]
  calc 4 * (W : ℝ≥0∞) * (2 ^ 128 * 2⁻¹ ^ 256 + 2 ^ 79 * 2⁻¹ ^ 256) +
        320 * ((W : ℝ≥0∞) ^ 2 * (2⁻¹ ^ 256 + 2⁻¹ ^ 508)) +
        2 ^ 48 * (25 * ((S : ℝ≥0∞) + 512) * W * 2⁻¹ ^ 256)
      ≤ 4 * (W : ℝ≥0∞) * (2 ^ 128 * 2⁻¹ ^ 256 + 2 ^ 79 * 2⁻¹ ^ 256) +
        320 * ((W : ℝ≥0∞) ^ 2 * (2⁻¹ ^ 256 + 2⁻¹ ^ 256)) +
        2 ^ 48 * (25 * ((S : ℝ≥0∞) + 512) * W * 2⁻¹ ^ 256) := by gcongr
    _ = (4 * W * 2 ^ 128 + 4 * W * 2 ^ 79 + 640 * (W * W) + 2 ^ 48 * 25 * ((S + 512) * W)) *
        (2 : ℝ≥0∞)⁻¹ ^ 256 := by ring
    _ ≤ ((2 ^ 12 + 1) * W * 2 ^ 118) * 2⁻¹ ^ 256 := by gcongr; exact_mod_cast key
    _ = (2 ^ 12 + 1) * (W : ℝ≥0∞) * (2 ^ 118 * 2⁻¹ ^ 256) := by ring

/-- **The work's floors**: `(c + 1) · c · work ≤ (c + 18) · time + (c + 1) · X +
c (c + 1) · Y` for the reduction's time `F + X + c · Y` with `(c + 1) · F ≤ (c + 18) · time`. -/
theorem work_floors (G : SaltedGuest) (c time proofs size : ℕ) :
    (c + 1) * c * aggregationWorkFor G c time proofs size ≤
      (c + 18) * time + (c + 1) * (extractionTime proofs size + 17) +
        c * (c + 1) * (recordsBound proofs size + seedEvaluations G +
          preparationCallsBound size) := by
  set T := reductionTime G c time proofs size
  set F := (c + 18) * time / (c + 1)
  set X := extractionTime proofs size + 17
  set Y := recordsBound proofs size + seedEvaluations G + preparationCallsBound size
  have hT : T = F + X + c * Y := by
    simp only [T, F, X, Y, reductionTime]
    ring
  have hF : (c + 1) * F ≤ (c + 18) * time := Nat.mul_div_le _ _
  have hq : c * (T / c) ≤ T := Nat.mul_div_le _ _
  unfold aggregationWorkFor
  calc (c + 1) * c * (T / c) = (c + 1) * (c * (T / c)) := by ring
    _ ≤ (c + 1) * T := Nat.mul_le_mul_left _ hq
    _ = (c + 1) * F + (c + 1) * X + c * (c + 1) * Y := by rw [hT]; ring
    _ ≤ (c + 18) * time + (c + 1) * X + c * (c + 1) * Y := by gcongr

/-- **The work within the line, by coefficients**: where the extraction time and the reduction's
`17` steps are at most `eP · proofs + eS · size`, `q` times the records' bound, the seed's
evaluations and the preparation's calls at most `rP · proofs + rS · size`, and the coefficients
satisfy the three inequalities below, the work is within
`(2^13 / (2^12 + 1)) · ((time + a · proofs + b · size) / c + d · proofs + e · size)`. The
inequalities are those of the adversary's time, of the terms in `proofs` and of the terms in
`size`; a change of the extractor's prices changes `eP` and `eS`, and with them `a` and `b`, and a
change of the evaluations or the calls changes `rP` and `rS`, and with them `d` and `e`. -/
theorem work_mul_le_of (G : SaltedGuest) {c time proofs size eP eS q rP rS a b d e : ℕ}
    (hX : extractionTime proofs size + 17 ≤ eP * proofs + eS * size)
    (hY : q * (recordsBound proofs size + seedEvaluations G + preparationCallsBound size) ≤
      rP * proofs + rS * size)
    (hq : 0 < q)
    (hTime : (2 ^ 12 + 1) * (c + 18) ≤ 2 ^ 13 * (c + 1))
    (hProofs : (2 ^ 12 + 1) * (q * eP + c * rP) ≤ 2 ^ 13 * q * (a + c * d))
    (hSize : (2 ^ 12 + 1) * (q * eS + c * rS) ≤ 2 ^ 13 * q * (b + c * e)) :
    (2 ^ 12 + 1) * c * aggregationWorkFor G c time proofs size ≤
      2 ^ 13 * (time + a * proofs + b * size + c * (d * proofs + e * size)) := by
  have hf := work_floors G c time proofs size
  have hpos : 0 < q * (c + 1) := Nat.mul_pos hq (by positivity)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc q * (c + 1) * ((2 ^ 12 + 1) * c * aggregationWorkFor G c time proofs size)
      = (2 ^ 12 + 1) * (q * ((c + 1) * c * aggregationWorkFor G c time proofs size)) := by
        ring
    _ ≤ (2 ^ 12 + 1) * (q * ((c + 18) * time +
          (c + 1) * (extractionTime proofs size + 17) + c * (c + 1) *
            (recordsBound proofs size + seedEvaluations G + preparationCallsBound size))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hf)
    _ = (2 ^ 12 + 1) * (q * (c + 18) * time +
          (c + 1) * (q * (extractionTime proofs size + 17)) + c * (c + 1) *
            (q * (recordsBound proofs size + seedEvaluations G + preparationCallsBound size))) := by
        ring
    _ ≤ (2 ^ 12 + 1) * (q * (c + 18) * time +
          (c + 1) * (q * (eP * proofs + eS * size)) + c * (c + 1) * (rP * proofs + rS * size)) := by
        refine Nat.mul_le_mul_left _ ?_
        exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ hX)) _) (Nat.mul_le_mul_left _ hY)
    _ = q * ((2 ^ 12 + 1) * (c + 18)) * time +
          (c + 1) * proofs * ((2 ^ 12 + 1) * (q * eP + c * rP)) +
          (c + 1) * size * ((2 ^ 12 + 1) * (q * eS + c * rS)) := by ring
    _ ≤ q * (2 ^ 13 * (c + 1)) * time +
          (c + 1) * proofs * (2 ^ 13 * q * (a + c * d)) +
          (c + 1) * size * (2 ^ 13 * q * (b + c * e)) := by
        refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
        · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hTime)
        · exact Nat.mul_le_mul_left _ hProofs
        · exact Nat.mul_le_mul_left _ hSize
    _ = q * (c + 1) *
          (2 ^ 13 * (time + a * proofs + b * size + c * (d * proofs + e * size))) := by ring

/-- **A unit of the size** at an output of size at most `2^100`, an index of at most `101`
levels: at most `5158`. -/
theorem sizeUnitPrice_le {size : ℕ} (h : size ≤ 2 ^ 100) :
    sizeUnitPrice (indexLevels size) ≤ 5158 := by
  have hD : indexLevels size ≤ 101 := by
    unfold indexLevels
    have h1 : size + 2 < 2 ^ 101 := by omega
    have h2 : Nat.log2 (size + 2) < 101 := (Nat.log2_lt (by omega)).mpr h1
    omega
  unfold sizeUnitPrice
  omega

/-- **The work within the line**, at `32 ≤ c`, `1 ≤ proofs`, an output of size at most `2^100` and
at most `2^21` evaluations of the seed: `(2^12 + 1) · c · work ≤
2^13 · (time + 2^51 · proofs + 2^12 · size + c · (2^25 · proofs + 2 · size))`. -/
theorem aggregationWork_mul_le (G : SaltedGuest) {c time proofs size : ℕ} (hc : 32 ≤ c)
    (hp1 : 1 ≤ proofs) (hs : size ≤ 2 ^ 100) (hSeed : seedEvaluations G ≤ 2 ^ 21) :
    (2 ^ 12 + 1) * c * aggregationWorkFor G c time proofs size ≤
      2 ^ 13 * (time + 2 ^ 51 * proofs + 2 ^ 12 * size + c * (2 ^ 25 * proofs + 2 * size)) := by
  have hu := Nat.mul_le_mul_right size (sizeUnitPrice_le hs)
  refine le_of_le_of_eq (work_mul_le_of G (eP := 2 ^ 52 - 2 ^ 47 + 17) (eS := 5158) (q := 12)
    (rP := 12 * (10 * 2 ^ 22 + 2 ^ 22)) (rS := 37) (a := 2 ^ 51) (b := 2 ^ 12) (d := 2 ^ 25)
    (e := 2) ?_ ?_ (by norm_num) ?_ ?_ ?_) (by ring)
  · unfold extractionTime decoderBound
    generalize sizeUnitPrice (indexLevels size) * size = U at hu ⊢
    omega
  · unfold recordsBound preparationCallsBound
    omega
  · nlinarith
  · ring_nf
    omega
  · nlinarith

/-- **The work's range** under the end statement's range hypotheses. -/
theorem aggregationWork_le (G : SaltedGuest) {c time proofs size : ℕ} (hc : 32 ≤ c)
    (hp1 : 1 ≤ proofs) (hSeed : seedEvaluations G ≤ 2 ^ 21)
    (hWork : (time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size ≤
      2 ^ 88) :
    aggregationWorkFor G c time proofs size ≤ 2 ^ 94 := by
  have hs : size ≤ 2 ^ 100 := by
    have := Nat.zero_le ((time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c)
    omega
  have h := aggregationWork_mul_le G (time := time) (size := size) hc hp1 hs hSeed
  generalize hq : (time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c = q at hWork
  have hV : time + 2 ^ 51 * proofs + 2 ^ 12 * size < c * (2 ^ 88 + 1) := by
    have := Nat.lt_mul_div_succ (time + 2 ^ 51 * proofs + 2 ^ 12 * size) (by omega : 0 < c)
    calc time + 2 ^ 51 * proofs + 2 ^ 12 * size
        < c * (q + 1) := hq ▸ this
      _ ≤ c * (2 ^ 88 + 1) := Nat.mul_le_mul_left _ (show q + 1 ≤ 2 ^ 88 + 1 by omega)
  have hY : c * (2 ^ 25 * proofs + 2 * size) ≤ c * 2 ^ 88 :=
    Nat.mul_le_mul_left _ (show 2 ^ 25 * proofs + 2 * size ≤ 2 ^ 88 by omega)
  have h2 : (2 ^ 12 + 1) * c * aggregationWorkFor G c time proofs size ≤ c * 2 ^ 104 := by
    nlinarith
  have h3 : c * ((2 ^ 12 + 1) * aggregationWorkFor G c time proofs size) ≤ c * 2 ^ 104 := by
    rw [← Nat.mul_assoc, Nat.mul_comm c]; exact h2
  have h4 := Nat.le_of_mul_le_mul_left h3 (by omega)
  omega

/-- **The exact bound within the one line**, at `32 ≤ c`, `1 ≤ proofs`, at most `2^21` evaluations
of the seed, the work's range and at most `2^64 - 512` bits. -/
theorem exact_le_line (G : SaltedGuest) {c time proofs size S : ℕ} (hc : 32 ≤ c)
    (hp1 : 1 ≤ proofs) (hSeed : seedEvaluations G ≤ 2 ^ 21)
    (hWork : (time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size ≤
      2 ^ 88) (hS : S + 512 ≤ 2 ^ 64) :
    4 * (aggregationWorkFor G c time proofs size : ℝ≥0∞) * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        320 * birthday (aggregationWorkFor G c time proofs size) +
        2 ^ 48 * storedData S (aggregationWorkFor G c time proofs size) ≤
      (((time : ℝ≥0∞) + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size) *
        2⁻¹ ^ 125 := by
  set W := aggregationWorkFor G c time proofs size
  have hW := aggregationWork_le G hc hp1 hSeed hWork
  have hs : size ≤ 2 ^ 100 := by
    have := Nat.zero_le ((time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c)
    omega
  have hmul := aggregationWork_mul_le G (time := time) (size := size) hc hp1 hs hSeed
  refine (exact_le_work (hW.trans (by norm_num)) hS).trans ?_
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have hct : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top c
  have hdiv : (c : ℝ≥0∞) * (((time : ℝ≥0∞) + 2 ^ 51 * proofs + 2 ^ 12 * size) / c) =
      (time : ℝ≥0∞) + 2 ^ 51 * proofs + 2 ^ 12 * size := ENNReal.mul_div_cancel hc0 hct
  have hmul' : (c : ℝ≥0∞) * ((2 ^ 12 + 1) * W) ≤
      (c : ℝ≥0∞) * (2 ^ 13 * ((((time : ℝ≥0∞) + 2 ^ 51 * proofs + 2 ^ 12 * size) / c +
        (2 ^ 25 * proofs + 2 * size)))) := by
    calc (c : ℝ≥0∞) * ((2 ^ 12 + 1) * W) = (((2 ^ 12 + 1) * c * W : ℕ) : ℝ≥0∞) := by
          push_cast; ring
      _ ≤ ((2 ^ 13 * (time + 2 ^ 51 * proofs + 2 ^ 12 * size +
            c * (2 ^ 25 * proofs + 2 * size)) : ℕ) : ℝ≥0∞) := by exact_mod_cast hmul
      _ = 2 ^ 13 * ((c : ℝ≥0∞) * (((time : ℝ≥0∞) + 2 ^ 51 * proofs + 2 ^ 12 * size) / c) +
            c * (2 ^ 25 * proofs + 2 * size)) := by rw [hdiv]; push_cast; ring
      _ = _ := by ring
  have hle := (ENNReal.mul_le_mul_iff_right hc0 hct).mp hmul'
  calc (2 ^ 12 + 1) * (W : ℝ≥0∞) * 2⁻¹ ^ 138
      ≤ 2 ^ 13 * ((((time : ℝ≥0∞) + 2 ^ 51 * proofs + 2 ^ 12 * size) / c +
          (2 ^ 25 * proofs + 2 * size))) * 2⁻¹ ^ 138 := by gcongr
    _ = (((time : ℝ≥0∞) + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size) *
          (2 ^ 13 * 2⁻¹ ^ (125 + 13)) := by ring
    _ = _ := by rw [← two_inv_pow_eq_mul 125 13]

/-! ## The figures -/

/-- **The work at the figures**: at `c = 2^12` and `time = 2^12 · 2^60`, with at most `1300`
proofs, a size of at most `2^50` and at most `2^21` evaluations of the seed,
`(2^12 + 1) · work ≤ 2^73`. -/
theorem figures_work_le (G : SaltedGuest) (hSeed : seedEvaluations G ≤ 2 ^ 21) {proofs size : ℕ}
    (hp : proofs ≤ 1300) (hs : size ≤ 2 ^ 50) :
    (2 ^ 12 + 1) * aggregationWorkFor G (2 ^ 12) (2 ^ 12 * 2 ^ 60) proofs size ≤ 2 ^ 73 := by
  have hu := Nat.mul_le_mul (sizeUnitPrice_le (hs.trans (by norm_num))) hs
  have hE : extractionTime proofs size ≤ 4362862139015168 * 1300 + 5158 * 2 ^ 50 := by
    have hd : (decoderBound + 2 ^ 51 - 2 ^ 47 : ℕ) = 4362862139015168 := by
      unfold decoderBound; norm_num
    have := Nat.mul_le_mul_left 4362862139015168 hp
    unfold extractionTime
    rw [hd]
    omega
  have hR : recordsBound proofs size ≤ 10 * 2 ^ 22 * 1300 + 3 * 2 ^ 50 + 12 := by
    have := Nat.mul_le_mul_left (10 * 2 ^ 22) hp
    unfold recordsBound
    omega
  have hP : preparationCallsBound size ≤ 2 ^ 50 / 12 + 7 := by
    unfold preparationCallsBound
    have := Nat.div_le_div_right (c := 12) hs
    omega
  have hT : reductionTime G (2 ^ 12) (2 ^ 12 * 2 ^ 60) proofs size ≤ 4767660100000000000000 := by
    have ht : (2 ^ 12 + 18) * (2 ^ 12 * 2 ^ 60) / (2 ^ 12 + 1) = 4741961364541303492591 := by
      norm_num
    unfold reductionTime
    rw [ht]
    norm_num at hE hR hP hSeed ⊢
    omega
  unfold aggregationWorkFor
  have := Nat.div_le_div_right (c := 2 ^ 12) hT
  norm_num at this ⊢
  omega

/-- **The exact bound at the figures**: at `c = 2^12` and `time = 2^12 · 2^60`, with at most
`1300` proofs, a size of at most `2^50`, at most `2^21` evaluations of the seed and at most
`2^64 - 512` bits, the exact bound is at most `2^-65`. -/
theorem exact_le_figures (G : SaltedGuest) (hSeed : seedEvaluations G ≤ 2 ^ 21) {proofs size S : ℕ}
    (hp : proofs ≤ 1300) (hs : size ≤ 2 ^ 50) (hS : S + 512 ≤ 2 ^ 64) :
    4 * (aggregationWorkFor G (2 ^ 12) (2 ^ 12 * 2 ^ 60) proofs size : ℝ≥0∞) *
        (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        320 * birthday (aggregationWorkFor G (2 ^ 12) (2 ^ 12 * 2 ^ 60) proofs size) +
        2 ^ 48 * storedData S (aggregationWorkFor G (2 ^ 12) (2 ^ 12 * 2 ^ 60) proofs size) ≤
      2⁻¹ ^ 65 := by
  have h := figures_work_le G hSeed hp hs
  set W := aggregationWorkFor G (2 ^ 12) (2 ^ 12 * 2 ^ 60) proofs size
  refine (exact_le_work (by omega) hS).trans ?_
  have h' : (2 ^ 12 + 1) * (W : ℝ≥0∞) ≤ 2 ^ 73 := by exact_mod_cast h
  calc (2 ^ 12 + 1) * (W : ℝ≥0∞) * 2⁻¹ ^ 138 ≤ 2 ^ 73 * 2⁻¹ ^ 138 := by gcongr
    _ = 2⁻¹ ^ 65 := by rw [two_inv_pow_eq_mul 65 73]

/-- **The event is empty at no proofs**: an accepted root has a positive node count. -/
theorem event_empty_of_zero (G : SaltedGuest) (A : OracleProgram) (c time size : ℕ) :
    Pr[salt | ∃ output ∈ A.outputFor G c keccakF salt time,
        RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        output.nodeCount ≤ 0 ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output] = 0 := by
  refine le_antisymm ((uniformProbability_mono (Q := fun _ ↦ False) fun salt h ↦ ?_).trans
    (le_of_eq ?_)) bot_le
  · obtain ⟨output, -, hacc, -, hc, -⟩ := h
    have := hacc.1
    omega
  · unfold uniformProbability
    simp

end Recursion.Bounded

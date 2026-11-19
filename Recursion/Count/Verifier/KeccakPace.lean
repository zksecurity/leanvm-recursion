/-
  Recursion.Count.Verifier.KeccakPace

  The counted Keccak reduction and ring switching pay for their computation.
-/

module

public import Recursion.Count.Verifier.Keccak
public import Recursion.Count.Verifier.PhasesPace

/-!
# The Keccak reduction, paced

A claim of the reduction has sixteen instance weights, at most `1600` position weights and a point
of at most `33` coordinates (`KClaimOK`); every layer keeps it so. An opening of `q_keccak` needs
a lead of at most `2^35 + 13` steps (the slot weights at a point of `33` coordinates), paid by
the events before it.
-/

namespace Recursion.CV

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Recursion.Counted Recursion.CProgram

@[expose] public section

theorem rmfeEmbed_length : rmfeEmbed.length = 16 := by decide +kernel

theorem keccakInstanceWeights_length (s : E) : (keccakInstanceWeights s).length = 16 := by
  simp only [keccakInstanceWeights, List.length_map, rmfeEmbed_length]

theorem keccakLinearTranspose_length (w : List E) : (keccakLinearTranspose w).length = 1600 := by
  simp [keccakLinearTranspose]

/-- **A claim of the reduction's shape.** -/
def KClaimOK (claim : KeccakClaim) : Prop :=
  claim.mu.length ≤ 16 ∧ claim.weights.length ≤ 1600 ∧ claim.point.length ≤ 33

theorem eqKPrice_le {n : ℕ} (h : n ≤ 33) : eqKPrice n ≤ 3 * 2 ^ 33 + 34 := by
  unfold eqKPrice
  have : 2 ^ n ≤ 2 ^ 33 := Nat.pow_le_pow_right (by omega) h
  omega

theorem pays_keccakPackRoundsC : ∀ (point : List E) (value scale : E),
    Pays 6 0 (keccakPackRoundsC point value scale) fun r ↦ r.2.2.length = point.length
  | [], _, _ => (Pays.ret (Q := fun r : E × E × List E ↦ r.2.2.length = 0) rfl).weaken
      (Nat.zero_le _) le_rfl fun _ h ↦ h
  | r :: rs, value, scale => by
    intro c
    rw [keccakPackRoundsC]
    simp only [bind_eq]
    refine Paced.bind ((pays_sumcheckRoundPolyC (count := 3) (by omega) value (some r)).at_
      (by omega)) fun m d ⟨_, hd⟩ ↦ ?_
    cexec
    intro ch
    refine ⟨by parith, Paced.bind ((pays_keccakPackRoundsC rs _ _).at_ (by parith))
      fun t d' ⟨ht, hd'⟩ ↦ ?_⟩
    obtain ⟨v, sc, pt⟩ := t
    cexec
    exact ⟨by simpa using ht, by parith⟩

/-- **A layer** of the reduction. -/
theorem pays_verifyKeccakLayerC (logSteps step : ℕ) {claim : KeccakClaim} (hc : KClaimOK claim) :
    Pays 0 0 (verifyKeccakLayerC logSteps step claim) KClaimOK := by
  obtain ⟨hmu, hw, hpt⟩ := hc
  have hT : layerTestPrice logSteps claim ≤ 3 * 2 ^ 33 + 20000 := by
    unfold layerTestPrice
    have := eqKPrice_le (n := claim.point.length - (logSteps - 4)) (by omega)
    omega
  have hmuP : muPrice = 13200 := rfl
  intro c
  rw [verifyKeccakLayerC]
  simp only [bind_eq]
  refine Paced.bind ((Pays.readScalars_pos (n := productBits) (by decide)).at_ (Nat.zero_le _))
    fun product d ⟨_, hd⟩ ↦ ?_
  cexec
  refine ⟨by parith, fun _ ↦ ?_⟩
  intro s
  refine ⟨by parith, Paced.bind ((pays_keccakPackRoundsC _ _ _).at_ (by parith))
    fun r d1 ⟨hr, hd1⟩ ↦ ?_⟩
  obtain ⟨value, scale, point⟩ := r
  simp only at hr
  cexec
  refine ⟨by parith, Paced.bind ((pays_sumcheckC (count := 4) (by omega) _ _).at_ (by parith))
    fun r2 d2 ⟨hr2, hd2⟩ ↦ ?_⟩
  obtain ⟨lp, value'⟩ := r2
  simp only [List.length_replicate] at hr2
  cexec
  refine Paced.bind ((Pays.readScalars_pos (n := 3) (by omega)).at_ (Nat.zero_le _))
    fun t d3 ⟨_, hd3⟩ ↦ ?_
  have hB : layerBitPrice lp ≤ 20000 := by
    unfold layerBitPrice eqKPrice; rw [hr2]; norm_num [keccakLocalBits]
  have hO : layerOutPrice lp ≤ 2 ^ 24 := by
    unfold layerOutPrice; rw [hr2]; norm_num [keccakLocalBits]
  cexec
  refine ⟨by parith, fun _ beta ↦ ⟨by parith, ⟨?_, ?_, ?_⟩, by parith⟩⟩
  · simp only [keccakInstanceWeights_length]; omega
  · simp only [keccakLinearTranspose_length]; omega
  · simp only [hr]; omega

theorem pays_keccakLayersC (logSteps : ℕ) : ∀ (steps : List ℕ) (claim : KeccakClaim),
    KClaimOK claim → Pays 0 0 (keccakLayersC logSteps steps claim) KClaimOK
  | [], _, hc => Pays.ret hc
  | d :: ds, claim, hc => by
    rw [keccakLayersC]
    exact Pays.bind0 (D₁ := 0) (D₂ := 0) (pays_verifyKeccakLayerC logSteps d hc)
      fun c' hc' ↦ pays_keccakLayersC logSteps ds c' hc'

/-- **An opening of `q_keccak`**, its lead the slot weights'. -/
theorem pays_keccakOpenC (logSteps : ℕ) {claim : KeccakClaim} (hc : KClaimOK claim) (first : ℕ)
    {count : ℕ} (hcount : count ≤ 2) (value : E) :
    Pays (2 ^ 35 + 13) 0 (keccakOpenC logSteps claim first count value)
      fun r ↦ r.1.length = 6 := by
  obtain ⟨hmu, hw, hpt⟩ := hc
  intro c
  rw [keccakOpenC]
  cexec
  refine ⟨by omega, Paced.bind ((pays_sumcheckC (count := 3) (by omega) _ _).at_ (by omega))
    fun r d ⟨hr, hd⟩ ↦ ?_⟩
  obtain ⟨slot, v⟩ := r
  dsimp only at hr ⊢
  simp only [List.length_replicate, qkeccakSlotBits_eq] at hr
  have hO : openPrice logSteps claim count slot ≤ 2 ^ 35 := by
    unfold openPrice
    have := eqKPrice_le (n := claim.point.length - (logSteps - 4)) (by omega)
    have : (count + 1) * 1600 * 80 ≤ 3 * 1600 * 80 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) le_rfl
    rw [hr]
    omega
  cexec
  exact ⟨by omega, hr, by omega⟩

end
end Recursion.CV

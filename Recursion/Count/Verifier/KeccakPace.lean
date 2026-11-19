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
  have hO : keccakOpenPrice logSteps claim count slot ≤ 2 ^ 35 := by
    unfold keccakOpenPrice
    have := eqKPrice_le (n := claim.point.length - (logSteps - 4)) (by omega)
    have : (count + 1) * 1600 * 80 ≤ 3 * 1600 * 80 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) le_rfl
    rw [hr]
    omega
  cexec
  exact ⟨by omega, hr, by omega⟩

theorem foldl_eqKernel_length : ∀ (pt acc : List E),
    (pt.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) acc).length =
      acc.length * 2 ^ pt.length
  | [], acc => by simp
  | r :: pt, acc => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_eqKernel_length pt, List.length_append, List.length_map, List.length_map, pow_succ]
    ring

theorem eqKernel_length (pt : List E) : (eqKernel pt).length = 2 ^ pt.length := by
  simp only [eqKernel, foldl_eqKernel_length, List.length_singleton, one_mul]

theorem keccakFirstClaim_ok {inst segment lanePoint output : List E} (committed : E)
    (hi : inst.length ≤ 36) (hs : segment.length = 1) :
    KClaimOK (keccakFirstClaim inst segment lanePoint output committed) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [keccakFirstClaim, eqKernel_length, List.length_take]
    exact (Nat.pow_le_pow_right (by omega) (Nat.min_le_left 4 _)).trans (by norm_num)
  · simp [keccakFirstClaim, keccakBits]
  · simp only [keccakFirstClaim, List.length_append, List.length_drop]; omega

/-- **The Keccak reduction** on an instance of at most `36` coordinates and at most `25` lanes. -/
theorem pays_verifyKeccakC (logSteps : ℕ) {inst output : List E} (hi : inst.length ≤ 36)
    (ho : output.length ≤ 25) :
    Pays 0 0 (verifyKeccakC logSteps inst output) fun r ↦ r.1.length ≤ 1 ∧
      (∀ c ∈ r.1, c.point.length ≤ 46) ∧ r.2.1.length ≤ 43 ∧ r.2.2.length = 64 := by
  intro c
  rw [verifyKeccakC]
  simp only [bind_eq]
  refine Paced.bind ((Pays.sampleChallenges_pos (n := keccakSegmentBits) (by decide)).at_
    (Nat.zero_le _)) fun seg d ⟨hseg, hd⟩ ↦ ?_
  refine Paced.bind ((Pays.sampleChallenges_pos (n := keccakLaneBits) (by decide)).at_
    (Nat.zero_le _)) fun lp d0 ⟨hlp, hd0⟩ ↦ ?_
  have hs1 : seg.length = 1 := by rw [hseg]; decide
  have hl5 : lp.length = 5 := by rw [hlp]; decide
  have hF : firstPrice inst seg lp output ≤ 300000 := by
    unfold firstPrice eqKPrice; rw [hs1, hl5]; omega
  simp only [show 1 < keccakSegments from by decide, ite_true]
  cexec
  intro committed
  have hok := keccakFirstClaim_ok (lanePoint := lp) (output := output) committed hi hs1
  refine ⟨by parith, Paced.bind (((pays_keccakLayersC logSteps _ _ hok).frame (2 ^ 35 + 20)).at_
    (by parith)) fun claim d1 ⟨hcl, hd1⟩ ↦ ?_⟩
  refine Paced.bind ((pays_keccakOpenC logSteps hok 1 (count := keccakSegments - 1) (by decide)
    committed).at_ (by parith)) fun r d2 ⟨hr, hd2⟩ ↦ ?_
  obtain ⟨slot, weights, value⟩ := r
  simp only at hr
  cexec
  intro word
  refine ⟨by parith, fun _ ↦ ⟨by parith, by parith, ?_⟩⟩
  refine Paced.bind (((pays_sumcheckC (count := 3) (by omega) claim.value
    (List.replicate 4 none)).frame (2 ^ 35 + 13)).at_ (by parith)) fun r3 d3 ⟨hr3, hd3⟩ ↦ ?_
  obtain ⟨low, value3⟩ := r3
  simp only [List.length_replicate] at hr3
  refine Paced.bind ((pays_keccakOpenC logSteps hcl 0 (count := keccakSegments) (by decide)
    value3).at_ (by parith)) fun r4 d4 ⟨hr4, hd4⟩ ↦ ?_
  obtain ⟨slot4, weights4, value4⟩ := r4
  simp only at hr4
  refine Paced.bind ((Pays.readScalars_pos (n := kBits) (by decide)).at_ (Nat.zero_le _))
    fun slices d5 ⟨hsl, hd5⟩ ↦ ?_
  obtain ⟨hmu, hw, hpt⟩ := hcl
  have hk : kBits = 64 := rfl
  cexec
  refine ⟨by parith, fun _ ↦ ⟨by parith, ⟨by simp, ?_, ?_, hsl.trans hk⟩, by parith⟩⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · simp only [List.length_append, List.length_take]; omega

theorem headD_point_le {l : List ColumnClaim} {B : ℕ} (h : ∀ c ∈ l, c.point.length ≤ B) :
    (l.headD default).point.length ≤ B := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons c l => exact h c List.mem_cons_self

/-- **The Keccak phase** on at most `548` claims of at most `36` coordinates. -/
theorem pays_keccakPhaseClaimsC (layout : Layout) {claims : List ColumnClaim}
    (hl : claims.length ≤ 548) (hp : ∀ c ∈ claims, c.point.length ≤ 36) :
    Pays 100000 0 (keccakPhaseClaimsC layout claims) fun r ↦ r.1.length ≤ 549 ∧
      (∀ c ∈ r.1, c.point.length ≤ 46) ∧ r.2.1.length ≤ 43 ∧ r.2.2.length = 64 := by
  have hlanes : ∀ c ∈ claims.filter (fun c ↦ c.column ∈ keccakOutputColumns),
      c.point.length ≤ 36 := fun c hc ↦ hp c (List.mem_of_mem_filter hc)
  have hhead := headD_point_le hlanes
  have hll : (claims.filter fun c ↦ c.column ∈ keccakOutputColumns).length ≤ 548 :=
    (List.length_filter_le _ _).trans hl
  have hreq : (claims.filter fun c ↦ c.column ∈ keccakOutputColumns).length *
      (((claims.filter fun c ↦ c.column ∈ keccakOutputColumns).headD default).point.length + 30) ≤
        548 * 66 := Nat.mul_le_mul hll (by omega)
  have hrest : (claims.filter fun c ↦ c.column ∉ keccakOutputColumns).length ≤ 548 :=
    (List.length_filter_le _ _).trans hl
  intro c
  rw [keccakPhaseClaimsC]
  cexec
  refine ⟨by omega, by omega, fun hP ↦ ⟨by omega, ?_⟩⟩
  have h25 :
      ((claims.filter fun c ↦ c.column ∈ keccakOutputColumns).map (·.value)).length ≤ 25 := by
    rw [List.length_map, ← List.length_map (f := ColumnClaim.column), hP.1]; decide
  refine Paced.bind (((pays_verifyKeccakC _ (hhead) h25).frame 600).at_ (by omega))
    fun r d ⟨hr, hd⟩ ↦ ?_
  obtain ⟨outs, pt, sl⟩ := r
  obtain ⟨ho1, hop, hpt, hsl⟩ := hr
  cexec
  refine ⟨by omega, ⟨?_, ?_, hpt, hsl⟩, by omega⟩
  · simp only [List.length_append]
    exact Nat.add_le_add ((List.length_filter_le _ _).trans hl) ho1
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hp x (List.mem_of_mem_filter hx)).trans (by omega)
    · exact hop x hx

/-- **Ring switching** on at most `64` slices. -/
theorem pays_ringSwitchDC {sv : List E} (hs : sv.length ≤ 64) :
    Pays 0 0 (ringSwitchDC sv) fun r ↦ r.2.length = 64 := by
  intro c
  rw [ringSwitchDC]
  simp only [bind_eq]
  refine Paced.bind ((Pays.sampleChallenges_pos (n := ringMapShifts.length) (by decide)).at_
    (Nat.zero_le _)) fun ch d ⟨_, hd⟩ ↦ ?_
  have hR : ringPrice sv ≤ 2 ^ 20 := by unfold ringPrice; omega
  cexec
  exact ⟨by parith, by simp [ringCoefficients, kBits], by parith⟩

end
end Recursion.CV
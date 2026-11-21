/-
  Recursion.Decoder.Bridge

  leanVM's novel basis, points and planned transforms against CompPoly's coset transform: the two
  agree, so CompPoly's theorems on the coset `s + U_m` give the planned transforms with any twiddles
  of that coset.
-/

module

public import RecursionStatement.ErasureDecoder
public import CompPoly.Fields.Binary.AdditiveNTT.Coset

/-!
# The bridge between leanVM's novel basis and CompPoly's coset transform

CompPoly's coset transform (`AdditiveNTT.Coset`) is stated for a basis `β : ℕ → F`, the points
`point β m = Σ_{bit r of m} β_r`, the subspace polynomials `vanishing β i`, their normalizations
`normalized β i`, the novel basis `novel β l k` and the butterfly networks `network`, `inetwork` on
functions `ℕ → V`. At leanVM's basis `basis r = x_{2^r}` of `K` over `F₂`:

* `point_basis`: `point basis m = x_m` for `m < 2^64`, so the two orders of the points agree;
* `vanishing_basis`, `normalized_basis`, `novel_basis`: `W_i`, `Ŵ_i` and `X_k` are leanVM's
  `subspacePoly`, `normSubspacePoly` and `novelBasis` (for `i ≤ 64`, and `k < 2^l`, `l ≤ 64`);
* `independent_basis`: the basis is independent below `64`.

**The planned transforms.** A stage of leanVM's planned transforms (`fwdStageFast`, `invStageFast`)
is CompPoly's `stage`, `istage` on the array read as a function (`fwdStageWith_getD`,
`invStageWith_getD`), and the transforms by a plan (`planFwd`, `planInv`) are the networks
(`planFwd_getD`, `planInv_getD`). A plan whose twiddles are those of the coset `s + U_m`
(`TwiddlesAt`: stage `i`, block `w`, `Ŵ_i(s + x_{w·2^(i+1)})`) therefore evaluates on the coset and
inverts there (CompPoly's `network_ntt`, `inetwork_ntt`, `network_inetwork`):

* `planFwd_eval`: entry `p < 2^m` of `planFwd P c` is `Σ_{j<2^m} c_j·X_j(s + x_p)`;
* `planInv_eval`: if `y_p = Σ_{j<2^m} c_j·X_j(s + x_p)` for `p < 2^m`, then `planInv P y` is `c`;
* `planFwd_planInv`: `Σ_{j<2^m} (planInv P y)_j·X_j(s + x_p) = y_p` for `p < 2^m`.

leanVM's plan `mkPlan m` has the twiddles of `U_m` (`twiddlesAt_mkPlan`), and `cosetPlan κ s` those of
`s + U_κ` (`twiddlesAt_cosetPlan`).
-/

namespace Recursion.Decoder

open LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Words LeanVM.Extraction.Subspace
open LeanVM.Extraction.NovelProofs LeanVM.Extraction.Fast.FFT
open AdditiveNTT.Coset (point normalized novel novelEval ntt Independent stage istage
  network inetwork twiddle butterfly ibutterfly)
open Finset

@[expose] public section

/-! ## The basis and the points -/

theorem getD_ofFn' {α : Type} {n p : ℕ} (f : Fin n → α) (hp : p < n) (d : α) :
    (Array.ofFn f).getD p d = f ⟨p, hp⟩ := by
  simp [Array.getD, hp]

/-- leanVM's basis of `K` over `F₂`: `β_r = x_{2^r}`. -/
def basis (r : ℕ) : K := K.ofBits (2 ^ r)

theorem two_pow_le_two_pow_64 {i : ℕ} (hi : i ≤ 64) : 2 ^ i ≤ 2 ^ 64 :=
  Nat.pow_le_pow_right (by norm_num) hi

/-- **The points agree**: `point basis m = x_m`. -/
theorem point_basis {m : ℕ} (hm : m < 2 ^ 64) : point basis m = K.ofBits m := by
  rw [AdditiveNTT.Coset.point_eq_sum basis hm, ofBits_eq_sum hm]
  rfl

theorem vanishing_basis {i : ℕ} (hi : i ≤ 64) (x : K) :
    AdditiveNTT.Coset.vanishing basis i x = subspacePoly i x := by
  unfold AdditiveNTT.Coset.vanishing subspacePoly
  refine prod_congr rfl fun m hm ↦ ?_
  rw [point_basis (lt_of_lt_of_le (mem_range.1 hm) (two_pow_le_two_pow_64 hi)), CharTwo.sub_eq_add]

theorem normalized_basis {i : ℕ} (hi : i ≤ 64) (x : K) :
    normalized basis i x = normSubspacePoly i x := by
  rw [normalized, vanishing_basis hi, vanishing_basis hi, normSubspacePoly, div_eq_mul_inv]
  rfl

/-- **The novel bases agree**: `novel basis l k = X_k` for `k < 2^l`, `l ≤ 64`. -/
theorem novel_basis {l k : ℕ} (hl : l ≤ 64) (hk : k < 2 ^ l) (x : K) :
    novel basis l k x = novelBasis k x := by
  unfold novel novelBasis
  calc ∏ j ∈ range l, (if k.testBit j then normalized basis j x else 1)
      = ∏ j ∈ range l, (if k.testBit j then normSubspacePoly j x else 1) :=
        prod_congr rfl fun j hj ↦ by
          rw [normalized_basis (by have := mem_range.1 hj; omega)]
    _ = ∏ j ∈ range 64, (if k.testBit j then normSubspacePoly j x else 1) := by
        refine prod_subset (range_subset_range.2 hl) fun j _ hj ↦ ?_
        have hlj : l ≤ j := by simpa using hj
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) hlj))]
        rfl

theorem independent_basis : Independent basis 64 := by
  intro i hi m hm
  have hm64 : m < 2 ^ 64 := lt_trans hm (Nat.pow_lt_pow_right (by norm_num) hi)
  have hi64 : 2 ^ i < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hi
  rw [point_basis hm64, basis]
  intro h
  exact absurd (ofBits_injOn (show m < 2 ^ 64 from hm64) (show 2 ^ i < 2 ^ 64 from hi64) h)
    (Nat.ne_of_lt hm)

/-- The value of the coset transform at the bits' order of the points. -/
theorem ntt_basis {l : ℕ} (hl : l ≤ 64) (s : K) (d : ℕ → K) {p : ℕ} (hp : p < 2 ^ 64) :
    ntt basis l s d p = ∑ j ∈ range (2 ^ l), d j * novelBasis j (s + K.ofBits p) := by
  rw [ntt, novelEval, point_basis hp]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [novel_basis hl (mem_range.1 hj), smul_eq_mul, mul_comm]

/-! ## The stages -/

/-- Bit `i` of `p` is clear exactly when `p` is in the lower half of its block of `2^(i+1)`. -/
theorem testBit_eq_false_iff {p i : ℕ} : p.testBit i = false ↔ p % 2 ^ (i + 1) < 2 ^ i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_pow_succ]
  have h1 := Nat.mod_lt p (Nat.two_pow_pos i)
  rcases Nat.mod_two_eq_zero_or_one (p / 2 ^ i) with h | h
  · simp only [h, zero_ne_one, decide_false, mul_zero, add_zero, h1]
  · simp only [h, decide_true, mul_one, Bool.true_eq_false, false_iff, not_lt]
    omega

/-- **A forward stage is CompPoly's `stage`** on the array read as a function. -/
theorem fwdStageWith_getD (m i : ℕ) (tw b : Array K) {p : ℕ} (hp : p < 2 ^ m) :
    (fwdStageWith m i tw b).getD p 0 =
      stage (fun w ↦ tw.getD w 0) i (fun q ↦ b.getD q 0) p := by
  rw [fwdStageWith, NovelProofs.getD_ofFn _ hp]
  simp only [stage, butterfly, smul_eq_mul]
  by_cases h : p.testBit i
  · have hc : ¬ p % 2 ^ (i + 1) < 2 ^ i := by
      rw [← testBit_eq_false_iff, h]
      simp
    simp only [h, ↓reduceIte, hc]
    ring
  · have hc : p % 2 ^ (i + 1) < 2 ^ i := testBit_eq_false_iff.1 (by simpa using h)
    simp only [h, Bool.false_eq_true, ↓reduceIte, hc]

/-- **An inverse stage is CompPoly's `istage`** on the array read as a function. -/
theorem invStageWith_getD (m i : ℕ) (tw b : Array K) {p : ℕ} (hp : p < 2 ^ m) :
    (invStageWith m i tw b).getD p 0 =
      istage (fun w ↦ tw.getD w 0) i (fun q ↦ b.getD q 0) p := by
  rw [invStageWith, NovelProofs.getD_ofFn _ hp]
  simp only [istage, ibutterfly, smul_eq_mul]
  by_cases h : p.testBit i
  · have hc : ¬ p % 2 ^ (i + 1) < 2 ^ i := by
      rw [← testBit_eq_false_iff, h]
      simp
    simp only [h, ↓reduceIte, hc]
  · have hc : p % 2 ^ (i + 1) < 2 ^ i := testBit_eq_false_iff.1 (by simpa using h)
    simp only [h, Bool.false_eq_true, ↓reduceIte, hc]

/-! ## The transforms by a plan are the networks -/

theorem pow_sub_mul_pow {m l : ℕ} (hl : l ≤ m) : 2 ^ (m - l) * 2 ^ l = 2 ^ m := by
  rw [← pow_add, Nat.sub_add_cancel hl]

/-- The forward stages `l − 1, …, 0` over `2^m` are the forward network of `l` stages. -/
theorem foldr_fwd_network (m : ℕ) (tw : ℕ → Array K) :
    ∀ l ≤ m, ∀ (b : Array K) {p : ℕ}, p < 2 ^ m →
      ((List.range l).foldr (fun i b ↦ fwdStageFast m i (tw i) b) b).getD p 0 =
        network (fun i w ↦ (tw i).getD w 0) l (fun q ↦ b.getD q 0) p := by
  intro l
  induction l with
  | zero => intro _ b p _; rfl
  | succ l ih =>
    intro hl b p hp
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil,
      ih (by omega) _ hp, AdditiveNTT.Coset.network]
    refine AdditiveNTT.Coset.network_congr (c := 2 ^ (m - l)) (fun _ _ _ _ ↦ rfl)
      (fun q hq ↦ ?_) (by rw [pow_sub_mul_pow (by omega)]; exact hp)
    rw [fwdStageFast_eq, fwdStageWith_getD m l _ _ (by rwa [pow_sub_mul_pow (by omega)] at hq)]

/-- The inverse stages `0, …, l − 1` over `2^m` are the inverse network of `l` stages. -/
theorem foldl_inv_inetwork (m : ℕ) (tw : ℕ → Array K) :
    ∀ l ≤ m, ∀ (b : Array K) {p : ℕ}, p < 2 ^ m →
      ((List.range l).foldl (fun b i ↦ invStageFast m i (tw i) b) b).getD p 0 =
        inetwork (fun i w ↦ (tw i).getD w 0) l (fun q ↦ b.getD q 0) p := by
  intro l
  induction l with
  | zero => intro _ b p _; rfl
  | succ l ih =>
    intro hl b p hp
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, invStageFast_eq,
      invStageWith_getD m l _ _ hp, AdditiveNTT.Coset.inetwork]
    refine AdditiveNTT.Coset.istage_congr (c := 2 ^ (m - (l + 1))) (fun _ _ ↦ rfl)
      (fun q hq ↦ ih (by omega) b (by rwa [pow_sub_mul_pow (by omega)] at hq))
      (by rw [pow_sub_mul_pow (by omega)]; exact hp)

/-- The twiddles of stage `i` of a plan, as a function of the block. -/
def planTw (P : FFTPlan) (i w : ℕ) : K := (P.twiddles.getD i #[]).getD w 0

/-- **The forward transform by a plan is the forward network** with the plan's twiddles. -/
theorem planFwd_getD (P : FFTPlan) (c : Array K) {p : ℕ} (hp : p < 2 ^ P.log) :
    (planFwd P c).getD p 0 = network (planTw P) P.log (fun q ↦ c.getD q 0) p := by
  rw [planFwd, foldr_fwd_network P.log (fun i ↦ P.twiddles.getD i #[]) P.log le_rfl _ hp]
  refine AdditiveNTT.Coset.network_congr (c := 1) (fun _ _ _ _ ↦ rfl) (fun q hq ↦ ?_)
    (by rwa [one_mul])
  rw [one_mul] at hq
  rw [NovelProofs.getD_ofFn _ hq]

/-- **The inverse transform by a plan is the inverse network** with the plan's twiddles. -/
theorem planInv_getD (P : FFTPlan) (y : Array K) {p : ℕ} (hp : p < 2 ^ P.log) :
    (planInv P y).getD p 0 = inetwork (planTw P) P.log (fun q ↦ y.getD q 0) p :=
  foldl_inv_inetwork P.log (fun i ↦ P.twiddles.getD i #[]) P.log le_rfl _ hp

theorem size_foldl_inv (m : ℕ) (tw : ℕ → Array K) (b : Array K) (hb : b.size = 2 ^ m) :
    ∀ l, ((List.range l).foldl (fun b i ↦ invStageFast m i (tw i) b) b).size = 2 ^ m := by
  intro l
  induction l with
  | zero => exact hb
  | succ l ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, invStageFast,
      Array.size_ofFn]

theorem size_planInv (P : FFTPlan) {y : Array K} (hy : y.size = 2 ^ P.log) :
    (planInv P y).size = 2 ^ P.log :=
  size_foldl_inv P.log _ y hy P.log

/-! ## Plans with the twiddles of a coset -/

/-- **A plan has the twiddles of the coset `s + U_m`**, `m` its size: stage `i`, block `w` holds
`Ŵ_i(s + x_{w·2^(i+1)})`. -/
def TwiddlesAt (P : FFTPlan) (s : K) : Prop :=
  ∀ i < P.log, ∀ w < 2 ^ (P.log - 1 - i),
    planTw P i w = normSubspacePoly i (s + K.ofBits (w * 2 ^ (i + 1)))

theorem planTw_twiddle {P : FFTPlan} {s : K} (hlog : P.log ≤ 64) (hP : TwiddlesAt P s) :
    ∀ i < P.log, ∀ w < 1 * 2 ^ (P.log - 1 - i), planTw P i w = twiddle basis s i w := by
  intro i hi w hw
  rw [one_mul] at hw
  have hlt : w * 2 ^ (i + 1) < 2 ^ 64 := by
    calc w * 2 ^ (i + 1) < 2 ^ (P.log - 1 - i) * 2 ^ (i + 1) :=
          Nat.mul_lt_mul_of_pos_right hw (Nat.two_pow_pos _)
      _ = 2 ^ P.log := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ 64 := two_pow_le_two_pow_64 hlog
  rw [hP i hi w hw, twiddle, point_basis hlt, normalized_basis (by omega)]

/-- **The forward transform by a plan of the coset `s + U_m`** evaluates on the coset. -/
theorem planFwd_eval {P : FFTPlan} {s : K} (hlog : P.log ≤ 64) (hP : TwiddlesAt P s)
    (c : Array K) {p : ℕ} (hp : p < 2 ^ P.log) :
    (planFwd P c).getD p 0 =
      ∑ j ∈ range (2 ^ P.log), c.getD j 0 * novelBasis j (s + K.ofBits p) := by
  rw [planFwd_getD P c hp,
    AdditiveNTT.Coset.network_congr (c := 1) (planTw_twiddle hlog hP) (fun _ _ ↦ rfl)
      (by rwa [one_mul]),
    AdditiveNTT.Coset.network_ntt basis independent_basis hlog s _ hp,
    ntt_basis hlog s _ (lt_of_lt_of_le hp (two_pow_le_two_pow_64 hlog))]

/-- **The inverse transform by a plan of the coset `s + U_m`** recovers the coefficients from the
values on the coset. -/
theorem planInv_eval {P : FFTPlan} {s : K} (hlog : P.log ≤ 64) (hP : TwiddlesAt P s)
    (c : ℕ → K) (y : Array K)
    (hy : ∀ p < 2 ^ P.log, y.getD p 0 = ∑ j ∈ range (2 ^ P.log), c j * novelBasis j (s + K.ofBits p))
    {j : ℕ} (hj : j < 2 ^ P.log) : (planInv P y).getD j 0 = c j := by
  rw [planInv_getD P y hj,
    AdditiveNTT.Coset.inetwork_congr (c := 1) (planTw_twiddle hlog hP) (fun _ _ ↦ rfl)
      (by rwa [one_mul])]
  refine AdditiveNTT.Coset.inetwork_ntt basis independent_basis hlog s c _ (fun p hp ↦ ?_) hj
  rw [hy p hp, ntt_basis hlog s c (lt_of_lt_of_le hp (two_pow_le_two_pow_64 hlog))]

/-- **Forward after inverse** on the coset: the coefficients `planInv P y` take the values `y`. -/
theorem planFwd_planInv {P : FFTPlan} {s : K} (hlog : P.log ≤ 64) (hP : TwiddlesAt P s)
    (y : Array K) {p : ℕ} (hp : p < 2 ^ P.log) :
    ∑ j ∈ range (2 ^ P.log), (planInv P y).getD j 0 * novelBasis j (s + K.ofBits p) =
      y.getD p 0 := by
  have hτ := planTw_twiddle hlog hP
  rw [← ntt_basis hlog s _ (lt_of_lt_of_le hp (two_pow_le_two_pow_64 hlog)),
    ← AdditiveNTT.Coset.network_ntt basis independent_basis hlog s _ hp]
  have hinv : ∀ q < 1 * 2 ^ P.log, (planInv P y).getD q 0 =
      inetwork (twiddle basis s) P.log (fun q ↦ y.getD q 0) q := by
    intro q hq
    rw [one_mul] at hq
    rw [planInv_getD P y hq]
    exact AdditiveNTT.Coset.inetwork_congr (c := 1) hτ (fun _ _ ↦ rfl) (by rwa [one_mul])
  rw [AdditiveNTT.Coset.network_congr (c := 1) (fun _ _ _ _ ↦ rfl) hinv (by rwa [one_mul]),
    AdditiveNTT.Coset.network_inetwork]

/-- leanVM's plan of size `2^m` has the twiddles of `U_m`. -/
theorem twiddlesAt_mkPlan {m : ℕ} (hm : m ≤ 64) : TwiddlesAt (mkPlan m) 0 := by
  intro i hi w hw
  rw [mkPlan_log] at hi hw
  rw [planTw, mkPlan_twiddles hm hi, novelTwiddles_getD (by rwa [Nat.sub_sub, Nat.add_comm 1] at hw),
    zero_add, Nat.mul_comm]

theorem log_cosetPlan (κ : ℕ) (s : K) : (cosetPlan κ s).log = κ := mkPlan_log κ

/-- `cosetPlan κ s` has the twiddles of `s + U_κ`. -/
theorem twiddlesAt_cosetPlan {κ : ℕ} (hκ : κ ≤ 64) (s : K) : TwiddlesAt (cosetPlan κ s) s := by
  intro i hi w hw
  rw [log_cosetPlan] at hi hw
  have hw' : w < 2 ^ (κ - (i + 1)) := by rwa [Nat.sub_sub, Nat.add_comm 1] at hw
  have h0 := twiddlesAt_mkPlan hκ i (by rwa [mkPlan_log]) w (by rwa [mkPlan_log])
  rw [zero_add] at h0
  simp only [planTw, cosetPlan] at h0 ⊢
  rw [getD_ofFn' _ hi, NovelProofs.getD_ofFn _ hw']
  simp only
  rw [h0, normSubspacePoly_add, add_comm]

end
end Recursion.Decoder

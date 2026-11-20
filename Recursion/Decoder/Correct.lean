/-
  Recursion.Decoder.Correct

  The erasure decoder is correct: on values that a polynomial of degree below `2^κ` takes at `2^κ`
  distinct present columns, it returns the polynomial's novel-basis coefficients; on a word that
  agrees with a codeword at the present columns, the codeword's message.
-/

module

public import Recursion.Decoder.Bridge
public import LeanVM.Protocol.Whir.Sound.Candidates
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The erasure decoder is correct

With `n = 2^(κ+R)`, `x_v = K.ofBits v`, `T` the present columns (`Columns`: distinct, below `n`,
`2^κ` of them) and `f = Σ_{j<2^κ} c_j·X_j` with `f(x_v) = y_v` on `T`:

* **The scatter** (`getD_scatter`): the vector `A` of `decodeLimb` is `y_v·wt_v` on `T` and `0`
  elsewhere.
* **The product with the locator** (`smul_h_eq`): the polynomial `h = Σ_{i<n} h_i·X_i` of the inverse
  transform of `A` on `D` satisfies `c_D·h = f·Z`, both sides of degree below `n` and equal on `D`:
  on `T` because `Z(x_v)·Z_T'(x_v) = c_D` (`locPoly_mul_derivAt`, the product over `w ≠ v` of
  `x_v + x_w = x_{v ⊕ w}` being the product over `u ≠ 0` of `x_u`), off `T` because `Z` vanishes.
* **The fold** (`sum_fold`): on `x_n + U_κ`, `Σ_{i<n} h_i·X_i = Σ_{j<2^κ} e_j·X_j` with
  `e_j = Σ_m θ_m·h_{j+2^κ·m}`.
* **The division** (`coset_value`): on `x_n + x_j`, `V_D` is `V = V_D(x_n) ≠ 0` (`W_{κ+R}` is
  additive and vanishes on `D`) and `Z·Z_T = V_D`, so `f = h·(c_D·Z_T / V)` there.
* **`decodeLimb_eq`**: the inverse transform over the coset returns `c`; for any locator meeting
  `LocatorSpec`, which `locator κ R T` does (`locatorSpec_locator`).

Over `E`, limb by limb: `decode_eq`, and on codewords `erasureDecode_enc`, the decoder's correctness
in the terms of leanVM's `enc`.
-/

namespace Recursion.Decoder

open LeanVM LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Words LeanVM.Extraction.Subspace
open LeanVM.Extraction.NovelProofs LeanVM.Extraction.Fast.FFT LeanVM.Protocol.Whir
open LeanVM.Protocol.Whir.Sound
open Polynomial Finset

@[expose] public section

/-! ## Lists and arrays -/

theorem prod_map_range (m : ℕ) (f : ℕ → K) : ((List.range m).map f).prod = ∏ i ∈ range m, f i := by
  rw [← List.prod_toFinset _ (List.nodup_range), List.toFinset_range]

theorem sum_map_range (m : ℕ) (f : ℕ → K) : ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]

theorem getD_setIfInBounds (A : Array K) {i : ℕ} (hi : i < A.size) (a : K) (v : ℕ) :
    (A.setIfInBounds i a).getD v 0 = if v = i then a else A.getD v 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : v = i
  · subst h
    simp [hi]
  · simp [Ne.symm h, h]

/-- **The scatter** of the weighted values on the present columns. -/
theorem getD_scatter (y wt : ℕ → K) (N : ℕ) : ∀ (T : List ℕ), T.Nodup → (∀ v ∈ T, v < N) →
    ∀ (A : Array K), A.size = N → ∀ v,
      ((T.map fun v ↦ (v, wt v)).foldl (fun A p ↦ A.setIfInBounds p.1 (y p.1 * p.2)) A).getD v 0 =
        if v ∈ T then y v * wt v else A.getD v 0
  | [], _, _, A, _, _ => by simp
  | a :: T, hT, hlt, A, hA, v => by
    rw [List.map_cons, List.foldl_cons]
    have ha : a < A.size := hA ▸ hlt a List.mem_cons_self
    rw [getD_scatter y wt N T (List.nodup_cons.1 hT).2
      (fun w hw ↦ hlt w (List.mem_cons_of_mem _ hw)) _ (by simp [hA]) v,
      getD_setIfInBounds A ha]
    by_cases hv : v = a
    · subst hv
      simp [(List.nodup_cons.1 hT).1]
    · simp [hv]

/-! ## The present columns and the polynomials -/

/-- **The present columns**: distinct, below `n = 2^(κ+R)`, and `2^κ` of them. -/
structure Columns (κ R : ℕ) (T : List ℕ) : Prop where
  nodup : T.Nodup
  length : T.length = 2 ^ κ
  lt : ∀ v ∈ T, v < 2 ^ (κ + R)

/-- The polynomial `Σ_{j<N} c_j·X_j`. -/
noncomputable def msgPolyK (N : ℕ) (c : ℕ → K) : K[X] := ∑ j ∈ range N, C (c j) * novel j

theorem eval_msgPolyK (N : ℕ) (c : ℕ → K) (x : K) :
    (msgPolyK N c).eval x = ∑ j ∈ range N, c j * novelBasis j x := by
  simp only [msgPolyK, eval_finsetSum, eval_mul, eval_C, eval_novel]
  rfl

theorem degree_msgPolyK {N : ℕ} (hN : N ≤ 2 ^ 64) (c : ℕ → K) : (msgPolyK N c).degree < N := by
  rw [← mem_degreeLT, msgPolyK]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  have hj := mem_range.1 hj
  rw [mem_degreeLT, degree_eq_natDegree (novel_ne_zero _), natDegree_novel (by omega)]
  exact_mod_cast hj

/-- `Z_S = ∏_{v ∈ S} (X + x_v)`. -/
noncomputable def locPoly (S : Finset ℕ) : K[X] := ∏ v ∈ S, (X + C (K.ofBits v))

theorem eval_locPoly (S : Finset ℕ) (a : K) : (locPoly S).eval a = ∏ v ∈ S, (a + K.ofBits v) := by
  simp [locPoly, eval_prod]

theorem natDegree_locPoly (S : Finset ℕ) : (locPoly S).natDegree = S.card := by
  rw [locPoly, natDegree_prod_of_monic _ _ fun v _ ↦ monic_X_add_C _]
  simp

theorem locPoly_ne_zero (S : Finset ℕ) : locPoly S ≠ 0 :=
  (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _).ne_zero

theorem locAt_eq {T : List ℕ} (hT : T.Nodup) (a : K) :
    locAt T a = ∏ v ∈ T.toFinset, (a + K.ofBits v) := by
  rw [locAt, List.prod_toFinset _ hT]

theorem derivAt_eq {T : List ℕ} (hT : T.Nodup) (v : ℕ) :
    derivAt T v = ∏ w ∈ T.toFinset.erase v, (K.ofBits v + K.ofBits w) := by
  have hs : (T.filter (· ≠ v)).toFinset = T.toFinset.erase v := by
    ext w
    simp [and_comm]
  rw [derivAt, ← hs, List.prod_toFinset _ (hT.filter _)]

/-! ## The product identities -/

theorem lt_two_pow_64 {m v : ℕ} (hm : m ≤ 64) (hv : v < 2 ^ m) : v < 2 ^ 64 :=
  lt_of_lt_of_le hv (two_pow_le_two_pow_64 hm)

theorem xor_cancel (v u : ℕ) : v ^^^ (v ^^^ u) = u := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem eq_of_xor_eq_zero {v u : ℕ} (h : v ^^^ u = 0) : v = u := by
  rw [← xor_cancel v u, h, Nat.xor_zero]

/-- `∏_{u < 2^m, u ≠ v} (x_v + x_u) = ∏_{0 < u < 2^m} x_u`: `x_v + x_u = x_{v ⊕ u}`. -/
theorem prod_erase_add {m v : ℕ} (hv : v < 2 ^ m) :
    ∏ u ∈ (range (2 ^ m)).erase v, (K.ofBits v + K.ofBits u) =
      ∏ u ∈ (range (2 ^ m)).erase 0, K.ofBits u := by
  refine prod_nbij' (fun u ↦ v ^^^ u) (fun u ↦ v ^^^ u) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    (fun u _ ↦ xor_cancel v u) (fun u _ ↦ xor_cancel v u)
    (fun u _ ↦ (Words.ofBits_xor v u).symm)
  · rw [mem_erase, mem_range] at hu ⊢
    refine ⟨fun h ↦ hu.1 ?_, Nat.xor_lt_two_pow hv hu.2⟩
    exact (eq_of_xor_eq_zero h).symm
  · rw [mem_erase, mem_range] at hu ⊢
    refine ⟨fun h ↦ hu.1 ?_, Nat.xor_lt_two_pow hv hu.2⟩
    rw [← xor_cancel v u, h, Nat.xor_self]

theorem domainDeriv_eq (m : ℕ) :
    domainDeriv (2 ^ m) = ∏ u ∈ (range (2 ^ m)).erase 0, K.ofBits u := by
  rw [domainDeriv, prod_map_range]
  have he : (range (2 ^ m)).erase 0 = Ico 1 (2 ^ m) := by
    ext u
    simp only [mem_erase, mem_range, mem_Ico]
    omega
  rw [he, prod_Ico_eq_prod_range]
  refine prod_congr rfl fun u _ ↦ ?_
  rw [Nat.add_comm]

/-- **`Z(x_v)·Z_T'(x_v) = c_D`** for a present column `v`, `Z` the locator of the absent ones. -/
theorem locPoly_mul_derivAt {κ R : ℕ} {T : List ℕ} (hT : Columns κ R T) {v : ℕ} (hv : v ∈ T) :
    (locPoly (range (2 ^ (κ + R)) \ T.toFinset)).eval (K.ofBits v) * derivAt T v =
      domainDeriv (2 ^ (κ + R)) := by
  have hsub : T.toFinset.erase v ⊆ (range (2 ^ (κ + R))).erase v := fun w hw ↦ by
    rw [mem_erase] at hw ⊢
    exact ⟨hw.1, mem_range.2 (hT.lt w (List.mem_toFinset.1 hw.2))⟩
  have hsd : (range (2 ^ (κ + R))).erase v \ T.toFinset.erase v =
      range (2 ^ (κ + R)) \ T.toFinset := by
    ext w
    simp only [mem_sdiff, mem_erase, mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨⟨hne, hlt⟩, hnot⟩
      exact ⟨hlt, fun hw ↦ hnot ⟨hne, hw⟩⟩
    · rintro ⟨hlt, hnT⟩
      exact ⟨⟨fun hwv ↦ hnT (hwv ▸ hv), hlt⟩, fun h ↦ hnT h.2⟩
  rw [eval_locPoly, derivAt_eq hT.nodup, ← hsd, prod_sdiff hsub,
    prod_erase_add (hT.lt v hv), domainDeriv_eq]

/-- `W_m(x_n + x_j) = W_m(x_n)` for `j < 2^m`: `W_m` is additive and vanishes on `U_m`. -/
theorem subspacePoly_add_lt {m j : ℕ} (hj : j < 2 ^ m) (a : K) :
    subspacePoly m (a + K.ofBits j) = subspacePoly m a := by
  have h0 : subspacePoly m (K.ofBits j) = 0 :=
    prod_eq_zero (mem_range.2 hj) (CharTwo.add_self_eq_zero (K.ofBits j))
  rw [subspacePoly_add, h0, add_zero]

/-- `Z·Z_T = V_D` at every point. -/
theorem locPoly_mul_locAt {κ R : ℕ} {T : List ℕ} (hT : Columns κ R T) (a : K) :
    (locPoly (range (2 ^ (κ + R)) \ T.toFinset)).eval a * locAt T a = subspacePoly (κ + R) a := by
  have hsub : T.toFinset ⊆ range (2 ^ (κ + R)) := fun w hw ↦
    mem_range.2 (hT.lt w (List.mem_toFinset.1 hw))
  rw [eval_locPoly, locAt_eq hT.nodup, prod_sdiff hsub]
  rfl

/-! ## The fold on the coset -/

theorem sum_range_mul (a b : ℕ) (f : ℕ → K) :
    ∑ i ∈ range (a * b), f i = ∑ m ∈ range b, ∑ j ∈ range a, f (j + a * m) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_comm]

/-- **The fold**: on `x_n + U_κ`, `Σ_{i<n} h_i·X_i = Σ_{j<2^κ} (Σ_m θ_m·h_{j+2^κ·m})·X_j`. -/
theorem sum_fold (κ R : ℕ) (h : ℕ → K) (a : K) {j : ℕ} (hj : j < 2 ^ κ) :
    ∑ i ∈ range (2 ^ (κ + R)), h i * novelBasis i (a + K.ofBits j) =
      ∑ j' ∈ range (2 ^ κ), (∑ m ∈ range (2 ^ R), novelBasis (2 ^ κ * m) a * h (j' + 2 ^ κ * m)) *
        novelBasis j' (a + K.ofBits j) := by
  rw [pow_add, sum_range_mul, sum_comm]
  refine sum_congr rfl fun j' hj' ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [show j' + 2 ^ κ * m = 2 ^ κ * m + j' by ring,
    novelBasis_mul_two_pow_add (mem_range.1 hj'), novelBasis_mul_two_pow_add_ofBits hj]
  ring

/-! ## The decoder on one limb -/

/-- **What the decoder needs of a locator** of the present columns `T`: the plans of `D` and of the
coset `x_n + U_κ`, the `θ_m`, the weights `1 / Z_T'(x_v)` and the values `c_D·Z_T / V` on the
coset. -/
structure LocatorSpec (κ R : ℕ) (T : List ℕ) (loc : Locator) : Prop where
  logD : loc.planD.log = κ + R
  twD : TwiddlesAt loc.planD 0
  logC : loc.planC.log = κ
  twC : TwiddlesAt loc.planC (K.ofBits (2 ^ (κ + R)))
  theta : ∀ m < 2 ^ R, loc.theta.getD m 0 = novelBasis (2 ^ κ * m) (K.ofBits (2 ^ (κ + R)))
  weights : ∃ wt : ℕ → K, loc.weights = T.map (fun v ↦ (v, wt v)) ∧
    ∀ v ∈ T, wt v * derivAt T v = 1
  coset : ∀ j < 2 ^ κ, loc.coset.getD j 0 =
    domainDeriv (2 ^ (κ + R)) * (subspacePoly (κ + R) (K.ofBits (2 ^ (κ + R))))⁻¹ *
      locAt T (K.ofBits (2 ^ (κ + R) + j))

variable {κ R : ℕ} {T : List ℕ} {loc : Locator}

/-- **The product with the locator**: `c_D·h = f·Z` for the coefficients `h` of the inverse transform
of the scattered values. -/
theorem smul_h_eq (hκR : κ + R < 64) (hT : Columns κ R T) (hloc : LocatorSpec κ R T loc)
    (c : ℕ → K) (y : ℕ → K)
    (hy : ∀ v ∈ T, y v = ∑ j ∈ range (2 ^ κ), c j * novelBasis j (K.ofBits v)) (wt : ℕ → K)
    (hwt : ∀ v ∈ T, wt v * derivAt T v = 1) (A : Array K)
    (hA : ∀ v < 2 ^ (κ + R), A.getD v 0 = if v ∈ T then y v * wt v else 0) :
    C (domainDeriv (2 ^ (κ + R))) * msgPolyK (2 ^ (κ + R)) (fun i ↦ (planInv loc.planD A).getD i 0) =
      msgPolyK (2 ^ κ) c * locPoly (range (2 ^ (κ + R)) \ T.toFinset) := by
  have hn : κ + R ≤ 64 := by omega
  have hinj : Set.InjOn K.ofBits (range (2 ^ (κ + R)) : Set ℕ) := fun a ha b hb hab ↦
    Words.ofBits_injOn (show a < 2 ^ 64 from lt_two_pow_64 hn (by simpa using ha))
      (show b < 2 ^ 64 from lt_two_pow_64 hn (by simpa using hb)) hab
  refine eq_of_degrees_lt_of_eval_index_eq _ hinj ?_ ?_ fun w hw ↦ ?_
  · rw [card_range]
    rw [← smul_eq_C_mul]
    exact lt_of_le_of_lt (degree_smul_le _ _) (degree_msgPolyK (two_pow_le_two_pow_64 hn) _)
  · rw [card_range]
    by_cases hf : msgPolyK (2 ^ κ) c = 0
    · rw [hf, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_mul, degree_eq_natDegree hf, degree_eq_natDegree (locPoly_ne_zero _),
        natDegree_locPoly, card_sdiff_of_subset (fun w hw ↦ mem_range.2 (hT.lt w
          (List.mem_toFinset.1 hw))), card_range, List.toFinset_card_of_nodup hT.nodup, hT.length]
      have hdeg := degree_msgPolyK (N := 2 ^ κ) (two_pow_le_two_pow_64 (by omega)) c
      rw [degree_eq_natDegree hf] at hdeg
      have hd : (msgPolyK (2 ^ κ) c).natDegree < 2 ^ κ := by exact_mod_cast hdeg
      have hk : 2 ^ κ ≤ 2 ^ (κ + R) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [← Nat.cast_add]
      exact_mod_cast (by omega : (msgPolyK (2 ^ κ) c).natDegree + (2 ^ (κ + R) - 2 ^ κ) < 2 ^ (κ + R))
  · have hw' := mem_range.1 hw
    have hlog : loc.planD.log ≤ 64 := by rw [hloc.logD]; exact hn
    have hev := planFwd_planInv hlog hloc.twD A (p := w) (by rwa [hloc.logD])
    rw [zero_add, hloc.logD] at hev
    rw [eval_mul, eval_C, eval_msgPolyK, hev, hA w hw', eval_mul, eval_msgPolyK]
    by_cases hwT : w ∈ T
    · have hz := locPoly_mul_derivAt hT hwT
      simp only [hwT, ↓reduceIte]
      rw [← hy w hwT, ← hz]
      calc (locPoly (range (2 ^ (κ + R)) \ T.toFinset)).eval (K.ofBits w) * derivAt T w *
            (y w * wt w)
          = y w * (locPoly (range (2 ^ (κ + R)) \ T.toFinset)).eval (K.ofBits w) *
            (wt w * derivAt T w) := by ring
        _ = _ := by rw [hwt w hwT, mul_one]
    · have hz : (locPoly (range (2 ^ (κ + R)) \ T.toFinset)).eval (K.ofBits w) = 0 := by
        rw [eval_locPoly]
        exact prod_eq_zero (mem_sdiff.2 ⟨hw, by simpa using hwT⟩) (CharTwo.add_self_eq_zero _)
      simp only [hwT, ↓reduceIte]
      rw [hz, mul_zero, mul_zero]

/-- **The decoder on one limb is correct**: on values that `Σ_{j<2^κ} c_j·X_j` takes at the present
columns, it returns `c`. -/
theorem decodeLimb_eq (hκR : κ + R < 64) (hT : Columns κ R T) (hloc : LocatorSpec κ R T loc)
    (c : ℕ → K) (y : ℕ → K)
    (hy : ∀ v ∈ T, y v = ∑ j ∈ range (2 ^ κ), c j * novelBasis j (K.ofBits v))
    {j : ℕ} (hj : j < 2 ^ κ) : (decodeLimb κ R loc y).getD j 0 = c j := by
  obtain ⟨wt, hweights, hwt⟩ := hloc.weights
  have hn : κ + R ≤ 64 := by omega
  set xn := K.ofBits (2 ^ (κ + R)) with hxn
  set A := loc.weights.foldl (fun A p ↦ A.setIfInBounds p.1 (y p.1 * p.2))
    (Array.replicate (2 ^ (κ + R)) 0) with hAdef
  have hA : ∀ v < 2 ^ (κ + R), A.getD v 0 = if v ∈ T then y v * wt v else 0 := by
    intro v hv
    rw [hAdef, hweights, getD_scatter y wt _ T hT.nodup hT.lt _ (by simp) v]
    split_ifs
    · rfl
    · simp [Array.getD, hv]
  set h := planInv loc.planD A with hhdef
  have hH := smul_h_eq hκR hT hloc c y hy wt hwt A hA
  set e := Array.ofFn fun j : Fin (2 ^ κ) ↦
    ((List.range (2 ^ R)).map fun m ↦ loc.theta.getD m 0 * h.getD (j.val + 2 ^ κ * m) 0).sum
    with hedef
  set g := planFwd loc.planC e with hgdef
  have hlogC : loc.planC.log ≤ 64 := by rw [hloc.logC]; omega
  have hV : subspacePoly (κ + R) xn ≠ 0 := subspacePoly_basis_ne_zero hκR
  -- the values of `g · coset` on the coset are those of `f`
  have hval : ∀ p < 2 ^ κ, g.getD p 0 * loc.coset.getD p 0 =
      ∑ j' ∈ range (2 ^ κ), c j' * novelBasis j' (xn + K.ofBits p) := by
    intro p hp
    have hpn : p < 2 ^ (κ + R) := lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hz : K.ofBits (2 ^ (κ + R) + p) = xn + K.ofBits p := Words.ofBits_two_pow_add hpn
    have hg : g.getD p 0 = ∑ i ∈ range (2 ^ (κ + R)), h.getD i 0 * novelBasis i (xn + K.ofBits p) := by
      rw [hgdef, planFwd_eval hlogC hloc.twC e (by rwa [hloc.logC]), hloc.logC, sum_fold κ R _ xn hp]
      refine sum_congr rfl fun j' hj' ↦ ?_
      rw [hedef, NovelProofs.getD_ofFn _ (mem_range.1 hj'), sum_map_range]
      refine congrArg (· * _) (sum_congr rfl fun m hm ↦ ?_)
      rw [hloc.theta m (mem_range.1 hm)]
    have hev := congrArg (eval (xn + K.ofBits p)) hH
    rw [eval_mul, eval_C, eval_msgPolyK, eval_mul, eval_msgPolyK] at hev
    have hZ := locPoly_mul_locAt hT (xn + K.ofBits p)
    rw [subspacePoly_add_lt hpn] at hZ
    rw [hg, hloc.coset p hp, hz]
    calc (∑ i ∈ range (2 ^ (κ + R)), h.getD i 0 * novelBasis i (xn + K.ofBits p)) *
          (domainDeriv (2 ^ (κ + R)) * (subspacePoly (κ + R) xn)⁻¹ * locAt T (xn + K.ofBits p))
        = domainDeriv (2 ^ (κ + R)) *
            (∑ i ∈ range (2 ^ (κ + R)), h.getD i 0 * novelBasis i (xn + K.ofBits p)) *
            locAt T (xn + K.ofBits p) * (subspacePoly (κ + R) xn)⁻¹ := by ring
      _ = (∑ j' ∈ range (2 ^ κ), c j' * novelBasis j' (xn + K.ofBits p)) *
            ((locPoly (range (2 ^ (κ + R)) \ T.toFinset)).eval (xn + K.ofBits p) *
              locAt T (xn + K.ofBits p)) * (subspacePoly (κ + R) xn)⁻¹ := by rw [hev]; ring
      _ = _ := by rw [hZ, mul_assoc, mul_inv_cancel₀ hV, mul_one]
  show (planInv loc.planC (Array.ofFn fun j : Fin (2 ^ κ) ↦ g.getD j.val 0 * loc.coset.getD j.val 0)).getD j 0 = c j
  refine planInv_eval hlogC hloc.twC c _ (fun p hp ↦ ?_) (by rwa [hloc.logC])
  rw [hloc.logC] at hp ⊢
  rw [NovelProofs.getD_ofFn _ hp, hval p hp]

theorem size_decodeLimb (hloc : LocatorSpec κ R T loc) (y : ℕ → K) :
    (decodeLimb κ R loc y).size = 2 ^ κ := by
  have h := size_planInv loc.planC (y := Array.ofFn fun j : Fin (2 ^ κ) ↦
    (planFwd loc.planC (Array.ofFn fun j : Fin (2 ^ κ) ↦
      ((List.range (2 ^ R)).map fun m ↦ loc.theta.getD m 0 *
        (planInv loc.planD (loc.weights.foldl (fun A p ↦ A.setIfInBounds p.1 (y p.1 * p.2))
          (Array.replicate (2 ^ (κ + R)) 0))).getD (j.val + 2 ^ κ * m) 0).sum)).getD j.val 0 *
      loc.coset.getD j.val 0) (by rw [Array.size_ofFn, hloc.logC])
  rw [hloc.logC] at h
  exact h

/-! ## Over `E` -/

theorem getD_size_le {a : Array K} {j : ℕ} (h : a.size ≤ j) : a.getD j 0 = 0 := by
  simp [Array.getD, not_lt.2 h]

/-- **The decoder over `E` is correct**: if limb `l` of the values at the present columns is the
value of `Σ_{j<2^κ} c_l(j)·X_j`, coefficient `j` of the message has the limbs `c_l(j)`, and is `0`
from `2^κ` on. -/
theorem decode_eq (hκR : κ + R < 64) (hT : Columns κ R T) (hloc : LocatorSpec κ R T loc)
    (c : Fin 3 → ℕ → K) (y : ℕ → E)
    (hy : ∀ v ∈ T, ∀ l, (y v).limb l = ∑ j ∈ range (2 ^ κ), c l j * novelBasis j (K.ofBits v))
    (j : ℕ) : decode κ R loc y j =
      if j < 2 ^ κ then E.ofLimbs (c 0 j) (c 1 j) (c 2 j) else 0 := by
  unfold decode
  split_ifs with hj
  · rw [decodeLimb_eq hκR hT hloc (c 0) _ (fun v hv ↦ hy v hv 0) hj,
      decodeLimb_eq hκR hT hloc (c 1) _ (fun v hv ↦ hy v hv 1) hj,
      decodeLimb_eq hκR hT hloc (c 2) _ (fun v hv ↦ hy v hv 2) hj]
  · have hle : ∀ z : ℕ → K, (decodeLimb κ R loc z).size ≤ j := fun z ↦ by
      rw [size_decodeLimb hloc]
      omega
    rw [getD_size_le (hle _), getD_size_le (hle _), getD_size_le (hle _)]
    exact E.ext fun i ↦ by fin_cases i <;> simp [limb_zero]

/-! ## The direct locator -/

/-- The `θ_m` by doubling are `X_{2^κ·m}(a)`. -/
theorem spanProd_getD {κ : ℕ} (a : K) : ∀ r, κ + r ≤ 64 → ∀ m < 2 ^ r,
    (spanProd (fun t ↦ normSubspacePoly (κ + t) a) r).getD m 0 = novelBasis (2 ^ κ * m) a := by
  intro r
  induction r with
  | zero =>
    intro _ m hm
    obtain rfl : m = 0 := by simpa using hm
    rw [Nat.mul_zero, novelBasis_zero]
    rfl
  | succ r ih =>
    intro hr m hm
    have hsize : (spanProd (fun t ↦ normSubspacePoly (κ + t) a) r).size = 2 ^ r := by
      clear ih hm
      induction r with
      | zero => rfl
      | succ r ih' =>
        rw [spanProd, Array.size_append, ih' (by omega), Array.size_ofFn, pow_succ]
        ring
    rw [spanProd, Array.getD_eq_getD_getElem?, Array.getElem?_append]
    by_cases hlt : m < 2 ^ r
    · rw [hsize]
      simp only [hlt, ↓reduceIte]
      rw [← Array.getD_eq_getD_getElem?, ih (by omega) m hlt]
    · rw [hsize]
      simp only [hlt, ↓reduceIte]
      have hw : m - 2 ^ r < 2 ^ r := by rw [pow_succ] at hm; omega
      rw [← Array.getD_eq_getD_getElem?, getD_ofFn' _ hw, ih (by omega) _ hw]
      have hm' : 2 ^ κ * m = 2 ^ (κ + r) * 1 + 2 ^ κ * (m - 2 ^ r) := by
        rw [pow_add, Nat.mul_sub, Nat.mul_one]
        have : 2 ^ κ * 2 ^ r ≤ 2 ^ κ * m := Nat.mul_le_mul_left _ (by omega)
        omega
      have hlt' : 2 ^ κ * (m - 2 ^ r) < 2 ^ (κ + r) := by
        rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hw (Nat.two_pow_pos _)
      rw [hm', novelBasis_mul_two_pow_add hlt', mul_one, novelBasis_two_pow (by omega), mul_comm]

theorem derivAt_ne_zero {κ R : ℕ} (hκR : κ + R ≤ 64) {T : List ℕ} (hT : Columns κ R T) {v : ℕ}
    (hv : v ∈ T) : derivAt T v ≠ 0 := by
  rw [derivAt_eq hT.nodup]
  refine prod_ne_zero_iff.2 fun w hw ↦ ?_
  rw [mem_erase, List.mem_toFinset] at hw
  rw [← Words.ofBits_xor, Ne, Words.ofBits_eq_zero_iff (Nat.xor_lt_two_pow
    (lt_two_pow_64 (le_refl 64) (lt_two_pow_64 hκR (hT.lt v hv)))
    (lt_two_pow_64 (le_refl 64) (lt_two_pow_64 hκR (hT.lt w hw.2))))]
  intro h
  exact hw.1 (eq_of_xor_eq_zero h).symm

/-- **The direct locator meets the decoder's needs.** -/
theorem locatorSpec_locator (hκR : κ + R < 64) (hT : Columns κ R T) :
    LocatorSpec κ R T (locator κ R T) where
  logD := mkPlan_log _
  twD := twiddlesAt_mkPlan (by omega)
  logC := log_cosetPlan _ _
  twC := twiddlesAt_cosetPlan (by omega) _
  theta := fun m hm ↦ spanProd_getD _ R (by omega) m hm
  weights := ⟨fun v ↦ (derivAt T v)⁻¹, rfl, fun v hv ↦
    inv_mul_cancel₀ (derivAt_ne_zero (by omega) hT hv)⟩
  coset := fun j hj ↦ NovelProofs.getD_ofFn _ hj

/-! ## On codewords -/

/-- Limb `l` of a message, as the coefficients of the novel basis indexed by the integers. -/
noncomputable def limbCoeff {κ : ℕ} (g : (Fin κ → Bool) → E) (l : Fin 3) (j : ℕ) : K :=
  if h : j < 2 ^ κ then (g ((bitsEquiv κ).symm ⟨j, h⟩)).limb l else 0

theorem limbCoeff_bitsToNat {κ : ℕ} (g : (Fin κ → Bool) → E) (l : Fin 3) (u : Fin κ → Bool) :
    limbCoeff g l (bitsToNat u) = (g u).limb l := by
  have hu : (bitsEquiv κ).symm ⟨bitsToNat u, bitsToNat_lt u⟩ = u := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (bitsEquiv_val u).symm
  simp only [limbCoeff, bitsToNat_lt u, ↓reduceDIte, hu]

theorem sum_limbCoeff {κ : ℕ} (g : (Fin κ → Bool) → E) (l : Fin 3) (x : K) :
    ∑ j ∈ range (2 ^ κ), limbCoeff g l j * novelBasis j x =
      ∑ u, (g u).limb l * novelAt (bitsToNat u) x := by
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ limbCoeff g l j * novelBasis j x),
    ← (bitsEquiv κ).sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [bitsEquiv_val, limbCoeff_bitsToNat]
  rfl

/-- **The erasure decoder is correct** (the brief's statement): on a word that agrees with the
codeword `enc κ R g` at every present column, the present columns distinct, below `2^(κ+R)` and at
least `2^κ` of them, it returns the codeword's message. -/
theorem erasureDecode_enc {κ R : ℕ} (hκR : κ + R < 64) {present : List ℕ} (hnd : present.Nodup)
    (hlt : ∀ v ∈ present, v < 2 ^ (κ + R)) (hlen : 2 ^ κ ≤ present.length)
    (g : (Fin κ → Bool) → E) {y : ℕ → E}
    (hy : ∀ v (hv : v ∈ present), y v = enc κ R g ⟨v, hlt v hv⟩) (u : Fin κ → Bool) :
    erasureDecode κ R present y (bitsToNat u) = g u := by
  have hT : Columns κ R (present.take (2 ^ κ)) :=
    ⟨hnd.sublist (List.take_sublist _ _), by rw [List.length_take, min_eq_left hlen],
      fun v hv ↦ hlt v (List.mem_of_mem_take hv)⟩
  rw [erasureDecode, decode_eq hκR hT (locatorSpec_locator hκR hT) (limbCoeff g) y
    (fun v hv l ↦ ?_)]
  · simp only [bitsToNat_lt u, ↓reduceIte]
    rw [limbCoeff_bitsToNat, limbCoeff_bitsToNat, limbCoeff_bitsToNat, ofLimbs_limb]
  · rw [hy v (List.mem_of_mem_take hv), limb_enc, sum_limbCoeff]
    rfl

end
end Recursion.Decoder

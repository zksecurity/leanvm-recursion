/-
  Recursion.Decoder.Locator

  The locator by the product tree meets what the decoder needs of it, so the erasure decoder is
  correct.
-/

module

public import Recursion.Decoder.Correct

/-!
# The product tree's locator

A node of height `j` is given by its low part `a`, the polynomial `nodePoly j a = W_j + Σ_{k<2^j}
a_k·X_k`, monic of degree `2^j` (`monic_nodePoly`).

* **A product** (`nodePoly_mulNodes`): the forward transform on `U_{j+1}` of `a` with `γ_j` at index
  `2^j` evaluates `nodePoly j a` there, since `γ_j·X_{2^j} = γ_j·Ŵ_j = W_j` (`sum_padNode`). The
  inverse transform of the products of the values gives the coefficients of a polynomial of degree
  below `2^(j+1)` equal to `P·Q` on `U_{j+1}`; `P·Q − W_{j+1}` is another (both are monic of degree
  `2^(j+1)`, and `W_{j+1}` vanishes on `U_{j+1}`), so they are equal and the result is the low part
  of `P·Q`.
* **The tree** (`nodePoly_treeRoot`): the leaves are `X + x_v = W_0 + x_v·X_0`; at every height the
  nodes' product is `Z_T` and there are `2^(κ−d)` of them, so the root is the low part of `Z_T`.
* **The derivative** (`eval_derivative_nodePoly`): `W_i' = ∏_{t<i} γ_t` (from `W_{i+1} =
  W_i·(W_i + γ_i)` in characteristic two, `derivative_vanishing`), so `Ŵ_i' = normDeriv i` and
  `X_k' = Σ_{bit i of k} Ŵ_i'·X_{k−2^i}` (`derivative_novel`), which `derivCoeffs` collects by the
  index `m = k − 2^i`. At a present column the derivative of `Z_T` is `Z_T'(x_v) = derivAt T v`
  (Mathlib's `eval_nodal_derivative_eval_node_eq`).
* **`locatorSpec_locator`**: `locator κ R T` meets `LocatorSpec`; so the erasure decoder is correct
  (`erasureDecode_enc`).
-/

namespace Recursion.Decoder

open LeanVM LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Words LeanVM.Extraction.Subspace
open LeanVM.Extraction.NovelProofs LeanVM.Extraction.Fast.FFT LeanVM.Protocol.Whir
open LeanVM.Protocol.Whir.Sound
open Polynomial Finset

@[expose] public section

/-! ## Nodes -/

/-- The node of height `j` with the low part `a`: `W_j + Σ_{k<2^j} a_k·X_k`. -/
noncomputable def nodePoly (j : ℕ) (a : Array K) : K[X] :=
  Protocol.Whir.vanishing j + msgPolyK (2 ^ j) fun k ↦ a.getD k 0

theorem eval_vanishing' (i : ℕ) (a : K) : (Protocol.Whir.vanishing i).eval a = subspacePoly i a :=
  Protocol.Whir.eval_vanishing i a

theorem eval_nodePoly (j : ℕ) (a : Array K) (x : K) :
    (nodePoly j a).eval x = subspacePoly j x + ∑ k ∈ range (2 ^ j), a.getD k 0 * novelBasis k x := by
  rw [nodePoly, eval_add, eval_vanishing', eval_msgPolyK]

theorem gammaAt_ne_zero {j : ℕ} (hj : j < 64) : gammaAt j ≠ 0 := subspacePoly_basis_ne_zero hj

theorem gamma_mul_norm {j : ℕ} (hj : j < 64) (x : K) :
    gammaAt j * normSubspacePoly j x = subspacePoly j x := by
  calc gammaAt j * normSubspacePoly j x = subspacePoly j x * (gammaAt j * (gammaAt j)⁻¹) := by
        unfold normSubspacePoly gammaAt; ring
    _ = subspacePoly j x := by rw [mul_inv_cancel₀ (gammaAt_ne_zero hj), mul_one]

theorem monic_vanishing (i : ℕ) : (Protocol.Whir.vanishing i).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

theorem monic_nodePoly {j : ℕ} (hj : j < 64) (a : Array K) :
    (nodePoly j a).Monic ∧ (nodePoly j a).natDegree = 2 ^ j := by
  have hW := monic_vanishing j
  have hdeg : (msgPolyK (2 ^ j) fun k ↦ a.getD k 0).degree < (Protocol.Whir.vanishing j).degree := by
    rw [degree_eq_natDegree hW.ne_zero, natDegree_vanishing]
    exact degree_msgPolyK (two_pow_le_two_pow_64 (le_of_lt hj)) _
  exact ⟨hW.add_of_left hdeg, by
    rw [nodePoly, natDegree_add_eq_left_of_degree_lt hdeg, natDegree_vanishing]⟩

theorem getD_padNode (j : ℕ) (γ : K) (c : Array K) (k : ℕ) :
    (padNode j γ c).getD k 0 = if k < 2 ^ j then c.getD k 0 else if k = 2 ^ j then γ else 0 := by
  rw [padNode]
  by_cases hk : k < 2 ^ (j + 1)
  · rw [NovelProofs.getD_ofFn _ hk]
  · rw [getD_size_le (by rw [Array.size_ofFn]; omega)]
    have h0 := Nat.two_pow_pos j
    have h1 : ¬ k < 2 ^ j := by rw [pow_succ] at hk; omega
    have h2 : k ≠ 2 ^ j := by rw [pow_succ] at hk; omega
    simp only [h1, h2, ↓reduceIte]

/-- **The padded low part evaluates the node**: with `γ_j` at index `2^j`. -/
theorem sum_padNode {j : ℕ} (hj : j < 64) (c : Array K) (x : K) :
    ∑ k ∈ range (2 ^ (j + 1)), (padNode j (gammaAt j) c).getD k 0 * novelBasis k x =
      (nodePoly j c).eval x := by
  rewrite [eval_nodePoly, pow_succ, mul_two, sum_range_add]
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (add_comm _ _)
  · refine sum_congr rfl fun k hk ↦ ?_
    have hk := mem_range.1 hk
    rw [getD_padNode]
    simp only [hk, ↓reduceIte]
  · rw [sum_eq_single 0 (fun b hb hb0 ↦ ?_) (fun h ↦ absurd (mem_range.2 (Nat.two_pow_pos j)) h)]
    · rw [getD_padNode]
      simp only [Nat.add_zero, lt_irrefl, ↓reduceIte, novelBasis_two_pow hj, gamma_mul_norm hj]
    · rw [getD_padNode]
      have h1 : ¬ 2 ^ j + b < 2 ^ j := by omega
      have h2 : 2 ^ j + b ≠ 2 ^ j := by omega
      simp only [h1, h2, ↓reduceIte, zero_mul]

theorem vanishing_eval_lt {i p : ℕ} (hp : p < 2 ^ i) :
    (Protocol.Whir.vanishing i).eval (K.ofBits p) = 0 := by
  rw [eval_vanishing']
  exact prod_eq_zero (mem_range.2 hp) (CharTwo.add_self_eq_zero _)

/-- **The product of two nodes** is the node of the low part `mulNodes` returns. -/
theorem nodePoly_mulNodes {j : ℕ} (hj : j < 64) (a b : Array K) :
    nodePoly (j + 1) (mulNodes j (mkPlan (j + 1)) (gammaAt j) a b) = nodePoly j a * nodePoly j b := by
  have hlog : (mkPlan (j + 1)).log ≤ 64 := by rw [mkPlan_log]; omega
  have htw := twiddlesAt_mkPlan (m := j + 1) (by omega)
  have hfwd : ∀ c : Array K, ∀ p < 2 ^ (j + 1),
      (planFwd (mkPlan (j + 1)) (padNode j (gammaAt j) c)).getD p 0 =
        (nodePoly j c).eval (K.ofBits p) := by
    intro c p hp
    rw [planFwd_eval hlog htw _ (by rwa [mkPlan_log]), mkPlan_log, zero_add, sum_padNode hj]
  set out := mulNodes j (mkPlan (j + 1)) (gammaAt j) a b with hout
  have hval : ∀ p < 2 ^ (j + 1), (msgPolyK (2 ^ (j + 1)) fun k ↦ out.getD k 0).eval (K.ofBits p) =
      (nodePoly j a * nodePoly j b - Protocol.Whir.vanishing (j + 1)).eval (K.ofBits p) := by
    intro p hp
    have h := planFwd_planInv hlog htw (Array.ofFn fun p : Fin (2 ^ (j + 1)) ↦
      (planFwd (mkPlan (j + 1)) (padNode j (gammaAt j) a)).getD p.val 0 *
        (planFwd (mkPlan (j + 1)) (padNode j (gammaAt j) b)).getD p.val 0) (p := p)
      (by rwa [mkPlan_log])
    rw [mkPlan_log, zero_add] at h
    rw [eval_msgPolyK, hout, mulNodes]
    rw [h, NovelProofs.getD_ofFn _ hp, hfwd a p hp, hfwd b p hp, eval_sub, eval_mul,
      vanishing_eval_lt hp, sub_zero]
  have hma := monic_nodePoly hj a
  have hmb := monic_nodePoly hj b
  have hmab := hma.1.mul hmb.1
  have hW := monic_vanishing (j + 1)
  have hdab : (nodePoly j a * nodePoly j b).natDegree = 2 ^ (j + 1) := by
    rw [hma.1.natDegree_mul hmb.1, hma.2, hmb.2, pow_succ]
    ring
  have hdeg : (nodePoly j a * nodePoly j b - Protocol.Whir.vanishing (j + 1)).degree <
      ((2 ^ (j + 1) : ℕ) : WithBot ℕ) := by
    have h := degree_sub_lt_left (p := nodePoly j a * nodePoly j b) (q := Protocol.Whir.vanishing (j + 1))
      (by rw [degree_eq_natDegree hmab.ne_zero, degree_eq_natDegree hW.ne_zero, hdab,
        natDegree_vanishing]) hmab.ne_zero (by rw [hmab.leadingCoeff, hW.leadingCoeff])
    rwa [degree_eq_natDegree hmab.ne_zero, hdab] at h
  have hinj : Set.InjOn K.ofBits (range (2 ^ (j + 1)) : Set ℕ) := fun x hx y hy hxy ↦
    Words.ofBits_injOn (show x < 2 ^ 64 from lt_two_pow_64 (m := j + 1) (by omega) (by simpa using hx))
      (show y < 2 ^ 64 from lt_two_pow_64 (m := j + 1) (by omega) (by simpa using hy)) hxy
  have heq : (msgPolyK (2 ^ (j + 1)) fun k ↦ out.getD k 0) =
      nodePoly j a * nodePoly j b - Protocol.Whir.vanishing (j + 1) := by
    refine eq_of_degrees_lt_of_eval_index_eq _ hinj ?_ ?_ fun p hp ↦ hval p (mem_range.1 hp)
    · rw [card_range]; exact degree_msgPolyK (two_pow_le_two_pow_64 (by omega)) _
    · rw [card_range]; exact hdeg
  rw [nodePoly, heq]
  ring

/-! ## Pairs of nodes -/

/-- The products of adjacent pairs of a list of polynomials. -/
noncomputable def pairMul : List K[X] → List K[X]
  | a :: b :: rest => a * b :: pairMul rest
  | _ => []

theorem map_pairNodes (f : Array K → Array K → Array K) (g g' : Array K → K[X])
    (hf : ∀ a b, g' (f a b) = g a * g b) :
    ∀ ns : List (Array K), (pairNodes f ns).map g' = pairMul (ns.map g)
  | [] => by simp [pairNodes, pairMul]
  | [_] => by simp [pairNodes, pairMul]
  | a :: b :: rest => by
    simp only [pairNodes, List.map_cons, pairMul, hf, map_pairNodes f g g' hf rest]

theorem length_pairNodes (f : Array K → Array K → Array K) :
    ∀ ns : List (Array K), (pairNodes f ns).length = ns.length / 2
  | [] => by simp [pairNodes]
  | [_] => by simp [pairNodes]
  | a :: b :: rest => by
    simp only [pairNodes, List.length_cons, length_pairNodes f rest]
    omega

theorem prod_pairMul : ∀ Ps : List K[X], Even Ps.length → (pairMul Ps).prod = Ps.prod
  | [], _ => by simp [pairMul]
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    have h' : Even rest.length := by
      rw [List.length_cons, List.length_cons, Nat.even_add_one, Nat.even_add_one, not_not] at h
      exact h
    simp only [pairMul, List.prod_cons, prod_pairMul rest h', mul_assoc]

/-! ## The tree -/

theorem novel_zero : novel 0 = 1 := by
  simp [novel]

theorem nodePoly_leaf (v : ℕ) : nodePoly 0 #[K.ofBits v] = X + C (K.ofBits v) := by
  simp [nodePoly, Protocol.Whir.vanishing_zero, msgPolyK, novel_zero]

/-- The tree's levels: after `d` heights, `2^(κ−d)` nodes whose product is `Z_T`. -/
theorem treeLevels {κ R : ℕ} (hκ : κ < 64) {T : List ℕ} (hT : Columns κ R T) :
    ∀ d ≤ κ,
      let ns := (List.range d).foldl
        (fun ns j ↦
          let P := mkPlan (j + 1)
          let γ := gammaAt j
          pairNodes (mulNodes j P γ) ns)
        (T.map fun v ↦ #[K.ofBits v])
      ns.length = 2 ^ (κ - d) ∧ (ns.map (nodePoly d)).prod = locPoly T.toFinset := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldl_nil]
    refine ⟨by rw [List.length_map, hT.length, Nat.sub_zero], ?_⟩
    rw [List.map_map, locPoly, ← List.prod_toFinset _ hT.nodup]
    congr 1
    funext v
    exact nodePoly_leaf v
  | succ d ih =>
    intro hd
    obtain ⟨hlen, hprod⟩ := ih (by omega)
    simp only at hlen hprod ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have heven : Even (2 ^ (κ - d)) := by
      rw [show κ - d = κ - (d + 1) + 1 by omega, pow_succ]
      exact ⟨2 ^ (κ - (d + 1)), by ring⟩
    refine ⟨by rw [length_pairNodes, hlen, show κ - d = κ - (d + 1) + 1 by omega, pow_succ,
      Nat.mul_div_cancel _ (by norm_num)], ?_⟩
    rw [map_pairNodes _ (nodePoly d) (nodePoly (d + 1)) (fun a b ↦ nodePoly_mulNodes (by omega) a b),
      prod_pairMul _ (by rw [List.length_map, hlen]; exact heven), hprod]

/-- **The tree's root is the low part of `Z_T`.** -/
theorem nodePoly_treeRoot {κ R : ℕ} (hκ : κ < 64) {T : List ℕ} (hT : Columns κ R T) :
    nodePoly κ (treeRoot κ T) = locPoly T.toFinset := by
  obtain ⟨hlen, hprod⟩ := treeLevels hκ hT κ le_rfl
  simp only at hlen hprod
  rw [Nat.sub_self, pow_zero] at hlen
  rw [treeRoot]
  generalize ((List.range κ).foldl _ _) = ns at hlen hprod ⊢
  match ns, hlen with
  | [r], _ => simpa using hprod

/-! ## Bits -/

theorem two_pow_add_eq_xor_of_testBit {i y : ℕ} (hy : y.testBit i = false) :
    2 ^ i + y = 2 ^ i ^^^ y := by
  obtain ⟨q, s, b, hs, hb, rfl⟩ := decompose i y
  have hb0 : b = 0 := by
    interval_cases b
    · rfl
    · rw [nf_testBit1 hs] at hy; cases hy
  subst hb0
  have hlt : 2 ^ i + s < 2 ^ (i + 1) := by rw [pow_succ]; omega
  have hs' : s < 2 ^ (i + 1) := by rw [pow_succ]; omega
  rw [show 2 ^ i + (2 ^ (i + 1) * q + 2 ^ i * 0 + s) = 2 ^ (i + 1) * q + (2 ^ i + s) by ring,
    mul_two_pow_add_eq_xor hlt, Words.two_pow_add_eq_xor hs]
  simp only [Nat.mul_zero, Nat.add_zero]
  rw [mul_two_pow_add_eq_xor hs', ← Nat.xor_assoc, Nat.xor_comm (2 ^ (i + 1) * q) (2 ^ i),
    Nat.xor_assoc]

theorem testBit_sub_two_pow {k i : ℕ} (hk : k.testBit i = true) :
    2 ^ i ≤ k ∧ (k - 2 ^ i).testBit i = false ∧ k = 2 ^ i ^^^ (k - 2 ^ i) := by
  have hle := Nat.ge_two_pow_of_testBit hk
  have hk' : k = 2 ^ i + (k - 2 ^ i) := by omega
  have hc : (k - 2 ^ i).testBit i = false := by
    have h := Nat.testBit_two_pow_add_eq (k - 2 ^ i) i
    rw [← hk', hk] at h
    rcases hb : (k - 2 ^ i).testBit i with _ | _
    · rfl
    · rw [hb] at h
      exact absurd h (by decide)
  exact ⟨hle, hc, by rw [← two_pow_add_eq_xor_of_testBit hc]; omega⟩

/-! ## Derivatives -/

/-- **`W_i' = ∏_{t<i} γ_t`.** -/
theorem derivative_vanishing (i : ℕ) :
    derivative (Protocol.Whir.vanishing i) = C (∏ t ∈ range i, gammaAt t) := by
  induction i with
  | zero => simp [Protocol.Whir.vanishing_zero]
  | succ i ih =>
    rw [Protocol.Whir.vanishing_succ, derivative_mul, derivative_add, derivative_C, add_zero, ih,
      prod_range_succ, C_mul]
    have hg : Protocol.Whir.vanishingAt i (basisVec i) = gammaAt i := rfl
    rw [hg]
    linear_combination (C (∏ t ∈ range i, gammaAt t) * Protocol.Whir.vanishing i) *
      (CharTwo.two_eq_zero : (2 : K[X]) = 0)

theorem derivative_normVanishing (i : ℕ) : derivative (normVanishing i) = C (normDeriv i) := by
  have hg : Protocol.Whir.vanishingAt i (basisVec i) = gammaAt i := rfl
  rw [normVanishing, derivative_C_mul, derivative_vanishing, hg, ← C_mul, normDeriv, prod_map_range,
    mul_comm]

/-- **`X_k' = Σ_{bit a of k} Ŵ_a'·X_{k−2^a}`.** -/
theorem derivative_novel (k : ℕ) :
    derivative (novel k) =
      ∑ a ∈ range 64, if k.testBit a then C (normDeriv a) * novel (k - 2 ^ a) else 0 := by
  rw [novel, derivative_prod_finset]
  refine sum_congr rfl fun a ha ↦ ?_
  by_cases h : k.testBit a
  · obtain ⟨-, hc, hk⟩ := testBit_sub_two_pow h
    simp only [h, ↓reduceIte, derivative_normVanishing]
    rw [mul_comm]
    congr 1
    rw [novel, ← mul_prod_erase _ _ ha, hc]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    refine prod_congr rfl fun b hb ↦ ?_
    have hba : b ≠ a := (mem_erase.1 hb).1
    have hbit : k.testBit b = (k - 2 ^ a).testBit b := by
      conv_lhs => rw [hk]
      rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false (Ne.symm hba)]
      simp
    rw [hbit]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, derivative_one, mul_zero]

theorem sum_range_64 {κ k : ℕ} (hκ : κ ≤ 64) (hk : k < 2 ^ κ) (f : ℕ → K) :
    ∑ a ∈ range 64, (if k.testBit a then f a else 0) =
      ∑ a ∈ range κ, (if k.testBit a then f a else 0) := by
  refine (sum_subset (range_subset_range.2 hκ) fun a _ ha ↦ ?_).symm
  have : κ ≤ a := by simpa using ha
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) this))]
  rfl

/-- The reindexing `m = k − 2^a` of the terms with bit `a` set. -/
theorem sum_reindex {κ a : ℕ} (ha : a < κ) (g : ℕ → ℕ → K) :
    ∑ k ∈ range (2 ^ κ), (if k.testBit a then g k (k - 2 ^ a) else 0) =
      ∑ m ∈ range (2 ^ κ), (if m.testBit a then 0 else g (m + 2 ^ a) m) := by
  rw [← sum_filter, show (∑ m ∈ range (2 ^ κ), if m.testBit a then 0 else g (m + 2 ^ a) m) =
    ∑ m ∈ (range (2 ^ κ)).filter (fun m ↦ ¬ m.testBit a), g (m + 2 ^ a) m from by
      rw [sum_filter]; exact sum_congr rfl fun m _ ↦ by split_ifs <;> rfl]
  refine sum_nbij' (fun k ↦ k - 2 ^ a) (fun m ↦ m + 2 ^ a) (fun k hk ↦ ?_) (fun m hm ↦ ?_)
    (fun k hk ↦ ?_) (fun m hm ↦ ?_) (fun k hk ↦ ?_)
  · rw [mem_filter, mem_range] at hk ⊢
    obtain ⟨-, hc, -⟩ := testBit_sub_two_pow hk.2
    exact ⟨lt_of_le_of_lt (Nat.sub_le _ _) hk.1, by simp [hc]⟩
  · rw [mem_filter, mem_range] at hm ⊢
    have hc : m.testBit a = false := by simpa using hm.2
    have hx := two_pow_add_eq_xor_of_testBit hc
    refine ⟨?_, ?_⟩
    · rw [add_comm, hx]
      exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) ha) hm.1
    · rw [add_comm, Nat.testBit_two_pow_add_eq, hc]
      rfl
  · rw [mem_filter] at hk
    obtain ⟨hle, -, -⟩ := testBit_sub_two_pow hk.2
    show k - 2 ^ a + 2 ^ a = k
    omega
  · show m + 2 ^ a - 2 ^ a = m
    omega
  · rw [mem_filter] at hk
    obtain ⟨hle, -, -⟩ := testBit_sub_two_pow hk.2
    show g k (k - 2 ^ a) = g (k - 2 ^ a + 2 ^ a) (k - 2 ^ a)
    rw [Nat.sub_add_cancel hle]

/-- **The derivative of `Σ_{k<2^κ} c_k·X_k`** is `Σ_{m<2^κ} (derivCoeffs κ c)_m·X_m`. -/
theorem eval_derivative_msgPolyK {κ : ℕ} (hκ : κ ≤ 64) (c : Array K) (x : K) :
    (derivative (msgPolyK (2 ^ κ) fun k ↦ c.getD k 0)).eval x =
      ∑ m ∈ range (2 ^ κ), (derivCoeffs κ c).getD m 0 * novelBasis m x := by
  have hL : (derivative (msgPolyK (2 ^ κ) fun k ↦ c.getD k 0)).eval x =
      ∑ a ∈ range κ, ∑ k ∈ range (2 ^ κ),
        (if k.testBit a then c.getD k 0 * (normDeriv a * novelBasis (k - 2 ^ a) x) else 0) := by
    rw [sum_comm, msgPolyK, derivative_sum, eval_finsetSum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [derivative_C_mul, derivative_novel, eval_mul, eval_C, eval_finsetSum, mul_sum,
      ← sum_range_64 hκ (mem_range.1 hk)]
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · rw [eval_mul, eval_C, eval_novel]; rfl
    · rw [eval_zero, mul_zero]
  rw [hL]
  have hR : ∑ m ∈ range (2 ^ κ), (derivCoeffs κ c).getD m 0 * novelBasis m x =
      ∑ a ∈ range κ, ∑ m ∈ range (2 ^ κ),
        (if m.testBit a then 0 else normDeriv a * c.getD (m + 2 ^ a) 0 * novelBasis m x) := by
    rw [sum_comm]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [derivCoeffs, NovelProofs.getD_ofFn _ (mem_range.1 hm), sum_map_range, sum_mul]
    refine sum_congr rfl fun a ha ↦ ?_
    have ha := mem_range.1 ha
    split_ifs
    · rw [zero_mul]
    · rw [NovelProofs.getD_ofFn _ ha]
  rw [hR]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [sum_reindex (mem_range.1 ha) fun k m ↦ c.getD k 0 * (normDeriv a * novelBasis m x)]
  refine sum_congr rfl fun m _ ↦ ?_
  split_ifs
  · rfl
  · ring

theorem eval_derivative_nodePoly {κ : ℕ} (hκ : κ ≤ 64) (c : Array K) (x : K) :
    (derivative (nodePoly κ c)).eval x =
      ((List.range κ).map gammaAt).prod +
        ∑ m ∈ range (2 ^ κ), (derivCoeffs κ c).getD m 0 * novelBasis m x := by
  rw [nodePoly, derivative_add, eval_add, derivative_vanishing, eval_C, eval_derivative_msgPolyK hκ,
    prod_map_range]

/-- `Z_T'(x_v) = ∏_{w ∈ T, w ≠ v} (x_v + x_w)`: Mathlib's derivative of the nodal polynomial at a
node. -/
theorem eval_derivative_locPoly {T : List ℕ} (hT : T.Nodup) {v : ℕ} (hv : v ∈ T) :
    (derivative (locPoly T.toFinset)).eval (K.ofBits v) = derivAt T v := by
  have hnodal : ∀ S : Finset ℕ, locPoly S = Lagrange.nodal S K.ofBits := fun S ↦ by
    rw [locPoly, Lagrange.nodal]
    refine prod_congr rfl fun w _ ↦ ?_
    rw [sub_eq_add_neg, CharTwo.neg_eq]
  rw [hnodal, Lagrange.eval_nodal_derivative_eval_node_eq (List.mem_toFinset.2 hv),
    Lagrange.eval_nodal, derivAt_eq hT]
  refine prod_congr rfl fun w _ ↦ ?_
  rw [CharTwo.sub_eq_add]

/-! ## The locator -/

theorem zip_map_self (l : List ℕ) (f : ℕ → K) : l.zip (l.map f) = l.map fun v ↦ (v, f v) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem size_derivCoeffs (κ : ℕ) (c : Array K) : (derivCoeffs κ c).size = 2 ^ κ := Array.size_ofFn

variable {κ R : ℕ} {T : List ℕ}

/-- **The derivative's values at the present columns** are those of `Z_T'`. -/
theorem derivValue_eq (hκR : κ + R < 64) (hT : Columns κ R T) {v : ℕ} (hv : v ∈ T) :
    ((List.range κ).map gammaAt).prod +
        (planFwd (mkPlan (κ + R)) (derivCoeffs κ (treeRoot κ T))).getD v 0 = derivAt T v := by
  have hlog : (mkPlan (κ + R)).log ≤ 64 := by rw [mkPlan_log]; omega
  have hvn := hT.lt v hv
  rw [planFwd_eval hlog (twiddlesAt_mkPlan (by omega)) _ (by rwa [mkPlan_log]), mkPlan_log, zero_add,
    ← eval_derivative_locPoly hT.nodup hv, ← nodePoly_treeRoot (by omega) hT,
    eval_derivative_nodePoly (by omega)]
  congr 1
  refine (sum_subset (range_subset_range.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    fun m _ hm ↦ ?_).symm
  have : (derivCoeffs κ (treeRoot κ T)).size ≤ m := by
    rw [size_derivCoeffs]; simpa using hm
  rw [getD_size_le this, zero_mul]

/-- **The product tree's locator meets the decoder's needs.** -/
theorem locatorSpec_locator (hκR : κ + R < 64) (hT : Columns κ R T) :
    LocatorSpec κ R T (locator κ R T) where
  logD := mkPlan_log _
  twD := twiddlesAt_mkPlan (by omega)
  logC := log_cosetPlan _ _
  twC := twiddlesAt_cosetPlan (by omega) _
  theta := fun m hm ↦ spanProd_getD _ R (by omega) m hm
  weights := by
    refine ⟨fun v ↦ (derivAt T v)⁻¹, ?_, fun v hv ↦
      inv_mul_cancel₀ (derivAt_ne_zero (by omega) hT hv)⟩
    show T.zip (batchInv (T.map fun v ↦ ((List.range κ).map gammaAt).prod +
      (planFwd (mkPlan (κ + R)) (derivCoeffs κ (treeRoot κ T))).getD v 0)) =
      T.map fun v ↦ (v, (derivAt T v)⁻¹)
    rw [batchInv_eq _ fun b hb ↦ ?_, List.map_map, ← zip_map_self]
    · congr 1
      refine List.map_congr_left fun v hv ↦ ?_
      simp only [Function.comp_apply]
      rw [derivValue_eq hκR hT hv]
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
      rw [derivValue_eq hκR hT hv]
      exact derivAt_ne_zero (by omega) hT hv
  coset := by
    intro j hj
    have hlogC : (cosetPlan κ (K.ofBits (2 ^ (κ + R)))).log ≤ 64 := by rw [log_cosetPlan]; omega
    have hjn : j < 2 ^ (κ + R) := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (by omega))
    unfold locator
    dsimp only
    rw [NovelProofs.getD_ofFn _ hj]
    dsimp only
    rw [planFwd_eval hlogC (twiddlesAt_cosetPlan (by omega) _) _ (by rwa [log_cosetPlan]),
      log_cosetPlan, ← subspacePoly_add_lt hj, ← eval_nodePoly, nodePoly_treeRoot (by omega) hT,
      eval_locPoly, ← locAt_eq hT.nodup, Words.ofBits_two_pow_add hjn]

/-- **The erasure decoder is correct**: on a word that agrees with the codeword `enc κ R g` at
every present column, the present columns distinct, below `2^(κ+R)` and at least `2^κ` of them, it
returns the codeword's message. -/
theorem erasureDecode_enc (hκR : κ + R < 64) {present : List ℕ} (hnd : present.Nodup)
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

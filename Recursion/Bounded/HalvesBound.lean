/-
  Recursion.Bounded.HalvesBound

  The bound against stored data about the halves in the work: the trials' main term, a birthday
  term and a stored-data term.
-/

import Recursion.Bounded.Halves
import Recursion.Bounded.IdealBounds

/-!
# The bound against stored data, in the work

`presetProofBound_le`: at `n ≤ 2^250` half queries and `p ≤ 2^250` preset edges, the bound from
preset edges is at most `n/2 · 2^-128 + 16 n² · 2^-256 + (4k + 1) p · 2^-256 + 3n · 2^-256`: the
trials, the flags' collisions, the preset edges with the salt and the seed's root, and the rest of
the flags, every other term being far below `n · 2^-256`. Each fraction over `2^1600 - m` is at
most twice the fraction over `2^1600` (`div_two_pow_sub_le`).

`halvesTerm_le`: for the proof game at a work `W ≥ 1` of at most `2^117`, half queries
`n ≤ 2W`, a salt string of `k ≤ 2^20` blocks and `p ≤ 12 (2^23 + 2) (S + 952) W` preset edges with
`S + 952 ≤ 2^65`, the hypothesis's term `2 (2 · presetProofBound k n p + 2 · 2^-256) + 2^-200` is at
most `4W · 2^-128 + 256 · birthday W + 2^47 · storedData S W + W · 2^-190`.
-/

namespace Recursion.Bounded

open LeanVM Recursion Recursion.Salted Recursion.Split
open scoped ENNReal

/-! ## Fractions -/

theorem natCast_mul_two_inv_pow_le {x a b c : ℕ} (h : x ≤ 2 ^ a) (hc : a + b = c) :
    (x : ℝ≥0∞) * 2⁻¹ ^ c ≤ 2⁻¹ ^ b := by
  subst hc
  rw [two_inv_pow_eq_mul b a, Nat.add_comm b a]
  gcongr
  exact_mod_cast h

theorem two_inv_pow_le_of_le {a b : ℕ} (h : a ≤ b) : (2 : ℝ≥0∞)⁻¹ ^ b ≤ 2⁻¹ ^ a :=
  pow_le_pow_right_of_le_one' (by norm_num) h

theorem le_mul_of_le_left' {a b c : ℝ≥0∞} (h : b ≤ c) : a * b ≤ a * c := by gcongr

/-- `2^n + 1 ≤ 2^(n+1)`. -/
theorem two_pow_add_one_le (n : ℕ) : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
  rw [pow_succ]
  have := Nat.one_le_two_pow (n := n)
  omega

/-- A natural number of at most `2^252` is at most `2^1599`. -/
theorem natCast_le_two_pow_1599 {x : ℕ} (h : x ≤ 2 ^ 252) : (x : ℝ≥0∞) ≤ 2 ^ 1599 := by
  have h1 : (x : ℝ≥0∞) ≤ 2 ^ 252 := by
    have := (Nat.cast_le (α := ℝ≥0∞)).mpr h
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  exact h1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- **A fraction over `2^1600 - m`** is at most twice the fraction over `2^1600`, for
`m ≤ 2^1599`. -/
theorem div_two_pow_sub_le (a : ℝ≥0∞) {m : ℝ≥0∞} (hm : m ≤ 2 ^ 1599) :
    a / (2 ^ 1600 - m) ≤ 2 * a * 2⁻¹ ^ 1600 := by
  have hmt : m ≠ ⊤ := ne_top_of_le_ne_top (by simp) hm
  have h1 : (2 : ℝ≥0∞) ^ 1599 ≤ 2 ^ 1600 - m := by
    have h2 : (2 : ℝ≥0∞) ^ 1599 + m ≤ 2 ^ 1600 :=
      calc (2 : ℝ≥0∞) ^ 1599 + m ≤ 2 ^ 1599 + 2 ^ 1599 := by gcongr
        _ = 2 ^ 1600 := by rw [← two_mul, mul_comm, ← pow_succ]
    exact ENNReal.le_sub_of_add_le_right hmt h2
  calc a / (2 ^ 1600 - m) = a * (2 ^ 1600 - m)⁻¹ := div_eq_mul_inv _ _
    _ ≤ a * ((2 : ℝ≥0∞) ^ 1599)⁻¹ := by gcongr
    _ = 2 * a * 2⁻¹ ^ 1600 := by
        rw [ENNReal.inv_pow, two_inv_pow_eq_mul 1599 1]
        ring

/-! ## The bound from preset edges -/

/-- **The bound from preset edges, in its main terms.** -/
theorem presetProofBound_le (k n p : ℕ) (hn : n ≤ 2 ^ 250) (hp : p ≤ 2 ^ 250) :
    presetProofBound k n p ≤ (n : ℝ≥0∞) / 2 * 2⁻¹ ^ 128 + 16 * (n : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 +
      (4 * k + 1) * p * 2⁻¹ ^ 256 + 3 * n * 2⁻¹ ^ 256 := by
  have h251 : (2 : ℕ) ^ 251 = 2 * 2 ^ 250 := by norm_num
  have h252 : (2 : ℕ) ^ 252 = 4 * 2 ^ 250 := by norm_num
  have h253 : (2 : ℕ) ^ 253 = 8 * 2 ^ 250 := by norm_num
  have hm1 : ((p + n : ℕ) : ℝ≥0∞) ≤ 2 ^ 1599 := natCast_le_two_pow_1599 (by omega)
  have hv : verifierQueries = 12674 := rfl
  set M := p + n + 2 ^ 37 + 2 * (verifierQueries + 1) + 2
  have hM : M ≤ 2 ^ 252 := by simp only [M, hv]; omega
  -- the flags
  have hF : (n : ℝ≥0∞) * pFlagAt n (p + n) ≤ 16 * (n : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 +
      2 * n * 2⁻¹ ^ 256 + n * 2⁻¹ ^ 258 + n * 2⁻¹ ^ 258 := by
    unfold pFlagAt
    refine (le_mul_of_le_left' (div_two_pow_sub_le _ hm1)).trans ?_
    have e1 : ((2 * n : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1600 ≤ 2⁻¹ ^ 258 :=
      (natCast_mul_two_inv_pow_le (x := 2 * n) (a := 251) (b := 1349) (c := 1600)
        (by rw [h251]; omega) (by norm_num)).trans (two_inv_pow_le_of_le (by norm_num))
    have e2 : ((2 * (2 * n + 1) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 512 ≤ 2⁻¹ ^ 258 :=
      (natCast_mul_two_inv_pow_le (x := 2 * (2 * n + 1)) (a := 253) (b := 259) (c := 512)
        (by rw [h253]; omega) (by norm_num)).trans (two_inv_pow_le_of_le (by norm_num))
    have hu512 : (2 : ℝ≥0∞) ^ 1088 * 2⁻¹ ^ 1600 = 2⁻¹ ^ 512 := by
      rw [two_inv_pow_eq_mul 512 1088]
    have hu256 : (2 : ℝ≥0∞) ^ 1344 * 2⁻¹ ^ 1600 = 2⁻¹ ^ 256 := by
      rw [two_inv_pow_eq_mul 256 1344]
    generalize (2 : ℝ≥0∞) ^ 1088 = A at hu512 ⊢
    generalize (2 : ℝ≥0∞) ^ 1344 = B at hu256 ⊢
    calc (n : ℝ≥0∞) * (2 * ((n : ℝ≥0∞) + (2 * n + 1) * A + (8 * n + 1) * B) * 2⁻¹ ^ 1600)
        = n * (((2 * n : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1600) +
            n * (((2 * (2 * n + 1) : ℕ) : ℝ≥0∞) * (A * 2⁻¹ ^ 1600)) +
            (16 * (n : ℝ≥0∞) ^ 2 + 2 * n) * (B * 2⁻¹ ^ 1600) := by push_cast; ring
      _ ≤ n * 2⁻¹ ^ 258 + n * 2⁻¹ ^ 258 + (16 * (n : ℝ≥0∞) ^ 2 + 2 * n) * 2⁻¹ ^ 256 := by
          rw [hu512, hu256]
          exact add_le_add (add_le_add (le_mul_of_le_left' e1) (le_mul_of_le_left' e2)) le_rfl
      _ = _ := by ring
  have hF' : (n : ℝ≥0∞) * (p * (2 ^ 1088 + 1) / (2 ^ 1600 - ((p + n : ℕ) : ℝ≥0∞))) ≤
      n * 2⁻¹ ^ 258 := by
    refine (le_mul_of_le_left' (div_two_pow_sub_le _ hm1)).trans (le_mul_of_le_left' ?_)
    have h1089 : (2 : ℝ≥0∞) ^ 1088 + 1 ≤ 2 ^ 1089 :=
      calc (2 : ℝ≥0∞) ^ 1088 + 1 ≤ 2 ^ 1088 + 2 ^ 1088 := by
            gcongr
            exact one_le_pow₀ one_le_two
        _ = 2 ^ 1089 := by rw [← two_mul, mul_comm, ← pow_succ]
    have hu : (2 : ℝ≥0∞) ^ 1089 * 2⁻¹ ^ 1600 = 2⁻¹ ^ 511 := by
      rw [two_inv_pow_eq_mul 511 1089]
    have e : ((2 * p : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 511 ≤ 2⁻¹ ^ 258 :=
      (natCast_mul_two_inv_pow_le (x := 2 * p) (a := 251) (b := 260) (c := 511)
        (by rw [h251]; omega) (by norm_num)).trans (two_inv_pow_le_of_le (by norm_num))
    calc 2 * ((p : ℝ≥0∞) * (2 ^ 1088 + 1)) * 2⁻¹ ^ 1600
        ≤ 2 * ((p : ℝ≥0∞) * 2 ^ 1089) * 2⁻¹ ^ 1600 := by gcongr
      _ = ((2 * p : ℕ) : ℝ≥0∞) * (2 ^ 1089 * 2⁻¹ ^ 1600) := by
          generalize (2 : ℝ≥0∞) ^ 1089 = C
          push_cast
          ring
      _ = ((2 * p : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 511 := by rw [hu]
      _ ≤ 2⁻¹ ^ 258 := e
  -- the seed's root
  have hR : 2 * (k : ℝ≥0∞) * pSeedRoot p n ≤ 4 * k * p * 2⁻¹ ^ 256 := by
    unfold pSeedRoot
    refine (le_mul_of_le_left' (div_two_pow_sub_le _ hm1)).trans (le_of_eq ?_)
    have hu256 : (2 : ℝ≥0∞) ^ 1344 * 2⁻¹ ^ 1600 = 2⁻¹ ^ 256 := by
      rw [two_inv_pow_eq_mul 256 1344]
    rw [← hu256]
    generalize (2 : ℝ≥0∞) ^ 1344 = B
    ring
  -- the aliases and the couplings
  have hA : (n : ℝ≥0∞) * aDisc (p + n + 2 ^ 37) ≤ n * 2⁻¹ ^ 260 := by
    unfold aDisc
    refine le_mul_of_le_left' ?_
    have hx : p + n + 2 ^ 37 ≤ 2 ^ 252 := by omega
    calc ((p + n + 2 ^ 37 : ℕ) : ℝ≥0∞) / (2 ^ 1600 - ((p + n + 2 ^ 37 : ℕ) : ℝ≥0∞))
        ≤ 2 * ((p + n + 2 ^ 37 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1600 :=
          div_two_pow_sub_le _ (natCast_le_two_pow_1599 hx)
      _ = ((2 * (p + n + 2 ^ 37) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1600 := by push_cast; ring
      _ ≤ 2⁻¹ ^ 260 :=
          (natCast_mul_two_inv_pow_le (x := 2 * (p + n + 2 ^ 37)) (a := 252 + 1) (b := 1347)
            (c := 1600) ((Nat.mul_le_mul_left 2 hx).trans (pow_succ' 2 252).symm.le)
            (by norm_num)).trans
            (two_inv_pow_le_of_le (by norm_num))
  have hC : eCouple (verifierQueries + 1) M ≤ 2⁻¹ ^ 260 := by
    unfold eCouple
    have e1 : ((2 * (verifierQueries + 1) * 2 * M : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1600 ≤ 2⁻¹ ^ 261 := by
      refine (natCast_mul_two_inv_pow_le (x := 2 * (verifierQueries + 1) * 2 * M)
        (a := 16 + 252) (b := 1332) (c := 1600) ?_ (by norm_num)).trans
        (two_inv_pow_le_of_le (by norm_num))
      rw [hv]
      exact (Nat.mul_le_mul (by norm_num) hM).trans (pow_add 2 16 252).symm.le
    have e2 : ((((verifierQueries + 1) * M : ℕ) : ℝ≥0∞)) * 2⁻¹ ^ 576 ≤ 2⁻¹ ^ 261 := by
      refine (natCast_mul_two_inv_pow_le (x := (verifierQueries + 1) * M) (a := 14 + 252)
        (b := 310) (c := 576) ?_ (by norm_num)).trans (two_inv_pow_le_of_le (by norm_num))
      rw [hv]
      exact (Nat.mul_le_mul (by norm_num) hM).trans (pow_add 2 14 252).symm.le
    have hdiv : (M : ℝ≥0∞) / 2 ^ 576 = M * 2⁻¹ ^ 576 := by
      rw [div_eq_mul_inv, ENNReal.inv_pow]
    calc ((verifierQueries + 1 : ℕ) : ℝ≥0∞) * (2 * M / (2 ^ 1600 - (M : ℝ≥0∞)) + M / 2 ^ 576)
        ≤ ((verifierQueries + 1 : ℕ) : ℝ≥0∞) * (2 * (2 * M) * 2⁻¹ ^ 1600 + M * 2⁻¹ ^ 576) := by
          rw [hdiv]
          exact le_mul_of_le_left' (add_le_add
            (div_two_pow_sub_le _ (natCast_le_two_pow_1599 hM)) le_rfl)
      _ = ((2 * (verifierQueries + 1) * 2 * M : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1600 +
            (((verifierQueries + 1) * M : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 576 := by push_cast; ring
      _ ≤ 2⁻¹ ^ 261 + 2⁻¹ ^ 261 := add_le_add e1 e2
      _ = 2⁻¹ ^ 260 := by rw [two_inv_pow_eq_mul 260 1]; ring
  have hT : (n : ℝ≥0∞) * ((2⁻¹ ^ 128 + eCouple (verifierQueries + 1) M) / 2) ≤
      (n : ℝ≥0∞) / 2 * 2⁻¹ ^ 128 + n * 2⁻¹ ^ 260 := by
    rw [ENNReal.add_div, mul_add]
    refine add_le_add (le_of_eq ?_) (le_mul_of_le_left' (ENNReal.half_le_self.trans hC))
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  -- the sum
  have hsmall : (n : ℝ≥0∞) * 2⁻¹ ^ 258 + n * 2⁻¹ ^ 258 + n * 2⁻¹ ^ 258 + n * 2⁻¹ ^ 260 +
      n * 2⁻¹ ^ 260 ≤ n * 2⁻¹ ^ 256 := by
    rw [two_inv_pow_eq_mul 256 4, two_inv_pow_eq_mul 258 2]
    calc (n : ℝ≥0∞) * (2 ^ 2 * 2⁻¹ ^ (258 + 2)) + n * (2 ^ 2 * 2⁻¹ ^ (258 + 2)) +
          n * (2 ^ 2 * 2⁻¹ ^ (258 + 2)) + n * 2⁻¹ ^ 260 + n * 2⁻¹ ^ 260 =
          14 * (n : ℝ≥0∞) * 2⁻¹ ^ 260 := by ring
      _ ≤ 16 * (n : ℝ≥0∞) * 2⁻¹ ^ 260 := by gcongr; norm_num
      _ = n * (2 ^ 4 * 2⁻¹ ^ (256 + 4)) := by ring
  have e : presetProofBound k n p = (p : ℝ≥0∞) * 2⁻¹ ^ 256 + ((n : ℝ≥0∞) * pFlagAt n (p + n) +
      n * (p * (2 ^ 1088 + 1) / (2 ^ 1600 - ((p + n : ℕ) : ℝ≥0∞)))) +
      2 * k * pSeedRoot p n + ((n : ℝ≥0∞) * aDisc (p + n + 2 ^ 37) +
      n * ((2⁻¹ ^ 128 + eCouple (verifierQueries + 1) M) / 2)) := by
    unfold presetProofBound pFlagPreset
    rw [mul_add (n : ℝ≥0∞) (pFlagAt n (p + n)), mul_add (n : ℝ≥0∞) (aDisc _)]
  rw [e]
  calc _ ≤ (p : ℝ≥0∞) * 2⁻¹ ^ 256 + ((16 * (n : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 + 2 * n * 2⁻¹ ^ 256 +
          n * 2⁻¹ ^ 258 + n * 2⁻¹ ^ 258) + n * 2⁻¹ ^ 258) + 4 * k * p * 2⁻¹ ^ 256 +
          (n * 2⁻¹ ^ 260 + ((n : ℝ≥0∞) / 2 * 2⁻¹ ^ 128 + n * 2⁻¹ ^ 260)) :=
        add_le_add (add_le_add (add_le_add le_rfl (add_le_add hF hF')) hR) (add_le_add hA hT)
    _ = (n : ℝ≥0∞) / 2 * 2⁻¹ ^ 128 + 16 * (n : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 +
          (4 * k + 1) * p * 2⁻¹ ^ 256 + (2 * n * 2⁻¹ ^ 256 + ((n : ℝ≥0∞) * 2⁻¹ ^ 258 +
          n * 2⁻¹ ^ 258 + n * 2⁻¹ ^ 258 + n * 2⁻¹ ^ 260 + n * 2⁻¹ ^ 260)) := by ring
    _ ≤ (n : ℝ≥0∞) / 2 * 2⁻¹ ^ 128 + 16 * (n : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 +
          (4 * k + 1) * p * 2⁻¹ ^ 256 + (2 * n * 2⁻¹ ^ 256 + n * 2⁻¹ ^ 256) :=
        add_le_add le_rfl (add_le_add le_rfl hsmall)
    _ = _ := by ring

/-! ## The proof game's term in the work -/

/-- **The proof game's term in the work**: at a work `1 ≤ W ≤ 2^117`, `n ≤ 2W` half queries,
`4k + 1 ≤ 2^22` and `p ≤ 12 (2^23 + 2) (S + 952) W` preset edges with `S + 952 ≤ 2^65`, the
hypothesis's term over the bound against stored data is at most
`4W · 2^-128 + 256 · birthday W + 2^47 · storedData S W + W · 2^-190`. -/
theorem halvesTerm_le {W S k n p : ℕ} (hW1 : 1 ≤ W) (hW : W ≤ 2 ^ 117) (hn : n ≤ 2 * W)
    (hk : 4 * k + 1 ≤ 2 ^ 22) (hp : p ≤ 12 * (2 ^ 23 + 2) * (S + 952) * W)
    (hS : S + 952 ≤ 2 ^ 65) :
    2 * (2 * presetProofBound k n p + 2 * 2⁻¹ ^ 256) + 2⁻¹ ^ 200 ≤
      4 * (W : ℝ≥0∞) * 2⁻¹ ^ 128 + 256 * birthday W + 2 ^ 47 * storedData S W +
        W * 2⁻¹ ^ 190 := by
  have hp' : p ≤ 2 ^ 250 := by
    have h1 : 12 * (2 ^ 23 + 2) * (S + 952) * W ≤ 2 ^ 28 * 2 ^ 65 * 2 ^ 117 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hS) hW
    have h2 : (2 : ℕ) ^ 28 * 2 ^ 65 * 2 ^ 117 ≤ 2 ^ 250 := by norm_num
    omega
  have hn' : n ≤ 2 ^ 250 := by
    have : (2 : ℕ) ^ 118 ≤ 2 ^ 250 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  have h := presetProofBound_le k n p hn' hp'
  have hhalf : (n : ℝ≥0∞) / 2 ≤ W := by
    refine ENNReal.div_le_of_le_mul ?_
    exact_mod_cast (show n ≤ W * 2 by omega)
  set d : ℝ≥0∞ := 2⁻¹ ^ 256
  have h128 : (2 : ℝ≥0∞)⁻¹ ^ 128 = 2 ^ 128 * d := two_inv_pow_eq_mul 128 128
  have h200 : (2 : ℝ≥0∞)⁻¹ ^ 200 = 2 ^ 56 * d := two_inv_pow_eq_mul 200 56
  have h190 : (2 : ℝ≥0∞)⁻¹ ^ 190 = 2 ^ 66 * d := two_inv_pow_eq_mul 190 66
  -- the coefficients
  have key : 64 * n ^ 2 + 4 * ((4 * k + 1) * p) + 12 * n + 4 + 2 ^ 56 ≤
      256 * W ^ 2 + 2 ^ 47 * (25 * ((S + 512) * W)) + 2 ^ 66 * W := by
    have hnn : n ^ 2 ≤ 4 * W ^ 2 := by
      have := Nat.mul_le_mul hn hn
      nlinarith
    have hkp : (4 * k + 1) * p ≤ 2 ^ 22 * (12 * (2 ^ 23 + 2) * (S + 952) * W) :=
      Nat.mul_le_mul hk hp
    nlinarith
  have hbd : (W : ℝ≥0∞) ^ 2 * d ≤ birthday W := by
    unfold birthday
    gcongr
    exact le_self_add
  calc 2 * (2 * presetProofBound k n p + 2 * d) + 2⁻¹ ^ 200
      ≤ 2 * (2 * ((W : ℝ≥0∞) * 2⁻¹ ^ 128 + 16 * (n : ℝ≥0∞) ^ 2 * d + (4 * k + 1) * p * d +
          3 * n * d) + 2 * d) + 2⁻¹ ^ 200 := by
        gcongr
        exact h.trans (by gcongr)
    _ = 4 * (W : ℝ≥0∞) * 2⁻¹ ^ 128 +
          ((64 * n ^ 2 + 4 * ((4 * k + 1) * p) + 12 * n + 4 + 2 ^ 56 : ℕ) : ℝ≥0∞) * d := by
        rw [h200]
        push_cast
        ring
    _ ≤ 4 * (W : ℝ≥0∞) * 2⁻¹ ^ 128 +
          ((256 * W ^ 2 + 2 ^ 47 * (25 * ((S + 512) * W)) + 2 ^ 66 * W : ℕ) : ℝ≥0∞) * d := by
        gcongr
    _ = 4 * (W : ℝ≥0∞) * 2⁻¹ ^ 128 + 256 * ((W : ℝ≥0∞) ^ 2 * d) + 2 ^ 47 * storedData S W +
          W * 2⁻¹ ^ 190 := by
        rw [h190]
        unfold storedData
        push_cast
        ring
    _ ≤ _ := by gcongr

end Recursion.Bounded

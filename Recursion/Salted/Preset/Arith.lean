/-
  Recursion.Salted.Preset.Arith

  The arithmetic of the preset bounds: the sum of the bad event's terms is within
  `presetBadBound`, and the transferred collision and zero-testing bounds are within the
  hypothesis's.
-/

import Recursion.Salted.Preset.Bad

/-!
# The arithmetic

* **The fresh factor** is at most `1 + 2^-1000` after at most `2^590` edges (`fresh_le`).
* **The bad event's sum** (`badSum_le`): `P₀·2^-256 + e·stepBound P₀ e + P₀·2^-256·fresh e` is at
  most `presetBadBound P₀ e` for `P₀ + e ≤ 2^590`.
* **The comparison** (`presetBoundsWithinHypothesis`): at `P₀ = 6(S + 512)e`, twice the bad
  event's bound plus `2·2^-256` is at most the advice term with the terms `2e²·2^-512` left over
  (`twice_presetBadBound_le`), so twice the collision bound plus the bad event's bound, plus
  `2·2^-256`, is at most `collisionBound S e`, and twice the zero-testing bound plus the bad event's
  bound, plus `2·2^-256`, is at most `zeroTestBound δ S e`.
-/

namespace Recursion.Salted

open scoped ENNReal

/-! ## The fresh factor -/

theorem mul_two_pow_add_le {a b c : ℕ} (ha : a ≤ 2 ^ b) : a * 2 ^ c + a ≤ 2 ^ (b + c + 1) := by
  have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  calc a * 2 ^ c + a ≤ 2 ^ b * 2 ^ c + 2 ^ b * 2 ^ c :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ha) (ha.trans (Nat.le_mul_of_pos_right _ h1))
    _ = 2 ^ (b + c + 1) := by rw [pow_succ, pow_add]; ring

theorem fresh_le {e : ℕ} (he : e ≤ 2 ^ 590) : fresh e ≤ 1 + 2⁻¹ ^ 1000 := by
  have hnat : e * 2 ^ 1000 + e ≤ 2 ^ 1600 :=
    (mul_two_pow_add_le (c := 1000) he).trans
      (pow_le_pow_right₀ (by norm_num) (show 590 + 1000 + 1 ≤ 1600 by norm_num))
  have hM : (e : ℝ≥0∞) ≤ ((2 ^ 1600 - e : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1000 := by
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (two_pow_ne_zero _))
      (Or.inl (two_pow_ne_top _))]
    exact_mod_cast (show e * 2 ^ 1000 ≤ 2 ^ 1600 - e by omega)
  rw [fresh]
  refine ENNReal.div_le_of_le_mul ?_
  calc (2 : ℝ≥0∞) ^ 1600 = ((2 ^ 1600 - e : ℕ) : ℝ≥0∞) + e := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ((2 ^ 1600 - e : ℕ) : ℝ≥0∞) + ((2 ^ 1600 - e : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1000 :=
        add_le_add le_rfl hM
    _ = (1 + 2⁻¹ ^ 1000) * ((2 ^ 1600 - e : ℕ) : ℝ≥0∞) := by ring

theorem fresh_le_two {e : ℕ} (he : e ≤ 2 ^ 590) : fresh e ≤ 2 := by
  refine (fresh_le he).trans ?_
  rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num]
  exact add_le_add le_rfl (pow_le_one₀ (by simp) (ENNReal.inv_le_one.mpr (by norm_num)))

/-! ## The bad event's sum -/

theorem two_inv_pow_le {m n : ℕ} (h : m ≤ n) : (2⁻¹ : ℝ≥0∞) ^ n ≤ 2⁻¹ ^ m :=
  pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.mpr (by norm_num)) h

theorem two_pow_mul_two_inv_pow (n : ℕ) : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]

theorem badSum_le (P₀ e : ℕ) (h : P₀ + e ≤ 2 ^ 590) :
    P₀ * (2 ^ 256 : ℝ≥0∞)⁻¹ + (e : ℝ≥0∞) * stepBound P₀ e + P₀ * (2 ^ 256 : ℝ≥0∞)⁻¹ * fresh e ≤
      presetBadBound P₀ e := by
  have hf := fresh_le (e := e) (by omega)
  have hf2 := fresh_le_two (e := e) (by omega)
  set f := fresh e
  set t : ℝ≥0∞ := 2⁻¹ ^ 1000
  simp only [presetBadBound, stepBound, ENNReal.inv_pow]
  -- the terms in `2^-256`
  have h1 : (P₀ : ℝ≥0∞) * 2⁻¹ ^ 256 + P₀ * 2⁻¹ ^ 256 * f ≤ 2 * P₀ * (1 + t) * 2⁻¹ ^ 256 := by
    calc (P₀ : ℝ≥0∞) * 2⁻¹ ^ 256 + P₀ * 2⁻¹ ^ 256 * f
        ≤ P₀ * 2⁻¹ ^ 256 * (1 + t) + P₀ * 2⁻¹ ^ 256 * (1 + t) :=
          add_le_add (le_mul_of_one_le_right' le_self_add) (mul_le_mul' le_rfl hf)
      _ = 2 * P₀ * (1 + t) * 2⁻¹ ^ 256 := by ring
  -- the terms in `2^-1600`
  have h2 : (e : ℝ≥0∞) * ((P₀ : ℝ≥0∞) * 2⁻¹ ^ 1600 * f) ≤ e * 2⁻¹ ^ 760 := by
    refine mul_le_mul' le_rfl ?_
    have hP : (P₀ : ℝ≥0∞) ≤ 2 ^ 590 := by exact_mod_cast (show P₀ ≤ 2 ^ 590 by omega)
    calc (P₀ : ℝ≥0∞) * 2⁻¹ ^ 1600 * f ≤ 2 ^ 590 * 2⁻¹ ^ 1600 * 2 := by gcongr
      _ = 2 ^ 591 * 2⁻¹ ^ 1600 := by rw [mul_right_comm, ← pow_succ]
      _ = 2 ^ 591 * (2⁻¹ ^ 591 * 2⁻¹ ^ 1009) := by rw [← pow_add]
      _ = 2⁻¹ ^ 1009 := by rw [← mul_assoc, two_pow_mul_two_inv_pow, one_mul]
      _ ≤ 2⁻¹ ^ 760 := two_inv_pow_le (by norm_num)
  -- the terms in `2^-512`
  have hn : e * (P₀ + e + 1) * 2 ≤ 2 * e * P₀ + 7 * e ^ 2 := by
    nlinarith [Nat.le_mul_self e]
  have h3 : (e : ℝ≥0∞) * (((P₀ + e + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 512 * f) ≤
      (2 * e * P₀ + 7 * e ^ 2) * 2⁻¹ ^ 512 := by
    calc (e : ℝ≥0∞) * (((P₀ + e + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 512 * f)
        ≤ (e : ℝ≥0∞) * (((P₀ + e + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 512 * 2) := by gcongr
      _ = ((e * (P₀ + e + 1) * 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 512 := by push_cast; ring
      _ ≤ ((2 * e * P₀ + 7 * e ^ 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 512 := by gcongr
      _ = (2 * e * P₀ + 7 * e ^ 2) * 2⁻¹ ^ 512 := by push_cast; ring
  calc (P₀ : ℝ≥0∞) * 2⁻¹ ^ 256 +
        e * (((P₀ : ℝ≥0∞) * 2⁻¹ ^ 1600 + ((P₀ + e + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 512) * f) +
        P₀ * 2⁻¹ ^ 256 * f
      = ((P₀ : ℝ≥0∞) * 2⁻¹ ^ 256 + P₀ * 2⁻¹ ^ 256 * f) +
          (e * (((P₀ + e + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 512 * f)) +
          e * ((P₀ : ℝ≥0∞) * 2⁻¹ ^ 1600 * f) := by ring
    _ ≤ 2 * P₀ * (1 + t) * 2⁻¹ ^ 256 + (2 * e * P₀ + 7 * e ^ 2) * 2⁻¹ ^ 512 +
          e * 2⁻¹ ^ 760 := add_le_add (add_le_add h1 h3) h2

/-! ## The comparison with the hypothesis -/

/-- **Twice the bad event's bound**, at `P₀ = 6(S + 512)e`, plus `2·2^-256`, is within the advice
term. -/
theorem twice_presetBadBound_le (S e : ℕ) (hSe : (S + 512) * e ≤ 2 ^ 990) :
    2 * presetBadBound ((6 * (S + 512) * e : ℕ) : ℝ≥0∞) (e : ℝ≥0∞) + 2 * 2⁻¹ ^ 256 ≤
      adviceBound S e := by
  simp only [presetBadBound, adviceBound]
  set a : ℝ≥0∞ := 2⁻¹ ^ 256
  set c : ℝ≥0∞ := 2⁻¹ ^ 512
  set d : ℝ≥0∞ := 2⁻¹ ^ 760
  set t : ℝ≥0∞ := 2⁻¹ ^ 1000
  set E : ℝ≥0∞ := (e : ℝ≥0∞)
  set P : ℝ≥0∞ := ((6 * (S + 512) * e : ℕ) : ℝ≥0∞) with hP
  have hP' : P = 6 * ((S : ℝ≥0∞) + 512) * E := by rw [hP]; push_cast; rfl
  -- the term of the second fraction of the salt's root set
  have hPt : P * t ≤ 1 := by
    have hn : 6 * (S + 512) * e ≤ 2 ^ 1000 :=
      calc 6 * (S + 512) * e = 6 * ((S + 512) * e) := by ring
        _ ≤ 8 * 2 ^ 990 := Nat.mul_le_mul (by norm_num) hSe
        _ = 2 ^ 993 := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
        _ ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc P * t ≤ 2 ^ 1000 * t := by
          refine mul_le_mul' ?_ le_rfl
          rw [hP]
          exact_mod_cast hn
      _ = 1 := two_pow_mul_two_inv_pow 1000
  have hA : 4 * P * t * a + 2 * a ≤ 6 * a := by
    calc 4 * P * t * a + 2 * a = 4 * (P * t) * a + 2 * a := by ring
      _ ≤ 4 * 1 * a + 2 * a := by gcongr
      _ = 6 * a := by ring
  -- the inverse power below the capacity term
  have hB : 2 * E * d ≤ 2 * E ^ 2 * c := by
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · simp [E, h0]
    have h1 : (1 : ℝ≥0∞) ≤ E := by simp only [E]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hpos.ne'
    calc 2 * E * d ≤ 2 * E * c := by gcongr; exact two_inv_pow_le (by norm_num)
      _ ≤ 2 * E * (E * c) := by gcongr; exact le_mul_of_one_le_left' h1
      _ = 2 * E ^ 2 * c := by ring
  calc 2 * (2 * P * (1 + t) * a + (2 * E * P + 7 * E ^ 2) * c + E * d) + 2 * a
      = 4 * P * a + (4 * P * t * a + 2 * a) + (4 * E * P * c + 14 * E ^ 2 * c + 2 * E * d) := by
        ring
    _ ≤ 4 * P * a + 6 * a + (4 * E * P * c + 14 * E ^ 2 * c + 2 * E ^ 2 * c) := by gcongr
    _ = (24 * (S + 512) * E + 6) * a + (24 * (S + 512) + 16) * E ^ 2 * c := by
        rw [hP']
        ring

/-- **The transferred collision and zero-testing bounds are within the hypothesis's.** -/
theorem presetBoundsWithinHypothesis : PresetBoundsWithinHypothesis := by
  intro S e hSe
  have h := twice_presetBadBound_le S e hSe
  refine ⟨?_, fun δ ↦ ?_⟩
  · calc 2 * (idealCollisionBound (e : ℝ≥0∞) +
            presetBadBound ((6 * (S + 512) * e : ℕ) : ℝ≥0∞) (e : ℝ≥0∞)) + 2 * 2⁻¹ ^ 256
        = 2 * idealCollisionBound (e : ℝ≥0∞) +
            (2 * presetBadBound ((6 * (S + 512) * e : ℕ) : ℝ≥0∞) (e : ℝ≥0∞) +
              2 * 2⁻¹ ^ 256) := by ring
      _ ≤ 2 * idealCollisionBound (e : ℝ≥0∞) + adviceBound S e := add_le_add le_rfl h
      _ = collisionBound S e := by
          simp only [idealCollisionBound, collisionBound]
          ring
  · calc 2 * (idealZeroTestBound δ (e : ℝ≥0∞) +
            presetBadBound ((6 * (S + 512) * e : ℕ) : ℝ≥0∞) (e : ℝ≥0∞)) + 2 * 2⁻¹ ^ 256
        = 2 * idealZeroTestBound δ (e : ℝ≥0∞) +
            (2 * presetBadBound ((6 * (S + 512) * e : ℕ) : ℝ≥0∞) (e : ℝ≥0∞) +
              2 * 2⁻¹ ^ 256) := by ring
      _ ≤ 2 * idealZeroTestBound δ (e : ℝ≥0∞) + adviceBound S e := add_le_add le_rfl h
      _ = zeroTestBound δ S e := by
          simp only [idealZeroTestBound, zeroTestBound]
          ring

end Recursion.Salted

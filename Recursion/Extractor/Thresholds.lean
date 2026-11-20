/-
  Recursion.Extractor.Thresholds

  The deployed thresholds separate: at every level of every admissible shape, `A_i ≥ 2^κ_i + 1`
  and `t_i < A_i`.
-/

module

public import RecursionStatement.Erasure
public import Recursion.Doom.WhirList
public import LeanVM.Protocol.Whir.Params.Deployed

/-!
# The thresholds separate

**`A_i ≥ 2^κ_i + 1`** at every level code: the threshold is past the Guruswami–Sudan bound,
`(2^κ − 1)·2^(κ+R) < A²` (`two_pow_mul_lt_thr_sq`), and with `κ ≥ 1` and `R ≥ 1` the left side is
at least `2^(2κ)`.

**`t_i < A_i`** at every level of every admissible shape: every level's certificate checks
(leanVM's `shapeOK_all`, `chkLevels`), so the level's code is its certificate's and its threshold is
at least the certificate's lower end `thrLo` (`thrLo_le`); and `t_i < thrLo` is checked over the
query table and the certificate table by kernel evaluation (`queriesBelow_table`).

Together, **`thresholdsSeparate`**: the statement `ThresholdsSeparate` holds.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params

@[expose] public section

/-- `A > 2^κ` at every level code. -/
theorem two_pow_add_one_le_thr (P : LevelCode) : 2 ^ P.κ + 1 ≤ P.thr := by
  have h := Recursion.Doom.two_pow_mul_lt_thr_sq P
  have hκ := P.hκ
  have hR := P.hR
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ P.κ = a + 2 := ⟨2 ^ P.κ - 2, by
    have : 2 ≤ 2 ^ P.κ := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ P.κ := Nat.pow_le_pow_right (by norm_num) hκ
    omega⟩
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ P.R = b + 2 := ⟨2 ^ P.R - 2, by
    have : 2 ≤ 2 ^ P.R := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ P.R := Nat.pow_le_pow_right (by norm_num) hR
    omega⟩
  rw [pow_add, ha, hb, show a + 2 - 1 = a + 1 by omega] at h
  rw [ha]
  by_contra hlt
  have hle : P.thr ≤ a + 2 := by omega
  have h1 := Nat.mul_le_mul hle hle
  have h2 : (a + 2) * (a + 2) ≤ (a + 1) * ((a + 2) * 2) := by nlinarith
  have h3 : (a + 1) * ((a + 2) * 2) ≤ (a + 1) * ((a + 2) * (b + 2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  omega

/-- Every query count of the levels from `i` is below its certificate's `thrLo`. -/
def queriesBelow (cs : ℕ → Cert) : ℕ → List Whir.Level → Bool
  | _, [] => true
  | i, l :: rest => decide (l.queries < (cs i).thrLo) && queriesBelow cs (i + 1) rest

theorem queriesBelow_at {cs : ℕ → Cert} : ∀ (levels : List Whir.Level) (i : ℕ),
    queriesBelow cs i levels = true → ∀ k lv, levels[k]? = some lv →
      lv.queries < (cs (i + k)).thrLo
  | [], _, _, _, _, hk => by simp at hk
  | l :: rest, i, h, k, lv, hk => by
    simp only [queriesBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases k with _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact h.1
    · have := queriesBelow_at rest (i + 1) h.2 k lv (by simpa using hk)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this

/-- **The query counts are below the certificates' lower thresholds**, at every admissible shape
(kernel evaluation). -/
theorem queriesBelow_table : ∀ μ < 31, ∀ R < 5,
    queriesBelow (certOf μ R) 0 ((Whir.ladder μ R).getD []) = true := by
  decide +kernel

/-- Every level's certificate of a checked ladder checks. -/
theorem chkLevels_ok {B μ : ℕ} {cs : ℕ → Cert} : ∀ (levels : List Whir.Level) (i pre : ℕ),
    chkLevels B μ cs i pre levels = true → ∀ k lv, levels[k]? = some lv → (cs (i + k)).OK
  | [], _, _, _, _, _, hk => by simp at hk
  | [l], i, pre, h, k, lv, hk => by
    rcases k with _ | k
    · exact chkLevels_head h
    · simp at hk
  | l :: l' :: rest, i, pre, h, k, lv, hk => by
    rcases k with _ | k
    · exact chkLevels_head h
    · simp only [chkLevels, Bool.and_eq_true] at h
      have := chkLevels_ok (l' :: rest) (i + 1) (pre + l.fold) h.2 k lv (by simpa using hk)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this

/-- **The deployed thresholds separate.** -/
theorem thresholdsSeparate : ThresholdsSeparate := by
  intro μ R levels hlad i level hlv
  have hadm : Whir.Admissible μ R := by
    by_contra hn
    simp [Whir.ladder, hn] at hlad
  have hμ : μ < 31 := by have := hadm.2.1; unfold Whir.maxLogStack at this; omega
  have hR : R < 5 := by have := hadm.2.2.2; omega
  refine ⟨two_pow_add_one_le_thr _, ?_⟩
  have hok := shapeOK_all μ hμ R hR hadm
  rw [shapeOK, hlad] at hok
  simp only [Bool.and_eq_true] at hok
  have hc := chkLevels_ok levels 0 0 hok.1 i level hlv
  rw [Nat.zero_add] at hc
  have hq := queriesBelow_at levels 0 (by simpa [hlad] using queriesBelow_table μ hμ R hR) i
    level hlv
  rw [Nat.zero_add] at hq
  rw [deployedCodes, codesOf, mkCode_eq hc]
  exact lt_of_lt_of_le hq (Cert.thrLo_le hc)

end
end Recursion

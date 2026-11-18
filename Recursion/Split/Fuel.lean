/-
  Recursion.Split.Fuel

  A group the derived log follows to an escape escapes on the tables within `groupStates` states.
-/

module

public import Recursion.Split.AnyTest

/-!
# Groups fit in `groupStates` states

leanVM's group value (`gv`, `gv1`, `term`) follows the squeezes a log answers and then averages
over uniform challenges; the trials follow a group on a total permutation with a fuel of squeezes
(`grpF`, `grp1F`, `termF`). On a log whose permutation answers are the permutation's, a value of
at least one carries over (`termF_of_term`) when the fuel covers the program's cost in quarters,
a sample costing four (`VerifierProgram.CostLE`): an escape probability of one is an escape on
every challenge, so also on the permutation's (`one_le_child`). leanVM's verifier costs
`leanVmCost ≤ 4 · verifierQueries` (`leanVmCost_le`), at every node after a statement's root
(`costLE_after`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

@[expose] public section

attribute [local irreducible] instFintypeDigest instFintypeKState

theorem leanVmCost_le : leanVmCost ≤ 4 * verifierQueries := by
  have h := leanVmQueryBound_eq
  simp only [leanVmQueryBound] at h
  rw [show verifierQueries = 12674 from rfl]
  omega

/-- The program at a later history costs no more. -/
theorem costLE_after {α : Type} {ht : ℕ} :
    ∀ (P : VerifierProgram α) (h : List Ev) {n : ℕ} {p : VerifierProgram α},
      P.CostLE ht n → P.after h = some p → p.CostLE ht n
  | P, [], n, p, hc, ha => by simp [VerifierProgram.after] at ha; rw [← ha]; exact hc
  | .read k, .read x :: es, n, p, hc, ha => by
    simp only [VerifierProgram.after] at ha
    exact (costLE_after (k x) es (hc.2 x) ha).mono (Nat.sub_le _ _) fun _ h ↦ h
  | .sample k, .sample c :: es, n, p, hc, ha => by
    simp only [VerifierProgram.after] at ha
    exact (costLE_after (k c) es (hc.2 c) ha).mono (Nat.sub_le _ _) fun _ h ↦ h
  | .grind b k, .grind b' :: es, n, p, hc, ha => by
    simp only [VerifierProgram.after] at ha
    split at ha
    · exact (costLE_after k es hc.2 ha).mono (Nat.sub_le _ _) fun _ h ↦ h
    · cases ha
  | .commit h₁ w k, .commit h' w' _ :: es, n, p, hc, ha => by
    simp only [VerifierProgram.after] at ha
    split at ha
    · exact (costLE_after k es hc.2.2 ha).mono (Nat.sub_le _ _) fun _ h ↦ h
    · cases ha
  | .query i ps k, .query rows :: es, n, p, hc, ha => by
    simp only [VerifierProgram.after] at ha
    exact (costLE_after (k rows) es (hc.2 rows) ha).mono (Nat.sub_le _ _) fun _ h ↦ h
  | .ret _, _ :: _, _, _, _, ha => by simp [VerifierProgram.after] at ha
  | .fail, _ :: _, _, _, _, ha => by simp [VerifierProgram.after] at ha
  | .read _, .sample _ :: _, _, _, _, ha | .read _, .grind _ :: _, _, _, _, ha
  | .read _, .commit _ _ _ :: _, _, _, _, ha | .read _, .query _ :: _, _, _, _, ha
  | .sample _, .read _ :: _, _, _, _, ha | .sample _, .grind _ :: _, _, _, _, ha
  | .sample _, .commit _ _ _ :: _, _, _, _, ha | .sample _, .query _ :: _, _, _, _, ha
  | .grind _ _, .read _ :: _, _, _, _, ha | .grind _ _, .sample _ :: _, _, _, _, ha
  | .grind _ _, .commit _ _ _ :: _, _, _, _, ha | .grind _ _, .query _ :: _, _, _, _, ha
  | .commit _ _ _, .read _ :: _, _, _, _, ha | .commit _ _ _, .sample _ :: _, _, _, _, ha
  | .commit _ _ _, .grind _ :: _, _, _, _, ha | .commit _ _ _, .query _ :: _, _, _, _, ha
  | .query _ _ _, .read _ :: _, _, _, _, ha | .query _ _ _, .sample _ :: _, _, _, _, ha
  | .query _ _ _, .grind _ :: _, _, _, _, ha | .query _ _ _, .commit _ _ _ :: _, _, _, _, ha => by
    simp [VerifierProgram.after] at ha

/-- An average of values at most one that is at least one has every value at least one. -/
theorem one_le_of_avg {f : E → ℝ≥0∞} (hf : ∀ c, f c ≤ 1)
    (h : 1 ≤ (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ c, f c) (c₀ : E) : 1 ≤ f c₀ := by
  by_contra hlt
  rw [not_le] at hlt
  have hcard : (Fintype.card E : ℝ≥0∞) ≠ 0 := by simp
  have hcard' : (Fintype.card E : ℝ≥0∞) ≠ ⊤ := by simp
  have hsum : ∑ c, f c < Fintype.card E := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
    have hrest : ∑ c ∈ Finset.univ.erase c₀, f c ≤ ((Finset.univ.erase c₀).card : ℝ≥0∞) := by
      calc ∑ c ∈ Finset.univ.erase c₀, f c ≤ ∑ _c ∈ Finset.univ.erase c₀, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun c _ ↦ hf c
        _ = _ := by simp
    have hcard_eq : (Fintype.card E : ℝ≥0∞) = 1 + ((Finset.univ.erase c₀).card : ℝ≥0∞) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have : 1 ≤ Fintype.card E := Fintype.card_pos
      rw [← Nat.cast_one, ← Nat.cast_add]
      congr 1; omega
    rw [hcard_eq]
    exact ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hrest)
      hlt hrest
  have hmul : (Fintype.card E : ℝ≥0∞) * ((Fintype.card E : ℝ≥0∞)⁻¹ * ∑ c, f c) = ∑ c, f c := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel hcard hcard', one_mul]
  have : (Fintype.card E : ℝ≥0∞) * 1 ≤
      (Fintype.card E : ℝ≥0∞) * ((Fintype.card E : ℝ≥0∞)⁻¹ * ∑ c, f c) := by gcongr
  rw [mul_one, hmul] at this
  exact absurd this (not_le.mpr hsum)

theorem ind_eq_one_or_zero (p : Prop) : ind p = 1 ∨ ind p = 0 := by
  by_cases hp : p
  · exact Or.inl (ind_of hp)
  · exact Or.inr (ind_of_not hp)

theorem powF_eq_one_or_zero (pw : Option (ℕ × E)) (u : KeccakState) :
    powF pw u = 1 ∨ powF pw u = 0 := by
  rcases pw with _ | ⟨b, n⟩
  · exact Or.inl rfl
  · exact ind_eq_one_or_zero _

variable (D : List Ev → Prop) (F : KeccakState → KeccakState)

/-- **An escape probability of one is an escape on every path** within the program's cost. -/
theorem one_le_child {ht : ℕ} :
    ∀ (p : VerifierProgram Bool) (n c : ℕ) (d : KeccakState) (h : List Ev), p.CostLE ht c →
      c ≤ 4 * n → 1 ≤ esc D h p → 1 ≤ grpF D F p n d h
  | .sample k, n, c, d, h, hc, hn, he => by
    obtain ⟨h4, hk⟩ := hc
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [esc_sample] at he
    have hchild := one_le_of_avg (fun c ↦ esc_le_one D _ _) he (challengeOf (F (sqIn d)))
    simp only [grpF]
    exact one_le_child (k _) n' (c - 4) _ _ (hk _) (by omega) hchild
  | .query i ps k, n, c, d, h, hc, hn, he => by
    simp only [grpF]
    rw [esc_query] at he
    split at he
    · rename_i rows hrows
      simp only [hrows]
      exact one_le_child (k rows) n (c - _) d _ (hc.2 rows) (by omega) he
    · simp at he
  | .ret a, _, _, _, h, _, _, he => by simpa [grpF] using he
  | .fail, _, _, _, h, _, _, he => by simpa [grpF] using he
  | .read k, _, _, _, h, _, _, he => by simpa [grpF] using he
  | .grind b k, _, _, _, h, _, _, he => by simpa [grpF] using he
  | .commit ht w k, _, _, _, h, _, _, he => by simpa [grpF] using he

variable (ℓ : Log) (hℓ : ∀ s u, lookF ℓ s = some u → u = F s)
include hℓ

/-- **A group the log follows to an escape escapes on the permutation**, within the program's
cost. -/
theorem grpF_of_gv {ht : ℕ} :
    ∀ (p : VerifierProgram Bool) (n c : ℕ) (d : KeccakState) (h : List Ev), p.CostLE ht c →
      c ≤ 4 * n → 1 ≤ gv D ℓ d h p → 1 ≤ grpF D F p n d h
  | .sample k, n, c, d, h, hc, hn, he => by
    obtain ⟨h4, hk⟩ := hc
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [gv] at he
    simp only [grpF]
    split at he
    · rename_i u hu
      rw [hℓ _ _ hu] at he
      exact grpF_of_gv (k _) n' (c - 4) _ _ (hk _) (by omega) he
    · exact one_le_child D F (.sample k) (n' + 1) c d h ⟨h4, hk⟩ hn he
  | .query i ps k, n, c, d, h, hc, hn, he => by
    simp only [gv] at he
    simp only [grpF]
    split at he
    · rename_i rows hrows
      simp only [hrows]
      exact grpF_of_gv (k rows) n (c - _) d _ (hc.2 rows) (by omega) he
    · simp at he
  | .ret a, _, _, _, h, _, _, he => by simpa [gv, grpF] using he
  | .fail, _, _, _, h, _, _, he => by simpa [gv, grpF] using he
  | .read k, _, _, _, h, _, _, he => by simpa [gv, grpF] using he
  | .grind b k, _, _, _, h, _, _, he => by simpa [gv, grpF] using he
  | .commit ht w k, _, _, _, h, _, _, he => by simpa [gv, grpF] using he

theorem grp1F_of_gv1 {ht : ℕ} :
    ∀ (p : VerifierProgram Bool) (n c : ℕ) (u : KeccakState) (h : List Ev), p.CostLE ht c →
      c ≤ 4 * (n + 1) → 1 ≤ gv1 D ℓ u h p → 1 ≤ grp1F D F p n u h
  | .sample k, n, c, u, h, hc, hn, he => by
    simp only [gv1] at he
    simp only [grp1F]
    exact grpF_of_gv D F ℓ hℓ (k _) n (c - 4) _ _ (hc.2 _) (by omega) he
  | .query i ps k, n, c, u, h, hc, hn, he => by
    simp only [gv1] at he
    simp only [grp1F]
    split at he
    · rename_i rows hrows
      simp only [hrows]
      exact grp1F_of_gv1 (k rows) n (c - _) u _ (hc.2 rows) (by omega) he
    · simp at he
  | .ret a, _, _, _, h, _, _, he => by simpa [gv1, grp1F] using he
  | .fail, _, _, _, h, _, _, he => by simpa [gv1, grp1F] using he
  | .read k, _, _, _, h, _, _, he => by simpa [gv1, grp1F] using he
  | .grind b k, _, _, _, h, _, _, he => by simpa [gv1, grp1F] using he
  | .commit ht w k, _, _, _, h, _, _, he => by simpa [gv1, grp1F] using he

/-- **A record of term at least one hits on the permutation within `groupStates` states**, when
its node costs at most `4 · verifierQueries`. -/
theorem termF_of_term {ht c : ℕ} (κ : Compile.Rom.Shape) (u : KeccakState)
    (hcost : ∀ h p, (κ = .sq h p ∨ ∃ pw, κ = .st h p pw) → p.CostLE ht c)
    (hc : c ≤ 4 * verifierQueries) (h1 : 1 ≤ term D ℓ (κ, u)) :
    1 ≤ termF D F groupStates (κ, u) := by
  rcases κ with _ | ⟨h, p, pw⟩ | ⟨h, p⟩
  · simp [term] at h1
  · simp only [term] at h1
    simp only [termF, groupStates, Nat.add_sub_cancel]
    rcases ind_eq_one_or_zero (D h) with hD | hD <;> rw [hD] at h1 ⊢
    · rcases powF_eq_one_or_zero pw u with hpw | hpw <;> rw [hpw] at h1 ⊢
      · rw [one_mul, one_mul] at h1 ⊢
        exact grpF_of_gv D F ℓ hℓ p _ c u h (hcost h p (Or.inr ⟨pw, rfl⟩)) hc h1
      · simp at h1
    · simp at h1
  · simp only [term] at h1
    simp only [termF, groupStates, Nat.add_sub_cancel]
    rcases ind_eq_one_or_zero (D h) with hD | hD <;> rw [hD] at h1 ⊢
    · rw [one_mul] at h1 ⊢
      exact grp1F_of_gv1 D F ℓ hℓ p _ c u h (hcost h p (Or.inl rfl)) (by omega) h1
    · simp at h1

end
end Recursion.Split

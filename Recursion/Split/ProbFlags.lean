/-
  Recursion.Split.ProbFlags

  The flags of the main log have probability at most `eOrd n`.
-/

module

public import Recursion.Split.ProbEngine

/-!
# The flags

A bad step is a new half query whose answer lies in its full set, or whose `cap8` or `laneDigest`
lies in its capacity or digest set (`BadStep`). The proof reads only that form, that the three
sets are functions of the log before the step and of the query, and their sizes
(`length_fullSet_le`, `length_capSet_le`, `length_digSet_le`).

**One step** (`sum_ext_badStep_le`). The answer of a new query is uniform on its fresh answers,
of which there are at least `2^1600 - |ℓ|` (`sum_ext_le_of_fresh`). At most `|ℓ|` states are in
the full set, at most `(2|ℓ| + 1) 2^1088` have their `cap8` in the capacity set and at most
`(8|ℓ| + 1) 2^1344` their `laneDigest` in the digest set (a projection to `b` bits has fibres of
`2^(1600 - b)` states). The step is bad on at most `pFlag |ℓ|` of the completions of `ℓ`.

**The main log** (`flags_le`). The main log is the adversary's log followed by the referee's half
queries. The step engine runs on the adversary with the referee's bad steps as its terminal event,
and the terminal event is the step engine on the referee from the adversary's final log. With at
most `n = Q + 2m` steps, for a referee of at most `m` calls, each at most `pFlag n`, the flags
have probability at most `n · pFlag n ≤ eOrd n` (`mul_pFlag_le`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-- The bound on one step's flags read on a log of `n` entries, the answer fresh after `m`. -/
noncomputable def pFlagAt (n m : ℕ) : ℝ≥0∞ :=
  (n + (2 * n + 1) * 2 ^ 1088 + (8 * n + 1) * 2 ^ 1344) / (2 ^ 1600 - m)

/-- The bound on one step's flags after `n` half queries. -/
noncomputable def pFlag (n : ℕ) : ℝ≥0∞ := pFlagAt n n

theorem pow_inv_mul_pow {k m : ℕ} (hk : k ≤ m) :
    ((2 : ℝ≥0∞) ^ k)⁻¹ * 2 ^ m = 2 ^ (m - k) := by
  have h : (2 : ℝ≥0∞) ^ m = 2 ^ (m - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [h, mul_comm (2 ^ (m - k)), ← mul_assoc,
    ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    one_mul]

theorem le_pow_of_div_le {a : ℝ≥0∞} {k : ℕ} (hk : k ≤ 1600)
    (h : a / 2 ^ 1600 ≤ ((2 : ℝ≥0∞) ^ k)⁻¹) : a ≤ 2 ^ (1600 - k) := by
  rw [ENNReal.div_le_iff (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    pow_inv_mul_pow hk] at h
  exact h

/-- A uniform state has a given `cap8` on at most `2^1088` states. -/
theorem sum_cap8_le' (c : List UInt64) : ∑ u : KeccakState, ind (cap8 u = c) ≤ 2 ^ 1088 := by
  have := le_pow_of_div_le (k := 512) (by norm_num) (sum_cap8_le c)
  rwa [show 1600 - 512 = 1088 by norm_num] at this

/-- A uniform state has a given `laneDigest` on at most `2^1344` states. -/
theorem sum_laneDigest_le' (d : Digest) : ∑ u : KeccakState, ind (laneDigest u = d) ≤ 2 ^ 1344 := by
  have := le_pow_of_div_le (k := 256) (by norm_num) (sum_laneDigest_le d)
  rwa [show 1600 - 256 = 1344 by norm_num] at this

theorem sum_id_le (x : KeccakState) : ∑ u : KeccakState, ind (id u = x) ≤ 1 :=
  sum_ind_le_one fun _ _ hu hu' ↦ hu.trans hu'.symm

/-- **A new query's answer lands in a set of states** on at most its count over the fresh answers
of the completions. -/
theorem sum_ext_new_le (ℓ : SplitLog) (q : HalfQuery) (bad : KeccakState → Prop) (b : ℝ≥0∞)
    (hb : ∑ y, ind (bad y) ≤ b) :
    ∑ T ∈ ext ℓ, ind (IsNew ℓ q ∧ bad (T.ans q)) ≤ b / (2 ^ 1600 - ℓ.length) * (ext ℓ).card := by
  by_cases hq : IsNew ℓ q
  swap
  · rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not fun h ↦ hq h.1]
    exact zero_le
  calc ∑ T ∈ ext ℓ, ind (IsNew ℓ q ∧ bad (T.ans q)) = ∑ T ∈ ext ℓ, ind (bad (T.ans q)) :=
        Finset.sum_congr rfl fun T _ ↦ by simp only [hq, true_and]
    _ ≤ (∑ y ∈ freshAns ℓ q, ind (bad y)) / (freshAns ℓ q).card * (ext ℓ).card :=
        sum_ext_le_of_fresh hq _ _ fun y _ ↦ le_of_eq (by
          rw [Finset.sum_congr rfl fun T hT ↦ by rw [(mem_ext_append.mp hT).2], Finset.sum_const,
            nsmul_eq_mul, mul_comm])
    _ ≤ b / (2 ^ 1600 - ℓ.length) * (ext ℓ).card :=
        mul_le_mul_left (ENNReal.div_le_div
          ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hb)
          (card_freshAns_ge' ℓ q)) _

/-- **The flags of one step**, read on a log `ℓ'` of a new query after `ℓ`, are raised on at most
`pFlagAt |ℓ'| |ℓ|` of the completions of `ℓ`. -/
theorem sum_ext_badStep_le (named : Bytes → Bytes) (ℓ' ℓ : SplitLog) (q : HalfQuery) :
    ∑ T ∈ ext ℓ, ind (IsNew ℓ q ∧ BadStep named ℓ' (q, T.ans q)) ≤
      pFlagAt ℓ'.length ℓ.length * (ext ℓ).card := by
  let bad : KeccakState → Prop := fun y ↦
    IsNew ℓ' q ∧ (y ∈ fullSet ℓ' q ∨ cap8 y ∈ capSet ℓ' q ∨ laneDigest y ∈ digSet named ℓ' q)
  have hcount : ∑ y, ind (bad y) ≤
      ℓ'.length + (2 * ℓ'.length + 1) * 2 ^ 1088 + (8 * ℓ'.length + 1) * 2 ^ 1344 := by
    calc ∑ y, ind (bad y)
        ≤ ∑ y, (ind (id y ∈ fullSet ℓ' q) +
            (ind (cap8 y ∈ capSet ℓ' q) + ind (laneDigest y ∈ digSet named ℓ' q))) := by
          gcongr with y
          exact (ind_mono fun h ↦ h.2).trans
            ((ind_or_le _ _).trans (add_le_add le_rfl (ind_or_le _ _)))
      _ = ∑ y, ind (id y ∈ fullSet ℓ' q) + (∑ y, ind (cap8 y ∈ capSet ℓ' q) +
            ∑ y, ind (laneDigest y ∈ digSet named ℓ' q)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (fullSet ℓ' q).length * 1 + ((capSet ℓ' q).length * 2 ^ 1088 +
            (digSet named ℓ' q).length * 2 ^ 1344) :=
          add_le_add (sum_ind_mem_le' id _ 1 sum_id_le)
            (add_le_add (sum_ind_mem_le' cap8 _ _ sum_cap8_le')
              (sum_ind_mem_le' laneDigest _ _ sum_laneDigest_le'))
      _ ≤ ℓ'.length + (2 * ℓ'.length + 1) * 2 ^ 1088 + (8 * ℓ'.length + 1) * 2 ^ 1344 := by
          rw [mul_one, ← add_assoc]
          have h1 : ((fullSet ℓ' q).length : ℝ≥0∞) ≤ ℓ'.length := by
            exact_mod_cast length_fullSet_le ℓ' q
          have h2 : ((capSet ℓ' q).length : ℝ≥0∞) ≤ 2 * ℓ'.length + 1 := by
            exact_mod_cast length_capSet_le ℓ' q
          have h3 : ((digSet named ℓ' q).length : ℝ≥0∞) ≤ 8 * ℓ'.length + 1 := by
            exact_mod_cast length_digSet_le named ℓ' q
          gcongr
  exact sum_ext_new_le ℓ q bad _ hcount

theorem pFlagAt_mono {a b c d : ℕ} (h : a ≤ b) (h' : c ≤ d) : pFlagAt a c ≤ pFlagAt b d := by
  unfold pFlagAt
  have h₁ : (a : ℝ≥0∞) ≤ b := by exact_mod_cast h
  have h₂ : (c : ℝ≥0∞) ≤ d := by exact_mod_cast h'
  exact ENNReal.div_le_div (by gcongr) (tsub_le_tsub_left h₂ _)

theorem pFlag_mono {a b : ℕ} (h : a ≤ b) : pFlag a ≤ pFlag b := pFlagAt_mono h h

/-- **`n` steps of flags cost at most `eOrd n`.** -/
theorem mul_pFlag_le (n : ℕ) : (n : ℝ≥0∞) * pFlag n ≤ eOrd n := by
  have hX : (2 : ℝ≥0∞) ^ 1600 * (2 ^ 512)⁻¹ = 2 ^ 1088 := by
    rw [mul_comm, pow_inv_mul_pow (by norm_num)]
  have hY : (2 : ℝ≥0∞) ^ 1600 * (2 ^ 256)⁻¹ = 2 ^ 1344 := by
    rw [mul_comm, pow_inv_mul_pow (by norm_num)]
  unfold pFlag pFlagAt eOrd
  simp only [div_eq_mul_inv]
  generalize ((2 : ℝ≥0∞) ^ 1600 - n)⁻¹ = D
  generalize (2 : ℝ≥0∞) ^ 1600 = N at hX hY ⊢
  generalize ((2 : ℝ≥0∞) ^ 512)⁻¹ = P at hX ⊢
  generalize ((2 : ℝ≥0∞) ^ 256)⁻¹ = R at hY ⊢
  generalize (2 : ℝ≥0∞) ^ 1088 = X at hX ⊢
  generalize (2 : ℝ≥0∞) ^ 1344 = Y at hY ⊢
  generalize (n : ℝ≥0∞) = m
  subst hX hY
  have h1 : m ^ 2 ≤ 2 * m ^ 2 := by rw [two_mul]; exact le_self_add
  have h2 : 2 * m ^ 2 + m ≤ 3 * m ^ 2 + 2 * m :=
    add_le_add (by gcongr; norm_num) (by rw [two_mul]; exact le_self_add)
  calc m * ((m + (2 * m + 1) * (N * P) + (8 * m + 1) * (N * R)) * D)
      = (m ^ 2 + (2 * m ^ 2 + m) * (N * P) + (8 * m ^ 2 + m) * (N * R)) * D := by ring
    _ ≤ (2 * m ^ 2 + (3 * m ^ 2 + 2 * m) * (N * P) + (8 * m ^ 2 + m) * (N * R)) * D := by
        gcongr
    _ = 2 * m ^ 2 * D + N * D * ((3 * m ^ 2 + 2 * m) * P + (8 * m ^ 2 + m) * R) := by ring

/-- A flag of a log is a bad step of it. -/
theorem stepEv_of_flags (named : Bytes → Bytes) (T : Tables) {L : SplitLog} (h : Flags named L) :
    StepEv (fun ℓ e _ ↦ BadStep named ℓ e) T 0 L := by
  obtain ⟨j, hj, hb⟩ := h
  exact ⟨j, L[j], Nat.zero_le _, List.getElem?_eq_getElem hj, hb⟩

/-- **The flags of the main log** have probability at most `eOrd n`, for an adversary and a
referee of at most `m z` calls on its output `z`, the adversary's half queries and `2 m z`
together at most `n` on every run. -/
theorem flags_le (named : Bytes → Bytes) {β : Type} (A : OracleComp SplitOracles β) (n : ℕ)
    (m : β → ℕ) (hA : QueryCostThenAtMost A halfCost (fun z ↦ 2 * m z) n)
    (ref : β → SplitLog → OracleComp PSpec Unit) (hR : ∀ z ℓA, IsTotalQueryBound (ref z ℓA) (m z)) :
    Pr{let r ← splitExperiment A}[Flags named (mainLog r.1 (ref r.2.1 r.2.2) r.2.2)] ≤ eOrd n := by
  have hS : ∀ (ℓ : SplitLog) (q : HalfQuery), ℓ.length < n →
      ∑ T ∈ ext ℓ, ind (BadStep named ℓ (q, T.ans q)) ≤ pFlag n * (ext ℓ).card :=
    fun ℓ q hℓ ↦ (Finset.sum_le_sum fun T _ ↦ ind_mono fun h ↦ ⟨h.1, h⟩).trans
      ((sum_ext_badStep_le named ℓ ℓ q).trans (by gcongr; exact pFlag_mono hℓ.le))
  have h := sum_ext_mainLog_le A n m hA ref hR [] (fun ℓ e _ ↦ BadStep named ℓ e)
    (fun _ ℓ e _ ↦ BadStep named ℓ e) (fun _ _ ↦ pFlag n) (fun _ ↦ 0) (pFlag n)
    (fun ℓ q hℓ ↦ hS ℓ q (by simp only [List.length_nil] at hℓ; omega))
    (fun _ ℓ q hℓ ↦ hS ℓ q (by simp only [List.length_nil] at hℓ; omega))
    (fun _ _ _ _ ↦ by rw [add_zero, zero_add])
  rw [add_zero] at h
  refine (prEvent_splitExperiment_le A _ ((n : ℝ≥0∞) * pFlag n)
    (le_trans (Finset.sum_le_sum fun T _ ↦ prEvent_mono _ _ _ fun z hz ↦
      stepEv_append_imp (stepEv_of_flags named T hz)) h)).trans (mul_pFlag_le n)

end
end Recursion.Split

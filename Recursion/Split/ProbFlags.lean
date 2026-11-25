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

/-- The bound on one step's flags after `n` half queries. -/
noncomputable def pFlag (n : ℕ) : ℝ≥0∞ :=
  (n + (2 * n + 1) * 2 ^ 1088 + (8 * n + 1) * 2 ^ 1344) / (2 ^ 1600 - n)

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

/-- **The flags of one step** are raised on at most `pFlag |ℓ|` of the completions of `ℓ`. -/
theorem sum_ext_badStep_le (named : Bytes → Bytes) (ℓ : SplitLog) (q : HalfQuery) :
    ∑ T ∈ ext ℓ, ind (BadStep named ℓ (q, T.ans q)) ≤ pFlag ℓ.length * (ext ℓ).card := by
  by_cases hq : IsNew ℓ q
  swap
  · rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not fun h ↦ hq h.1]
    exact zero_le
  let bad : KeccakState → Prop := fun y ↦
    y ∈ fullSet ℓ q ∨ cap8 y ∈ capSet ℓ q ∨ laneDigest y ∈ digSet named ℓ q
  have hcap8 : ∀ c, ∑ u : KeccakState, ind (cap8 u = c) ≤ 2 ^ 1088 := fun c ↦ by
    have := le_pow_of_div_le (k := 512) (by norm_num) (sum_cap8_le c)
    rwa [show 1600 - 512 = 1088 by norm_num] at this
  have hdig : ∀ d, ∑ u : KeccakState, ind (laneDigest u = d) ≤ 2 ^ 1344 := fun d ↦ by
    have := le_pow_of_div_le (k := 256) (by norm_num) (sum_laneDigest_le d)
    rwa [show 1600 - 256 = 1344 by norm_num] at this
  have hid : ∀ x : KeccakState, ∑ u : KeccakState, ind (id u = x) ≤ 1 := fun x ↦
    sum_ind_le_one fun u u' hu hu' ↦ hu.trans hu'.symm
  have hcount : ∑ y, ind (bad y) ≤
      ℓ.length + (2 * ℓ.length + 1) * 2 ^ 1088 + (8 * ℓ.length + 1) * 2 ^ 1344 := by
    calc ∑ y, ind (bad y)
        ≤ ∑ y, (ind (id y ∈ fullSet ℓ q) +
            (ind (cap8 y ∈ capSet ℓ q) + ind (laneDigest y ∈ digSet named ℓ q))) := by
          gcongr with y
          exact (ind_or_le _ _).trans (add_le_add le_rfl (ind_or_le _ _))
      _ = ∑ y, ind (id y ∈ fullSet ℓ q) + (∑ y, ind (cap8 y ∈ capSet ℓ q) +
            ∑ y, ind (laneDigest y ∈ digSet named ℓ q)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (fullSet ℓ q).length * 1 + ((capSet ℓ q).length * 2 ^ 1088 +
            (digSet named ℓ q).length * 2 ^ 1344) :=
          add_le_add (sum_ind_mem_le' id _ 1 hid)
            (add_le_add (sum_ind_mem_le' cap8 _ _ hcap8) (sum_ind_mem_le' laneDigest _ _ hdig))
      _ ≤ ℓ.length + (2 * ℓ.length + 1) * 2 ^ 1088 + (8 * ℓ.length + 1) * 2 ^ 1344 := by
          rw [mul_one, ← add_assoc]
          have h1 : ((fullSet ℓ q).length : ℝ≥0∞) ≤ ℓ.length := by
            exact_mod_cast length_fullSet_le ℓ q
          have h2 : ((capSet ℓ q).length : ℝ≥0∞) ≤ 2 * ℓ.length + 1 := by
            exact_mod_cast length_capSet_le ℓ q
          have h3 : ((digSet named ℓ q).length : ℝ≥0∞) ≤ 8 * ℓ.length + 1 := by
            exact_mod_cast length_digSet_le named ℓ q
          gcongr
  calc ∑ T ∈ ext ℓ, ind (BadStep named ℓ (q, T.ans q)) = ∑ T ∈ ext ℓ, ind (bad (T.ans q)) :=
        Finset.sum_congr rfl fun T _ ↦ by simp only [BadStep, hq, true_and, bad]
    _ ≤ (∑ y ∈ freshAns ℓ q, ind (bad y)) / (freshAns ℓ q).card * (ext ℓ).card :=
        sum_ext_le_of_fresh hq _ _ fun y _ ↦ le_of_eq (by
          rw [Finset.sum_congr rfl fun T hT ↦ by rw [(mem_ext_append.mp hT).2], Finset.sum_const,
            nsmul_eq_mul, mul_comm])
    _ ≤ pFlag ℓ.length * (ext ℓ).card := by
        gcongr
        calc (∑ y ∈ freshAns ℓ q, ind (bad y)) / (freshAns ℓ q).card
            ≤ (∑ y, ind (bad y)) / (2 ^ 1600 - ℓ.length) :=
              ENNReal.div_le_div (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
                (card_freshAns_ge' ℓ q)
          _ ≤ pFlag ℓ.length := by
              unfold pFlag
              gcongr

theorem pFlag_mono {a b : ℕ} (h : a ≤ b) : pFlag a ≤ pFlag b := by
  unfold pFlag
  have h' : (a : ℝ≥0∞) ≤ b := by exact_mod_cast h
  exact ENNReal.div_le_div (by gcongr) (tsub_le_tsub_left h' _)

/-- **`n` steps of flags cost at most `eOrd n`.** -/
theorem mul_pFlag_le (n : ℕ) : (n : ℝ≥0∞) * pFlag n ≤ eOrd n := by
  have hX : (2 : ℝ≥0∞) ^ 1600 * (2 ^ 512)⁻¹ = 2 ^ 1088 := by
    rw [mul_comm, pow_inv_mul_pow (by norm_num)]
  have hY : (2 : ℝ≥0∞) ^ 1600 * (2 ^ 256)⁻¹ = 2 ^ 1344 := by
    rw [mul_comm, pow_inv_mul_pow (by norm_num)]
  unfold pFlag eOrd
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

/-- A flag of a log followed by more half queries: in the log, or at a later step. -/
theorem flags_append_imp (named : Bytes → Bytes) (T : Tables) {ℓA R : SplitLog}
    (h : Flags named (ℓA ++ R)) :
    StepEv (fun ℓ e _ ↦ BadStep named ℓ e) T 0 ℓA ∨
      StepEv (fun ℓ e _ ↦ BadStep named ℓ e) T ℓA.length (ℓA ++ R) := by
  obtain ⟨j, hj, hb⟩ := h
  by_cases hjA : j < ℓA.length
  · left
    refine ⟨j, ℓA[j], Nat.zero_le _, List.getElem?_eq_getElem hjA, ?_⟩
    rw [List.getElem_append_left hjA, List.take_append_of_le_length hjA.le] at hb
    exact hb
  · right
    exact ⟨j, (ℓA ++ R)[j], by omega, List.getElem?_eq_getElem hj, hb⟩

/-- **The flags of the main log** have probability at most `eOrd n`, for an adversary of at most
`Q` half queries and a referee of at most `m` calls, `n = Q + 2 m`. -/
theorem flags_le (named : Bytes → Bytes) (A : SplitAdversary) (Q : ℕ)
    (hA : Common.QueryCostAtMost A halfCost Q)
    (ref : PublicInput × Proof → SplitLog → OracleComp PSpec Unit) (m : ℕ)
    (hR : ∀ z ℓA, IsTotalQueryBound (ref z ℓA) m) :
    Pr{let r ← splitExperiment A}[Flags named (mainLog r.1 (ref r.2.1 r.2.2) r.2.2)] ≤
      eOrd (Q + 2 * m) := by
  set n := Q + 2 * m
  have hstep : ∀ (ℓ : SplitLog) (q : HalfQuery), ℓ.length < n →
      ∑ T ∈ ext ℓ, ind (BadStep named ℓ (q, T.ans q)) ≤ pFlag n * (ext ℓ).card := fun ℓ q hℓ ↦
    (sum_ext_badStep_le named ℓ q).trans (by gcongr; exact pFlag_mono hℓ.le)
  have hTerm : ∀ (z : PublicInput × Proof) (ℓA : SplitLog), ℓA.length ≤ Q →
      ∑ T ∈ ext ℓA, ind (StepEv (fun ℓ e _ ↦ BadStep named ℓ e) T ℓA.length
        (mainLog T (ref z ℓA) ℓA)) ≤ ((2 * m : ℕ) * pFlag n) * (ext ℓA).card := by
    intro z ℓA hℓA
    have h := sum_ext_prEvent_le n (fun ℓ e _ ↦ BadStep named ℓ e) (fun _ ↦ pFlag n)
      (fun _ _ _ ↦ False) 0 (fun ℓ q hℓ ↦ hstep ℓ q hℓ)
      (fun _ _ _ ↦ by
        rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not not_false, zero_mul])
      (refereeR (ref z ℓA)) (2 * m) (queryCost_simulateQ_halfP _ _ (hR _ _)) ℓA
      (by omega)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_zero, or_false] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun T _ ↦ ?_) h
    exact (prEvent_run_refereeR T (ref z ℓA) ℓA _).symm
  have heng := sum_ext_prEvent_le Q (fun ℓ e _ ↦ BadStep named ℓ e) (fun _ ↦ pFlag n)
    (fun T z ℓA ↦ StepEv (fun ℓ e _ ↦ BadStep named ℓ e) T ℓA.length (mainLog T (ref z ℓA) ℓA))
    ((2 * m : ℕ) * pFlag n) (fun ℓ q hℓ ↦ hstep ℓ q (by omega)) hTerm A Q hA [] (by simp)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at heng
  refine (prEvent_splitExperiment_le A _ ((Q : ℝ≥0∞) * pFlag n + (2 * m : ℕ) * pFlag n)
    (le_trans (Finset.sum_le_sum fun T _ ↦ prEvent_mono _ _ _ fun z h ↦
      flags_append_imp named T h) heng)).trans ?_
  rw [← add_mul, ← Nat.cast_add]
  exact mul_pFlag_le n

end
end Recursion.Split

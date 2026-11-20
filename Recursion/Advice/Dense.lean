/-
  Recursion.Advice.Dense

  A computation of at most `q` calls of a permutation and its inverse, run against two weightings
  of the permutations: when every set of at most `q` edges is at most `c` times as heavy under the
  first as under the second, so is every event of the run.
-/

import RecursionStatement.Advice

/-!
# Dense weightings and bounded computations

The permutations containing a set `τ` of edges are `containing τ`. For two weightings `w` and `u`
of the permutations of `St` and a constant `c`, suppose that every set `τ` of at most `q` edges has
`∑ π ∈ containing τ, w π ≤ c · ∑ π ∈ containing τ, u π`. Then for every computation `D` of at most
`q` calls of `π` and `π⁻¹` and every event `p` of its output,
`∑ π, w π · Pr[p | D against π] ≤ c · ∑ π, u π · Pr[p | D against π]`
(`sum_mul_prEvent_le_of_dense`).

The proof is an induction over `D` with the edges answered so far: a call `π x` splits the sum over
the permutations containing `τ` by the answer `y` into the sums over those containing
`insert (x, y) τ`, a coin averages, and at the output the hypothesis applies to the edges answered.
This is the transcript argument of Coretti, Dodis and Guo (Claim 18, second part), with the weights
in place of the dense and the bit-fixing source.
-/

namespace Recursion.Advice

open OracleComp OracleSpec
open scoped ENNReal

variable {St : Type}

/-- A call `π x` against a fixed permutation is answered by `π x`. -/
theorem simulateQ_forward_bind {β : Type} (π : Equiv.Perm St) (x : St)
    (g : St → OracleComp (PermutationOracles St) β) :
    simulateQ (permutationAnswers π)
        (liftM ((PermutationOracles St).query (.inr (.forward x))) >>= g) =
      simulateQ (permutationAnswers π) (g (π x)) := by
  rw [simulateQ_query_bind]
  rfl

/-- A call `π⁻¹ y` against a fixed permutation is answered by `π⁻¹ y`. -/
theorem simulateQ_inverse_bind {β : Type} (π : Equiv.Perm St) (y : St)
    (g : St → OracleComp (PermutationOracles St) β) :
    simulateQ (permutationAnswers π)
        (liftM ((PermutationOracles St).query (.inr (.inverse y))) >>= g) =
      simulateQ (permutationAnswers π) (g (π.symm y)) := by
  rw [simulateQ_query_bind]
  rfl

/-- A coin against a fixed permutation is a coin. -/
theorem simulateQ_coin_bind {β : Type} (π : Equiv.Perm St) (n : ℕ)
    (g : Fin (n + 1) → OracleComp (PermutationOracles St) β) :
    simulateQ (permutationAnswers π)
        (liftM ((PermutationOracles St).query (.inl n)) >>= g) =
      (unifSpec.query n : ProbComp (Fin (n + 1))) >>= fun i ↦
        simulateQ (permutationAnswers π) (g i) := by
  rw [simulateQ_query_bind]
  rfl

theorem sum_mul_mul_le {ι : Type} (s : Finset ι) (w u P : ι → ℝ≥0∞) (a c : ℝ≥0∞)
    (h : ∑ i ∈ s, w i * P i ≤ c * ∑ i ∈ s, u i * P i) :
    ∑ i ∈ s, w i * (a * P i) ≤ ∑ i ∈ s, c * (u i * (a * P i)) := by
  calc ∑ i ∈ s, w i * (a * P i) = a * ∑ i ∈ s, w i * P i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ a * (c * ∑ i ∈ s, u i * P i) := mul_le_mul_right h a
    _ = ∑ i ∈ s, c * (u i * (a * P i)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

variable [Fintype St] [DecidableEq St]

/-- **The permutations containing a set of edges**: `π x = y` for every edge `(x, y)` of `τ`. -/
def containing (τ : Finset (St × St)) : Finset (Equiv.Perm St) :=
  Finset.univ.filter fun π ↦ ∀ e ∈ τ, π e.1 = e.2

theorem mem_containing {τ : Finset (St × St)} {π : Equiv.Perm St} :
    π ∈ containing τ ↔ ∀ e ∈ τ, π e.1 = e.2 := by
  simp [containing]

theorem containing_insert (τ : Finset (St × St)) (x y : St) :
    containing (insert (x, y) τ) = (containing τ).filter fun π ↦ π x = y := by
  ext π
  simp only [mem_containing, Finset.mem_filter, Finset.forall_mem_insert]
  tauto

/-- A sum over the permutations containing `τ` of a function of `π` and `π x`, split by the answer
`y`. -/
theorem sum_containing_forward (τ : Finset (St × St)) (x : St) (F : Equiv.Perm St → St → ℝ≥0∞) :
    ∑ π ∈ containing τ, F π (π x) = ∑ y, ∑ π ∈ containing (insert (x, y) τ), F π y := by
  rw [← Finset.sum_fiberwise (containing τ) (fun π ↦ π x)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [containing_insert]
  exact Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]

/-- A sum over the permutations containing `τ` of a function of `π` and `π⁻¹ y`, split by the
answer `x`. -/
theorem sum_containing_inverse (τ : Finset (St × St)) (y : St) (F : Equiv.Perm St → St → ℝ≥0∞) :
    ∑ π ∈ containing τ, F π (π.symm y) = ∑ x, ∑ π ∈ containing (insert (x, y) τ), F π x := by
  rw [← Finset.sum_fiberwise (containing τ) (fun π ↦ π.symm y)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have e : (containing τ).filter (fun π ↦ π.symm y = x) = containing (insert (x, y) τ) := by
    rw [containing_insert]
    refine Finset.filter_congr fun π _ ↦ ?_
    rw [Equiv.symm_apply_eq, eq_comm]
  rw [← e]
  exact Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]

/-- **The comparison, with the edges answered so far**: for a computation of at most `k` calls and
a set `τ` of edges with `|τ| + k ≤ q`, the sums restricted to the permutations containing `τ`
compare with the factor `c`. -/
theorem sum_containing_mul_prEvent_le {β : Type} (w u : Equiv.Perm St → ℝ≥0∞) (c : ℝ≥0∞)
    (q : ℕ) (h : ∀ τ : Finset (St × St), τ.card ≤ q →
      ∑ π ∈ containing τ, w π ≤ c * ∑ π ∈ containing τ, u π) (p : β → Prop) :
    ∀ (D : OracleComp (PermutationOracles St) β) (k : ℕ),
      Common.QueryCostAtMost D (permutationCost St) k → ∀ τ : Finset (St × St), τ.card + k ≤ q →
      ∑ π ∈ containing τ, w π * Pr{let z ← simulateQ (permutationAnswers π) D}[p z] ≤
        c * ∑ π ∈ containing τ, u π * Pr{let z ← simulateQ (permutationAnswers π) D}[p z] := by
  intro D
  induction D using OracleComp.inductionOn with
  | pure a =>
    intro k _ τ hτ
    simp only [simulateQ_pure]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_left (h τ (by omega)) _
  | query_bind t g ih =>
    intro k hk τ hτ
    rw [Common.QueryCostAtMost, isQueryBound_query_bind_iff] at hk
    obtain ⟨hk₁, hk₂⟩ := hk
    rcases t with n | (x | y)
    · simp only [simulateQ_coin_bind]
      simp_rw [prEvent_bind_eq_sum_fintype, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := containing τ)]
      exact Finset.sum_le_sum fun i _ ↦ sum_mul_mul_le _ _ _ _ _ _ (ih i k (hk₂ i) τ hτ)
    · simp only [simulateQ_forward_bind]
      simp only [permutationCost] at hk₁
      rw [sum_containing_forward τ x fun π y ↦ w π *
          Pr{let z ← simulateQ (permutationAnswers π) (g y)}[p z],
        sum_containing_forward τ x fun π y ↦ u π *
          Pr{let z ← simulateQ (permutationAnswers π) (g y)}[p z], Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ih y (k - 1) (hk₂ y) _ ?_
      have := Finset.card_insert_le (x, y) τ
      omega
    · simp only [simulateQ_inverse_bind]
      simp only [permutationCost] at hk₁
      rw [sum_containing_inverse τ y fun π x ↦ w π *
          Pr{let z ← simulateQ (permutationAnswers π) (g x)}[p z],
        sum_containing_inverse τ y fun π x ↦ u π *
          Pr{let z ← simulateQ (permutationAnswers π) (g x)}[p z], Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ih x (k - 1) (hk₂ x) _ ?_
      have := Finset.card_insert_le (x, y) τ
      omega

/-- **Dense weightings and bounded computations.** If every set of at most `q` edges is at most `c`
times as heavy under `w` as under `u`, then for every computation of at most `q` calls of `π` and
`π⁻¹` and every event of its output, the `w`-weighted sum of the event's probabilities against the
permutations is at most `c` times the `u`-weighted one. -/
theorem sum_mul_prEvent_le_of_dense {β : Type} (w u : Equiv.Perm St → ℝ≥0∞) (c : ℝ≥0∞) (q : ℕ)
    (h : ∀ τ : Finset (St × St), τ.card ≤ q →
      ∑ π ∈ containing τ, w π ≤ c * ∑ π ∈ containing τ, u π)
    (D : OracleComp (PermutationOracles St) β)
    (hD : Common.QueryCostAtMost D (permutationCost St) q)
    (p : β → Prop) :
    ∑ π, w π * Pr{let z ← simulateQ (permutationAnswers π) D}[p z] ≤
      c * ∑ π, u π * Pr{let z ← simulateQ (permutationAnswers π) D}[p z] := by
  have e : containing (∅ : Finset (St × St)) = Finset.univ := by
    ext π
    simp [mem_containing]
  have := sum_containing_mul_prEvent_le w u c q h p D q hD ∅ (by simp)
  rwa [e] at this

end Recursion.Advice

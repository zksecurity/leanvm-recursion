/-
  Recursion.QueryCost

  Queries and a cost of the result together on every path: through binds, maps and simulations.
-/

module

public import RecursionStatement.QueryCost
public import Common.Lemmas

/-!
# Queries and a cost of the result

Lemmas on `QueryCostThenAtMost oa cost final Q`: its two clauses (`queryCostThen_pure_iff`,
`queryCostThen_query_bind_iff`); larger budgets, smaller weights and smaller last charges; maps;
binds, a computation after which `final` bounds the continuation's weight
(`QueryCostThenAtMost.bind`) and a computation of bounded weight before
(`QueryCostThenAtMost.bind_left`); and simulations whose steps weigh at most the query's weight,
with and without a state (`QueryCostThenAtMost.simulateQ`, `QueryCostThenAtMost.run_simulateQ`).
On a run answered in `Id`, the last charge is within the budget
(`QueryCostThenAtMost.final_le`).
-/

namespace Recursion

open OracleComp OracleSpec

@[expose] public section

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'} {σ α β : Type}

theorem queryCostThen_pure_iff (a : α) (w : ι → ℕ) (f : α → ℕ) (Q : ℕ) :
    QueryCostThenAtMost (pure a : OracleComp spec α) w f Q ↔ f a ≤ Q :=
  Iff.rfl

theorem queryCostThen_query_bind_iff (t : ι) (k : spec t → OracleComp spec α) (w : ι → ℕ)
    (f : α → ℕ) (Q : ℕ) :
    QueryCostThenAtMost (liftM (spec.query t) >>= k) w f Q ↔
      w t ≤ Q ∧ ∀ u, QueryCostThenAtMost (k u) w f (Q - w t) :=
  Iff.rfl

namespace QueryCostThenAtMost

theorem mono {oa : OracleComp spec α} {w : ι → ℕ} {f : α → ℕ} {Q Q' : ℕ}
    (h : QueryCostThenAtMost oa w f Q) (hQ : Q ≤ Q') : QueryCostThenAtMost oa w f Q' := by
  induction oa using OracleComp.inductionOn generalizing Q Q' with
  | pure a => exact (queryCostThen_pure_iff _ _ _ _).mpr (h.trans hQ)
  | query_bind t k ih =>
    rw [queryCostThen_query_bind_iff] at h ⊢
    exact ⟨h.1.trans hQ, fun u ↦ ih u (h.2 u) (by omega)⟩

theorem mono_final {oa : OracleComp spec α} {w : ι → ℕ} {f f' : α → ℕ} {Q : ℕ}
    (h : QueryCostThenAtMost oa w f' Q) (hf : ∀ a, f a ≤ f' a) : QueryCostThenAtMost oa w f Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => exact (hf a).trans h
  | query_bind t k ih =>
    rw [queryCostThen_query_bind_iff] at h ⊢
    exact ⟨h.1, fun u ↦ ih u (h.2 u)⟩

theorem mono_weight {oa : OracleComp spec α} {w w' : ι → ℕ} {f : α → ℕ} {Q : ℕ}
    (h : QueryCostThenAtMost oa w' f Q) (hw : ∀ t, w t ≤ w' t) : QueryCostThenAtMost oa w f Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => exact h
  | query_bind t k ih =>
    rw [queryCostThen_query_bind_iff] at h ⊢
    exact ⟨(hw t).trans h.1, fun u ↦ (ih u (h.2 u)).mono (by have := hw t; omega)⟩

/-- **Without the last charge**, a bound of the queries alone. -/
theorem queryCostAtMost {oa : OracleComp spec α} {w : ι → ℕ} {f : α → ℕ} {Q : ℕ}
    (h : QueryCostThenAtMost oa w f Q) : Common.QueryCostAtMost oa w Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [queryCostThen_query_bind_iff] at h
    rw [Common.isWeightBound_query_bind_iff]
    exact ⟨h.1, fun u ↦ ih u (h.2 u)⟩

/-- **A constant added to the last charge**, and to the budget. -/
theorem add_final {oa : OracleComp spec α} {w : ι → ℕ} {f : α → ℕ} {Q : ℕ}
    (h : QueryCostThenAtMost oa w f Q) (c : ℕ) :
    QueryCostThenAtMost oa w (fun a ↦ f a + c) (Q + c) := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => exact Nat.add_le_add_right h c
  | query_bind t k ih =>
    rw [queryCostThen_query_bind_iff] at h ⊢
    exact ⟨h.1.trans (Nat.le_add_right _ _),
      fun u ↦ (ih u (h.2 u)).mono (by have := h.1; omega)⟩

/-- **The last charge scaled**, and the budget: queries within the budget less the charge stay
within the scaled budget less the scaled charge. -/
theorem mul_final {oa : OracleComp spec α} {w : ι → ℕ} {f : α → ℕ} {Q : ℕ}
    (h : QueryCostThenAtMost oa w f Q) {c : ℕ} (hc : 1 ≤ c) :
    QueryCostThenAtMost oa w (fun a ↦ c * f a) (c * Q) := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => exact Nat.mul_le_mul_left c h
  | query_bind t k ih =>
    rw [queryCostThen_query_bind_iff] at h ⊢
    refine ⟨h.1.trans (Nat.le_mul_of_pos_left _ hc), fun u ↦ (ih u (h.2 u)).mono ?_⟩
    have h1 := h.1
    have : c * (Q - w t) + w t ≤ c * Q := by
      calc c * (Q - w t) + w t ≤ c * (Q - w t) + c * w t := by
            have := Nat.le_mul_of_pos_left (w t) hc; omega
        _ = c * Q := by rw [← Nat.mul_add, Nat.sub_add_cancel h1]
    omega

/-- **Two bounds make one**: queries of weight at most `Q` and a last charge of at most `R`. -/
theorem of_queryCostAtMost {oa : OracleComp spec α} {w : ι → ℕ} {f : α → ℕ} {Q R : ℕ}
    (h : Common.QueryCostAtMost oa w Q) (hf : ∀ a, f a ≤ R) :
    QueryCostThenAtMost oa w f (Q + R) := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => exact (hf a).trans (Nat.le_add_left _ _)
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at h
    rw [queryCostThen_query_bind_iff]
    exact ⟨h.1.trans (Nat.le_add_right _ _),
      fun u ↦ (ih u (h.2 u)).mono (by have := h.1; omega)⟩

theorem map_iff (g : α → β) {oa : OracleComp spec α} {w : ι → ℕ} {f : β → ℕ} {Q : ℕ} :
    QueryCostThenAtMost (g <$> oa) w f Q ↔ QueryCostThenAtMost oa w (f ∘ g) Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => exact Iff.rfl
  | query_bind t k ih =>
    rw [map_bind, queryCostThen_query_bind_iff, queryCostThen_query_bind_iff]
    exact and_congr Iff.rfl (forall_congr' fun u ↦ ih u)

/-- **A continuation within the last charge**: where `final a` bounds the weight of `k a`, the
bind weighs at most the budget. -/
theorem bind {oa : OracleComp spec α} {k : α → OracleComp spec β} {w : ι → ℕ} {f : α → ℕ}
    {Q : ℕ} (h : QueryCostThenAtMost oa w f Q) (hk : ∀ a, Common.QueryCostAtMost (k a) w (f a)) :
    Common.QueryCostAtMost (oa >>= k) w Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => exact (hk a).mono h
  | query_bind t k' ih =>
    rw [queryCostThen_query_bind_iff] at h
    rw [bind_assoc, Common.isWeightBound_query_bind_iff]
    exact ⟨h.1, fun u ↦ ih u (h.2 u)⟩

/-- **A continuation with its own last charge**, within the first's. -/
theorem bind_then {oa : OracleComp spec α} {k : α → OracleComp spec β} {w : ι → ℕ}
    {g : α → ℕ} {f : β → ℕ} {Q : ℕ} (h : QueryCostThenAtMost oa w g Q)
    (hk : ∀ a, QueryCostThenAtMost (k a) w f (g a)) : QueryCostThenAtMost (oa >>= k) w f Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => exact (hk a).mono h
  | query_bind t k' ih =>
    rw [queryCostThen_query_bind_iff] at h
    rw [bind_assoc, queryCostThen_query_bind_iff]
    exact ⟨h.1, fun u ↦ ih u (h.2 u)⟩

/-- **A computation of bounded weight before.** -/
theorem bind_left {oa : OracleComp spec α} {k : α → OracleComp spec β} {w : ι → ℕ} {f : β → ℕ}
    {a b : ℕ} (h : Common.QueryCostAtMost oa w a) (hk : ∀ x, QueryCostThenAtMost (k x) w f b) :
    QueryCostThenAtMost (oa >>= k) w f (a + b) := by
  induction oa using OracleComp.inductionOn generalizing a with
  | pure x => exact (hk x).mono (Nat.le_add_left _ _)
  | query_bind t k' ih =>
    rw [Common.isWeightBound_query_bind_iff] at h
    rw [bind_assoc, queryCostThen_query_bind_iff]
    exact ⟨h.1.trans (Nat.le_add_right _ _),
      fun u ↦ (ih u (h.2 u)).mono (by have := h.1; omega)⟩

/-- **Through a simulation** whose image of a query weighs at most the query's weight. -/
theorem simulateQ (impl : QueryImpl spec (OracleComp spec')) {w : ι → ℕ} {w' : ι' → ℕ}
    (hstep : ∀ t, Common.QueryCostAtMost (impl t) w' (w t)) {X : OracleComp spec α}
    {f : α → ℕ} {Q : ℕ} (h : QueryCostThenAtMost X w f Q) :
    QueryCostThenAtMost (_root_.simulateQ impl X) w' f Q := by
  induction X using OracleComp.inductionOn generalizing Q with
  | pure a => exact h
  | query_bind t k ih =>
    rw [queryCostThen_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    have := bind_left (hstep t) fun u ↦ ih u (h.2 u)
    exact this.mono (by have := h.1; omega)

/-- **Through a stateful simulation** whose steps from every state weigh at most the query's
weight. -/
theorem run_simulateQ (impl : QueryImpl spec (StateT σ (OracleComp spec'))) {w : ι → ℕ}
    {w' : ι' → ℕ} (hstep : ∀ t s, Common.QueryCostAtMost ((impl t).run s) w' (w t))
    {X : OracleComp spec α} {f : α → ℕ} {Q : ℕ} (h : QueryCostThenAtMost X w f Q) (s : σ) :
    QueryCostThenAtMost ((_root_.simulateQ impl X).run s) w' (fun z ↦ f z.1) Q := by
  induction X using OracleComp.inductionOn generalizing Q s with
  | pure a => exact h
  | query_bind t k ih =>
    rw [queryCostThen_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    have := bind_left (hstep t s) fun z ↦ ih z.1 (h.2 z.1) z.2
    exact this.mono (by have := h.1; omega)

/-- **A last charge of at least `k` keeps the budget at least `k`**, where every query has an
answer. -/
theorem le_budget (hne : ∀ t, Nonempty (spec t)) {oa : OracleComp spec α} {w : ι → ℕ}
    {f : α → ℕ} {Q k : ℕ} (h : QueryCostThenAtMost oa w f Q) (hk : ∀ a, k ≤ f a) : k ≤ Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => exact (hk a).trans h
  | query_bind t k' ih =>
    rw [queryCostThen_query_bind_iff] at h
    obtain ⟨u⟩ := hne t
    exact (ih u (h.2 u)).trans (Nat.sub_le _ _)

/-- **A part `k` of every last charge moved out of the budget**, where every query has an
answer. -/
theorem sub_final (hne : ∀ t, Nonempty (spec t)) {oa : OracleComp spec α} {w : ι → ℕ}
    {f : α → ℕ} {Q k : ℕ} (h : QueryCostThenAtMost oa w f Q) (hk : ∀ a, k ≤ f a) :
    QueryCostThenAtMost oa w (fun a ↦ f a - k) (Q - k) := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => exact Nat.sub_le_sub_right h k
  | query_bind t k' ih =>
    rw [queryCostThen_query_bind_iff] at h ⊢
    obtain ⟨u⟩ := hne t
    have := le_budget hne (h.2 u) hk
    refine ⟨by omega, fun u ↦ (ih u (h.2 u)).mono (by omega)⟩

/-- **A run answered in `Id` has its last charge within the budget.** -/
theorem final_le (impl : QueryImpl spec Id) {X : OracleComp spec α} {w : ι → ℕ} {f : α → ℕ}
    {Q : ℕ} (h : QueryCostThenAtMost X w f Q) :
    f (Id.run (_root_.simulateQ impl X)) ≤ Q := by
  induction X using OracleComp.inductionOn generalizing Q with
  | pure a => exact h
  | query_bind t k ih =>
    rw [queryCostThen_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    exact (ih _ (h.2 _)).trans (Nat.sub_le _ _)

end QueryCostThenAtMost

end
end Recursion

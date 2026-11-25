/-
  Recursion.Advice.Dense

  A computation of at most `q` queries to an object that answers them, run against two weightings
  of the objects: when every set of at most `q` edges is at most `c` times as heavy under the first
  as under the second, so is every event of the run.
-/

import RecursionStatement.Advice

/-!
# Dense weightings and bounded computations

**Objects and edges.** A finite type `Ω` of objects answers queries `t : ι` of an oracle spec
`spec` (`ans ω t`), next to coins (`modelAnswers`). An edge `e : E` holds of some objects
(`holds ω e`), and the answer `a` of `t` is an edge (`edge t a`) that holds of `ω` exactly when
`ω` answers `t` by `a`. The objects of which a set `τ` of edges holds are `containingIn holds τ`.
A permutation of `St` is such an object for its forward and inverse queries, its edges the pairs
`(x, π x)` (`permAns`, `permEdge`, `containing`); so is a pair of permutations for its half
queries.

**Dense weightings.** For two weightings `w` and `u` of the objects and a constant `c`, suppose
that every set `τ` of at most `q` edges has
`∑ ω ∈ containingIn holds τ, w ω ≤ c · ∑ ω ∈ containingIn holds τ, u ω`. Then for every
computation `D` of at most `q` queries and every event `p` of its output,
`∑ ω, w ω · Pr[p | D against ω] ≤ c · ∑ ω, u ω · Pr[p | D against ω]`
(`sum_mul_prEvent_le_of_dense`).

The proof is an induction over `D` with the edges answered so far: a query `t` splits the sum over
the objects containing `τ` by the answer `a` into the sums over those containing
`insert (edge t a) τ`, a coin averages, and at the output the hypothesis applies to the edges
answered. This is the transcript argument of Coretti, Dodis and Guo (Claim 18, second part), with
the weights in place of the dense and the bit-fixing source.
-/

namespace Recursion.Advice

open OracleComp OracleSpec
open scoped ENNReal

section Model

variable {Ω E ι : Type} {spec : OracleSpec ι}

/-- **An object's answers**: a coin is a coin, a query `t` is answered by `ans ω t`. -/
def modelAnswers (ans : Ω → (t : ι) → spec t) (ω : Ω) : QueryImpl (unifSpec + spec) ProbComp
  | .inl n => (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr t => pure (ans ω t)

/-- **The cost that counts queries**: a query costs one, a coin nothing. -/
def modelCost : (unifSpec + spec).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- A query against an object is answered by the object. -/
theorem simulateQ_model_query_bind {β : Type} (ans : Ω → (t : ι) → spec t) (ω : Ω) (t : ι)
    (g : spec t → OracleComp (unifSpec + spec) β) :
    simulateQ (modelAnswers ans ω) (liftM ((unifSpec + spec).query (.inr t)) >>= g) =
      simulateQ (modelAnswers ans ω) (g (ans ω t)) := by
  rw [simulateQ_query_bind]
  rfl

/-- A coin against an object is a coin. -/
theorem simulateQ_model_coin_bind {β : Type} (ans : Ω → (t : ι) → spec t) (ω : Ω) (n : ℕ)
    (g : Fin (n + 1) → OracleComp (unifSpec + spec) β) :
    simulateQ (modelAnswers ans ω) (liftM ((unifSpec + spec).query (.inl n)) >>= g) =
      (unifSpec.query n : ProbComp (Fin (n + 1))) >>= fun i ↦
        simulateQ (modelAnswers ans ω) (g i) := by
  rw [simulateQ_query_bind]
  rfl

theorem sum_mul_mul_le {κ : Type} (s : Finset κ) (w u P : κ → ℝ≥0∞) (a c : ℝ≥0∞)
    (h : ∑ i ∈ s, w i * P i ≤ c * ∑ i ∈ s, u i * P i) :
    ∑ i ∈ s, w i * (a * P i) ≤ ∑ i ∈ s, c * (u i * (a * P i)) := by
  calc ∑ i ∈ s, w i * (a * P i) = a * ∑ i ∈ s, w i * P i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ a * (c * ∑ i ∈ s, u i * P i) := mul_le_mul_right h a
    _ = ∑ i ∈ s, c * (u i * (a * P i)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

variable [Fintype Ω] (holds : Ω → E → Prop) [∀ ω e, Decidable (holds ω e)]

/-- **The objects containing a set of edges**: every edge of `τ` holds of them. -/
def containingIn (τ : Finset E) : Finset Ω :=
  Finset.univ.filter fun ω ↦ ∀ e ∈ τ, holds ω e

variable {holds}

theorem mem_containingIn {τ : Finset E} {ω : Ω} :
    ω ∈ containingIn holds τ ↔ ∀ e ∈ τ, holds ω e := by
  simp [containingIn]

theorem containingIn_insert [DecidableEq E] (τ : Finset E) (e : E) :
    containingIn holds (insert e τ) = (containingIn holds τ).filter fun ω ↦ holds ω e := by
  ext ω
  simp only [mem_containingIn, Finset.mem_filter, Finset.forall_mem_insert]
  tauto

theorem containingIn_empty : containingIn holds (∅ : Finset E) = Finset.univ := by
  ext ω
  simp [mem_containingIn]

theorem containingIn_union [DecidableEq Ω] [DecidableEq E] (L τ : Finset E) :
    containingIn holds (L ∪ τ) = containingIn holds L ∩ containingIn holds τ := by
  ext ω
  simp only [mem_containingIn, Finset.mem_inter, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun e he ↦ h e (.inl he), fun e he ↦ h e (.inr he)⟩,
    fun ⟨h₁, h₂⟩ e he ↦ he.elim (h₁ e) (h₂ e)⟩

variable [DecidableEq E] {ans : Ω → (t : ι) → spec t} {edge : (t : ι) → spec t → E}

/-- A sum over the objects containing `τ` of a function of `ω` and its answer to `t`, split by the
answer `a`. -/
theorem sum_containingIn_query [∀ t, Fintype (spec t)]
    (hans : ∀ ω t a, holds ω (edge t a) ↔ ans ω t = a) (τ : Finset E) (t : ι)
    (F : Ω → spec t → ℝ≥0∞) :
    ∑ ω ∈ containingIn holds τ, F ω (ans ω t) =
      ∑ a, ∑ ω ∈ containingIn holds (insert (edge t a) τ), F ω a := by
  classical
  rw [← Finset.sum_fiberwise (containingIn holds τ) (fun ω ↦ ans ω t)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have e : (containingIn holds τ).filter (fun ω ↦ ans ω t = a) =
      containingIn holds (insert (edge t a) τ) := by
    rw [containingIn_insert]
    exact Finset.filter_congr fun ω _ ↦ (hans ω t a).symm
  rw [← e]
  exact Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]

/-- **The comparison, with the edges answered so far**: for a computation of at most `k` queries
and a set `τ` of edges with `|τ| + k ≤ q`, the sums restricted to the objects containing `τ`
compare with the factor `c`. -/
theorem sum_containingIn_mul_prEvent_le [∀ t, Fintype (spec t)]
    (hans : ∀ ω t a, holds ω (edge t a) ↔ ans ω t = a) {β : Type} (w u : Ω → ℝ≥0∞) (c : ℝ≥0∞)
    (q : ℕ) (h : ∀ τ : Finset E, τ.card ≤ q →
      ∑ ω ∈ containingIn holds τ, w ω ≤ c * ∑ ω ∈ containingIn holds τ, u ω) (p : β → Prop) :
    ∀ (D : OracleComp (unifSpec + spec) β) (k : ℕ),
      Common.QueryCostAtMost D (modelCost (spec := spec)) k → ∀ τ : Finset E, τ.card + k ≤ q →
      ∑ ω ∈ containingIn holds τ, w ω * Pr{let z ← simulateQ (modelAnswers ans ω) D}[p z] ≤
        c * ∑ ω ∈ containingIn holds τ,
          u ω * Pr{let z ← simulateQ (modelAnswers ans ω) D}[p z] := by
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
    rcases t with n | t
    · simp only [simulateQ_model_coin_bind]
      simp_rw [prEvent_bind_eq_sum_fintype, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := containingIn holds τ)]
      exact Finset.sum_le_sum fun i _ ↦ sum_mul_mul_le _ _ _ _ _ _ (ih i k (hk₂ i) τ hτ)
    · simp only [simulateQ_model_query_bind]
      simp only [modelCost] at hk₁
      rw [sum_containingIn_query hans τ t fun ω a ↦ w ω *
          Pr{let z ← simulateQ (modelAnswers ans ω) (g a)}[p z],
        sum_containingIn_query hans τ t fun ω a ↦ u ω *
          Pr{let z ← simulateQ (modelAnswers ans ω) (g a)}[p z], Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ih a (k - 1) (hk₂ a) _ ?_
      have := Finset.card_insert_le (edge t a) τ
      omega

/-- **Dense weightings and bounded computations.** If every set of at most `q` edges is at most `c`
times as heavy under `w` as under `u`, then for every computation of at most `q` queries and every
event of its output, the `w`-weighted sum of the event's probabilities against the objects is at
most `c` times the `u`-weighted one. -/
theorem sum_mul_prEvent_le_of_dense [∀ t, Fintype (spec t)]
    (hans : ∀ ω t a, holds ω (edge t a) ↔ ans ω t = a) {β : Type} (w u : Ω → ℝ≥0∞) (c : ℝ≥0∞)
    (q : ℕ) (h : ∀ τ : Finset E, τ.card ≤ q →
      ∑ ω ∈ containingIn holds τ, w ω ≤ c * ∑ ω ∈ containingIn holds τ, u ω)
    (D : OracleComp (unifSpec + spec) β) (hD : Common.QueryCostAtMost D (modelCost (spec := spec)) q)
    (p : β → Prop) :
    ∑ ω, w ω * Pr{let z ← simulateQ (modelAnswers ans ω) D}[p z] ≤
      c * ∑ ω, u ω * Pr{let z ← simulateQ (modelAnswers ans ω) D}[p z] := by
  have := sum_containingIn_mul_prEvent_le hans w u c q h p D q hD ∅ (by simp)
  rwa [containingIn_empty] at this

end Model

/-! ## A permutation as an object -/

variable {St : Type}

/-- A permutation's answers: `π x` to a forward query at `x`, `π⁻¹ y` to an inverse query at
`y`. -/
def permAns (π : Equiv.Perm St) : (t : Common.PermutationQuery St) → St
  | .forward x => π x
  | .inverse y => π.symm y

/-- The edge of an answer: `(x, y)` for the answer `y` of a forward query at `x` and for the answer
`x` of an inverse query at `y`. -/
def permEdge : Common.PermutationQuery St → St → St × St
  | .forward x, y => (x, y)
  | .inverse y, x => (x, y)

/-- An edge `(x, y)` holds of `π` when `π x = y`. -/
abbrev permHolds (π : Equiv.Perm St) (e : St × St) : Prop := π e.1 = e.2

theorem permHolds_edge (π : Equiv.Perm St) (t : Common.PermutationQuery St) (a : St) :
    permHolds π (permEdge t a) ↔ permAns π t = a := by
  rcases t with x | y
  · rfl
  · exact ⟨fun h ↦ by simp [permAns, ← show π a = y from h],
      fun h ↦ by simp [permEdge, permHolds, ← show π.symm y = a from h]⟩

theorem permutationAnswers_eq (π : Equiv.Perm St) :
    permutationAnswers π = modelAnswers permAns π := by
  funext t
  rcases t with n | x | y <;> rfl

theorem permutationCost_eq : permutationCost St = modelCost := by
  funext t
  rcases t with n | t <;> rfl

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

variable [Fintype St] [DecidableEq St]

/-- **The permutations containing a set of edges**: `π x = y` for every edge `(x, y)` of `τ`. -/
abbrev containing (τ : Finset (St × St)) : Finset (Equiv.Perm St) := containingIn permHolds τ

theorem mem_containing {τ : Finset (St × St)} {π : Equiv.Perm St} :
    π ∈ containing τ ↔ ∀ e ∈ τ, π e.1 = e.2 :=
  mem_containingIn

theorem containing_insert (τ : Finset (St × St)) (x y : St) :
    containing (insert (x, y) τ) = (containing τ).filter fun π ↦ π x = y :=
  containingIn_insert τ (x, y)

/-- A sum over the permutations containing `τ` of a function of `π` and `π x`, split by the answer
`y`. -/
theorem sum_containing_forward (τ : Finset (St × St)) (x : St) (F : Equiv.Perm St → St → ℝ≥0∞) :
    ∑ π ∈ containing τ, F π (π x) = ∑ y, ∑ π ∈ containing (insert (x, y) τ), F π y :=
  sum_containingIn_query (spec := Common.permutationOracleSpec St) (ans := permAns)
    (edge := permEdge) permHolds_edge τ (.forward x) F

/-- A sum over the permutations containing `τ` of a function of `π` and `π⁻¹ y`, split by the
answer `x`. -/
theorem sum_containing_inverse (τ : Finset (St × St)) (y : St) (F : Equiv.Perm St → St → ℝ≥0∞) :
    ∑ π ∈ containing τ, F π (π.symm y) = ∑ x, ∑ π ∈ containing (insert (x, y) τ), F π x :=
  sum_containingIn_query (spec := Common.permutationOracleSpec St) (ans := permAns)
    (edge := permEdge) permHolds_edge τ (.inverse y) F

end Recursion.Advice

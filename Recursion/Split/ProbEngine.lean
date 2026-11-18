/-
  Recursion.Split.ProbEngine

  The split experiment as an average over tables, the union bound over the steps of a run against
  the tables, and the referee as a computation of half queries.
-/

module

public import Recursion.Split.ProbCount
public import Common.Prob
public import VCVio.OracleComp.EvalDist.Sum

/-!
# Runs against completions

**The experiment as an average** (`prEvent_splitExperiment`, `prEvent_splitExperiment_le`): the
split experiment draws the tables uniformly, so the probability of an event is the sum over all
tables of its probability on the run against them, divided by their number; the tables are the
completions of the empty log (`ext_nil`).

**The step engine** (`sum_ext_prEvent_le`). A run from the log `ℓ` against the tables records
each half query with its answer. Summed over the completions of `ℓ`, the probability that some
step `j ≥ |ℓ|` of the final log is bad (`StepEv`), or that a terminal event holds, is at most
`∑ i < Q, p (|ℓ| + i) + c` per completion, for a computation of at most `Q` half queries, when a
step at a prefix `ℓ'` is bad on at most `p |ℓ'|` of the completions of `ℓ'` and the terminal event
holds on at most `c` of the completions of the final log. The induction splits the completions by
each answer (`sum_ext_eq_sum`): conditioned on the log so far, the tables are uniform on the
completions of the log, so no lazy sampler is needed. A coin is averaged out, a half query either
is the bad step now or passes to the completions extended by its answer.

**The referee** (`halfP`, `refereeR`): each call of `V ∘ U` becomes a forward `U` query and a
forward `V` query at its answer. Against the tables, from the log `ℓ`, the referee's computation
returns deterministically with the log `ℓ ++ refereeLog …` (`run_simulateQ_halfP`,
`prEvent_run_refereeR`), and a referee of at most `t` calls makes at most `2 t` half queries
(`queryCost_simulateQ_halfP`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## One step against the tables -/

theorem run_loggedSplit_coin (T : Tables) (n : ℕ) (ℓ : SplitLog) :
    (loggedSplit T (.inl n)).run ℓ =
      (fun u ↦ (u, ℓ)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  simp [loggedSplit, map_eq_bind_pure_comp]

theorem run_loggedSplit_half (T : Tables) (q : HalfQuery) (ℓ : SplitLog) :
    (loggedSplit T (.inr q)).run ℓ = pure (T.ans q, ℓ ++ [(q, T.ans q)]) := rfl

theorem run_simulateQ_query_bind (T : Tables) {α : Type} (t : SplitOracles.Domain)
    (k : SplitOracles.Range t → OracleComp SplitOracles α) (ℓ : SplitLog) :
    (simulateQ (loggedSplit T) (liftM (SplitOracles.query t) >>= k)).run ℓ =
      (loggedSplit T t).run ℓ >>= fun us ↦ (simulateQ (loggedSplit T) (k us.1)).run us.2 := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, StateT.run_bind]

/-- A run only appends to the log. -/
theorem prefix_of_mem_support (T : Tables) {α : Type} (B : OracleComp SplitOracles α) :
    ∀ (ℓ : SplitLog) {z : α × SplitLog},
      z ∈ support ((simulateQ (loggedSplit T) B).run ℓ) → ∃ r, z.2 = ℓ ++ r := by
  induction B using OracleComp.inductionOn with
  | pure a =>
    intro ℓ z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[], (List.append_nil _).symm⟩
  | query_bind t k ih =>
    intro ℓ z hz
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at hz
    obtain ⟨us, hus, hz⟩ := hz
    obtain ⟨r, hr⟩ := ih us.1 us.2 hz
    rcases t with n | q
    · rw [run_loggedSplit_coin, support_map, Set.mem_image] at hus
      obtain ⟨u, -, rfl⟩ := hus
      exact ⟨r, hr⟩
    · rw [run_loggedSplit_half, support_pure, Set.mem_singleton_iff] at hus
      subst hus
      exact ⟨(q, T.ans q) :: r, by rw [hr, List.append_assoc, List.singleton_append]⟩

/-! ## The step engine -/

/-- **A bad step** at position `j ≥ start` of the log `ℓ`, against the tables `T`. -/
def StepEv (Step : SplitLog → HalfQuery × KeccakState → Tables → Prop) (T : Tables) (start : ℕ)
    (ℓ : SplitLog) : Prop :=
  ∃ j e, start ≤ j ∧ ℓ[j]? = some e ∧ Step (ℓ.take j) e T

theorem prEvent_pure_eq_ind {β : Type} (x : β) (P : β → Prop) :
    Pr{let z ← (pure x : ProbComp β)}[P z] = ind (P x) := by
  classical
  rw [prEvent_pure]
  split_ifs with h
  · rw [ind_of h]
  · rw [ind_of_not h]

theorem prEvent_const_or_le {β : Type} (mx : ProbComp β) (c : Prop) (P : β → Prop) :
    Pr{let z ← mx}[c ∨ P z] ≤ ind c + Pr{let z ← mx}[P z] := by
  by_cases hc : c
  · rw [ind_of hc]
    exact (prEvent_le_one _).trans le_self_add
  · rw [ind_of_not hc, zero_add]
    exact prEvent_mono _ _ _ fun z h ↦ h.resolve_left hc

/-- **The step engine.** -/
theorem sum_ext_prEvent_le {α : Type} (L : ℕ)
    (Step : SplitLog → HalfQuery × KeccakState → Tables → Prop) (p : ℕ → ℝ≥0∞)
    (Term : Tables → α → SplitLog → Prop) (c : ℝ≥0∞)
    (hStep : ∀ (ℓ : SplitLog) (q : HalfQuery), ℓ.length < L →
      ∑ T ∈ ext ℓ, ind (Step ℓ (q, T.ans q) T) ≤ p ℓ.length * (ext ℓ).card)
    (hTerm : ∀ (a : α) (ℓ : SplitLog), ℓ.length ≤ L →
      ∑ T ∈ ext ℓ, ind (Term T a ℓ) ≤ c * (ext ℓ).card)
    (B : OracleComp SplitOracles α) :
    ∀ (Q : ℕ), Common.QueryCostAtMost B halfCost Q → ∀ ℓ : SplitLog, ℓ.length + Q ≤ L →
      ∑ T ∈ ext ℓ, Pr{let z ← (simulateQ (loggedSplit T) B).run ℓ}[
          StepEv Step T ℓ.length z.2 ∨ Term T z.1 z.2] ≤
        ((∑ i ∈ Finset.range Q, p (ℓ.length + i)) + c) * (ext ℓ).card := by
  induction B using OracleComp.inductionOn with
  | pure a =>
    intro Q _ ℓ hL
    have hS : ∀ T, ¬ StepEv Step T ℓ.length ℓ := by
      rintro T ⟨j, e, hj, he, -⟩
      rw [List.getElem?_eq_none (by omega)] at he
      cases he
    calc ∑ T ∈ ext ℓ, Pr{let z ← (simulateQ (loggedSplit T) (pure a)).run ℓ}[
            StepEv Step T ℓ.length z.2 ∨ Term T z.1 z.2]
        = ∑ T ∈ ext ℓ, ind (Term T a ℓ) := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [simulateQ_pure, StateT.run_pure, prEvent_pure_eq_ind, or_iff_right (hS T)]
      _ ≤ c * (ext ℓ).card := hTerm a ℓ (by omega)
      _ ≤ _ := by gcongr; exact le_add_self
  | query_bind t k ih =>
    intro Q hB ℓ hL
    rw [Common.isWeightBound_query_bind_iff] at hB
    rcases t with n | q
    · -- a coin: averaged out
      have hQ : Q - halfCost (.inl n) = Q := by simp only [halfCost, Nat.sub_zero]
      have hrun : ∀ T : Tables, (simulateQ (loggedSplit T)
          (liftM (SplitOracles.query (.inl n)) >>= k)).run ℓ =
            (unifSpec.query n : ProbComp (Fin (n + 1))) >>= fun u ↦
              (simulateQ (loggedSplit T) (k u)).run ℓ := by
        intro T
        rw [run_simulateQ_query_bind, run_loggedSplit_coin, map_eq_bind_pure_comp, bind_assoc]
        simp only [Function.comp_apply, pure_bind]
      simp only [hrun, prEvent_bind_eq_sum_fintype]
      rw [Finset.sum_comm]
      calc ∑ u, ∑ T ∈ ext ℓ, Pr{let x ← (unifSpec.query n : ProbComp (Fin (n + 1)))}[x = u] *
              Pr{let z ← (simulateQ (loggedSplit T) (k u)).run ℓ}[
                StepEv Step T ℓ.length z.2 ∨ Term T z.1 z.2]
          ≤ ∑ u, Pr{let x ← (unifSpec.query n : ProbComp (Fin (n + 1)))}[x = u] *
              (((∑ i ∈ Finset.range Q, p (ℓ.length + i)) + c) * (ext ℓ).card) := by
            gcongr with u
            rw [← Finset.mul_sum]
            gcongr
            exact ih u Q (hQ ▸ hB.2 u) ℓ hL
        _ = (∑ u, Pr{let x ← (unifSpec.query n : ProbComp (Fin (n + 1)))}[x = u]) *
              (((∑ i ∈ Finset.range Q, p (ℓ.length + i)) + c) * (ext ℓ).card) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (((∑ i ∈ Finset.range Q, p (ℓ.length + i)) + c) * (ext ℓ).card) := by
            gcongr
            exact (ENNReal.sum_le_tsum _).trans (tsum_prEvent_eq_one _).le
        _ = _ := one_mul _
    · -- a half query: the bad step now, or the completions extended by its answer
      have h1 : 1 ≤ Q := hB.1
      have hlen : ∀ y : KeccakState, (ℓ ++ [(q, y)]).length = ℓ.length + 1 := fun y ↦ by
        rw [List.length_append, List.length_singleton]
      have hev : ∀ T : Tables, Pr{let z ← (simulateQ (loggedSplit T)
            (liftM (SplitOracles.query (.inr q)) >>= k)).run ℓ}[
              StepEv Step T ℓ.length z.2 ∨ Term T z.1 z.2] ≤
          ind (Step ℓ (q, T.ans q) T) +
            Pr{let z ← (simulateQ (loggedSplit T) (k (T.ans q))).run (ℓ ++ [(q, T.ans q)])}[
              StepEv Step T (ℓ ++ [(q, T.ans q)]).length z.2 ∨ Term T z.1 z.2] := by
        intro T
        rw [run_simulateQ_query_bind, run_loggedSplit_half, pure_bind]
        refine (prEvent_mono_of_support _ _ _ fun z hz h ↦ ?_).trans (prEvent_const_or_le _ _ _)
        obtain ⟨r, hr⟩ := prefix_of_mem_support T _ _ hz
        rcases h with ⟨j, e, hj, he, hS⟩ | h
        · rcases eq_or_lt_of_le hj with rfl | hj'
          · left
            rw [hr, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
              List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at he
            rw [hr, List.append_assoc, List.take_left] at hS
            subst he
            exact hS
          · exact Or.inr (Or.inl ⟨j, e, by rw [hlen]; omega, he, hS⟩)
        · exact Or.inr (Or.inr h)
      calc ∑ T ∈ ext ℓ, Pr{let z ← (simulateQ (loggedSplit T)
              (liftM (SplitOracles.query (.inr q)) >>= k)).run ℓ}[
                StepEv Step T ℓ.length z.2 ∨ Term T z.1 z.2]
          ≤ ∑ T ∈ ext ℓ, (ind (Step ℓ (q, T.ans q) T) +
              Pr{let z ← (simulateQ (loggedSplit T) (k (T.ans q))).run (ℓ ++ [(q, T.ans q)])}[
                StepEv Step T (ℓ ++ [(q, T.ans q)]).length z.2 ∨ Term T z.1 z.2]) :=
            Finset.sum_le_sum fun T _ ↦ hev T
        _ = ∑ T ∈ ext ℓ, ind (Step ℓ (q, T.ans q) T) +
              ∑ y : KeccakState, ∑ T ∈ ext (ℓ ++ [(q, y)]),
                Pr{let z ← (simulateQ (loggedSplit T) (k y)).run (ℓ ++ [(q, y)])}[
                  StepEv Step T (ℓ ++ [(q, y)]).length z.2 ∨ Term T z.1 z.2] := by
            rw [Finset.sum_add_distrib]
            congr 1
            rw [sum_ext_eq_sum ℓ q]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun T hT ↦ ?_
            rw [(mem_ext_append.mp hT).2]
        _ ≤ p ℓ.length * (ext ℓ).card +
              ∑ y : KeccakState, ((∑ i ∈ Finset.range (Q - 1), p (ℓ.length + 1 + i)) + c) *
                (ext (ℓ ++ [(q, y)])).card := by
            gcongr with y
            · exact hStep ℓ q (by omega)
            · have := ih y (Q - 1) (hB.2 y) (ℓ ++ [(q, y)]) (by rw [hlen]; omega)
              rw [hlen] at this ⊢
              exact this
        _ = (p ℓ.length + ((∑ i ∈ Finset.range (Q - 1), p (ℓ.length + 1 + i)) + c)) *
              (ext ℓ).card := by
            rw [← Finset.mul_sum, ← card_ext_eq_sum ℓ q]
            simp only [add_mul]
        _ = _ := by
            obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
            rw [Finset.sum_range_succ', Nat.add_sub_cancel, add_zero, ← add_assoc,
              add_comm (p ℓ.length)]
            congr 3
            exact Finset.sum_congr rfl fun i _ ↦ by rw [add_assoc, add_comm 1 i]

/-! ## The experiment as an average over tables -/

/-- **The split experiment is an average over the tables.** -/
theorem prEvent_splitExperiment (A : SplitAdversary)
    (P : Tables × (PublicInput × Proof) × SplitLog → Prop) :
    Pr{let r ← splitExperiment A}[P r] =
      (∑ T : Tables, Pr{let z ← (simulateQ (loggedSplit T) A).run []}[P (T, z.1, z.2)]) /
        Fintype.card Tables := by
  set c : ℝ≥0∞ := (Fintype.card (Equiv.Perm KeccakState) : ℝ≥0∞)
  unfold splitExperiment uniformTables
  simp only [bind_assoc, pure_bind]
  rw [prEvent_bind_eq_sum_fintype]
  simp only [prEvent_bind_eq_sum_fintype, SampleableType.prEvent_uniformSample_eq_singleton]
  have hc0 : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hct : c ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Fintype.card_prod, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hc0)
    (Or.inl hct), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [← mul_assoc, mul_comm c⁻¹ c⁻¹]
  congr 1
  rw [bind_pure_comp, prEvent_map]

/-- A bound on the sum over the completions of the empty log bounds the experiment. -/
theorem prEvent_splitExperiment_le (A : SplitAdversary)
    (P : Tables × (PublicInput × Proof) × SplitLog → Prop) (b : ℝ≥0∞)
    (h : ∑ T ∈ ext [], Pr{let z ← (simulateQ (loggedSplit T) A).run []}[P (T, z.1, z.2)] ≤
      b * (ext []).card) :
    Pr{let r ← splitExperiment A}[P r] ≤ b := by
  rw [prEvent_splitExperiment]
  rw [ext_nil, Finset.card_univ] at h
  exact ENNReal.div_le_of_le_mul h

/-! ## The referee as half queries -/

/-- A call of `V ∘ U`: a forward `U` query, then a forward `V` query at its answer. -/
def halfP : QueryImpl PSpec (OracleComp SplitOracles) := fun s ↦ do
  let m ← (liftM (SplitOracles.query (.inr (.fwd .u s))) : OracleComp SplitOracles KeccakState)
  (liftM (SplitOracles.query (.inr (.fwd .v m))) : OracleComp SplitOracles KeccakState)

/-- **The referee as a computation of half queries.** -/
def refereeR (prog : LeanIsaProgram) (input : PublicInput) (π : Proof) (ℓA : SplitLog) :
    OracleComp SplitOracles Unit :=
  simulateQ halfP (refereeP prog input π ℓA)

theorem run_simulateQ_recordP_from (T : Tables) {β : Type} (oa : OracleComp PSpec β) :
    ∀ xs : List KeccakState, ((simulateQ (recordP T) oa).run xs).run =
      (((simulateQ (recordP T) oa).run []).run.1, xs ++ ((simulateQ (recordP T) oa).run []).run.2) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro xs; simp
  | query_bind s k ih =>
    intro xs
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, recordP, StateT.run_mk]
    simp only [pure_bind]
    rw [ih _ (xs ++ [s]), ih _ ([] ++ [s])]
    simp only [List.nil_append, List.append_assoc]

theorem run_loggedSplit_halfP (T : Tables) (s : KeccakState) (ℓ : SplitLog) :
    (simulateQ (loggedSplit T) (halfP s)).run ℓ = pure (T.perm s, ℓ ++ callHalves T s) := by
  simp only [halfP, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind]
  rw [run_loggedSplit_half, pure_bind, run_loggedSplit_half]
  simp only [Tables.ans, callHalves, Tables.perm, List.append_assoc, List.singleton_append]

/-- **The referee against the tables** returns deterministically, with its calls' half queries
appended to the log. -/
theorem run_simulateQ_halfP (T : Tables) {β : Type} (oa : OracleComp PSpec β) :
    ∀ ℓ : SplitLog, (simulateQ (loggedSplit T) (simulateQ halfP oa)).run ℓ =
      pure (((simulateQ (recordP T) oa).run []).run.1,
        ℓ ++ ((simulateQ (recordP T) oa).run []).run.2.flatMap (callHalves T)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro ℓ; simp
  | query_bind s k ih =>
    intro ℓ
    rw [simulateQ_bind, simulateQ_query]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_bind,
      StateT.run_bind, run_loggedSplit_halfP, pure_bind, ih]
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, recordP, StateT.run_mk, pure_bind]
    rw [run_simulateQ_recordP_from T (k (T.perm s)) ([] ++ [s])]
    simp only [List.nil_append, List.singleton_append, List.flatMap_cons, List.append_assoc]

/-- An event of the referee's final log, against the tables. -/
theorem prEvent_run_refereeR (T : Tables) (prog : LeanIsaProgram) (input : PublicInput)
    (π : Proof) (ℓA ℓ : SplitLog) (P : SplitLog → Prop) :
    Pr{let z ← (simulateQ (loggedSplit T) (refereeR prog input π ℓA)).run ℓ}[P z.2] =
      ind (P (ℓ ++ refereeLog T prog input π ℓA)) := by
  rw [refereeR, run_simulateQ_halfP, prEvent_pure_eq_ind]
  rfl

/-- **A referee of at most `t` calls makes at most `2 t` half queries.** -/
theorem queryCost_simulateQ_halfP {β : Type} (oa : OracleComp PSpec β) :
    ∀ t : ℕ, IsTotalQueryBound oa t → Common.QueryCostAtMost (simulateQ halfP oa) halfCost (2 * t) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro t _; trivial
  | query_bind s k ih =>
    intro t h
    rw [isTotalQueryBound_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_query]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
    have h1 : Common.QueryCostAtMost (halfP s) halfCost (1 + 1) :=
      Common.QueryCostAtMost.bind (Common.isWeightBound_query halfCost (.inr (.fwd .u s)))
        fun m ↦ Common.isWeightBound_query halfCost (.inr (.fwd .v m))
    exact (h1.bind fun u ↦ ih u (t - 1) (h.2 u)).mono (by omega)

end
end Recursion.Split

/-
  Recursion.Split.ProbEngine

  The split experiment as an average over pairs, the union bound over the steps of a run against
  the pair, and the referee as a computation of half queries.
-/

module

public import Recursion.Split.ProbCount
public import Recursion.QueryCost
public import Common.Prob
public import VCVio.OracleComp.EvalDist.Sum

/-!
# Runs against completions

**The experiment as an average** (`prEvent_splitExperiment`, `prEvent_splitExperiment_le`): the
split experiment draws the pair uniformly, so the probability of an event is the sum over all pairs
of its probability on the run against the pair, divided by their number; all pairs are the
completions of the empty log (`ext_nil`).

**The step engine** (`sum_ext_prEvent_le`). A run from the log `ℓ` against the pair records
each half query with its answer. Summed over the completions of `ℓ`, the probability that some
step `j ≥ |ℓ|` of the final log is bad (`StepEv`), or that a terminal event holds, is at most
`Q κ + Φ ℓ` per completion, for a computation whose half queries and a charge `f a` on its result
`a` are together at most `Q` on every run, when a query `q` at a prefix `ℓ'` is bad on at most
`c ℓ' q` of the completions of `ℓ'`, the terminal event holds on at most `Φ ℓ' + f a κ` of the
completions of the final log `ℓ'`, and a step's cost and the potential after it are at most
`Φ ℓ' + κ`. A constant cost `κ` and `Φ = 0` charge every step; a cost at
some steps only, paid from a potential that the other steps raise, charges those steps alone. The induction splits the completions by
each answer (`sum_ext_eq_sum`): conditioned on the log so far, the pair is uniform on the
completions of the log, so no lazy sampler is needed. A coin is averaged out, a half query either
is the bad step now or passes to the completions extended by its answer.

**The referee** (`halfCalls`, `refereeR`): each call of `V ∘ U` becomes a forward `U` query and a
forward `V` query at its answer. Against the pair, from the log `ℓ`, the referee's computation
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

/-! ## One step against the pair -/

theorem run_loggedSplit_coin (T : PermutationPair) (n : ℕ) (ℓ : SplitLog) :
    (loggedSplit T (.inl n)).run ℓ =
      (fun u ↦ (u, ℓ)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  simp [loggedSplit, map_eq_bind_pure_comp]

theorem run_loggedSplit_half (T : PermutationPair) (q : HalfQuery) (ℓ : SplitLog) :
    (loggedSplit T (.inr q)).run ℓ = pure (T.ans q, ℓ ++ [(q, T.ans q)]) := rfl

theorem run_simulateQ_query_bind (T : PermutationPair) {α : Type} (t : SplitOracles.Domain)
    (k : SplitOracles.Range t → OracleComp SplitOracles α) (ℓ : SplitLog) :
    (simulateQ (loggedSplit T) (liftM (SplitOracles.query t) >>= k)).run ℓ =
      (loggedSplit T t).run ℓ >>= fun us ↦ (simulateQ (loggedSplit T) (k us.1)).run us.2 := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, StateT.run_bind]

/-- A run only appends to the log. -/
theorem prefix_of_mem_support (T : PermutationPair) {α : Type} (B : OracleComp SplitOracles α) :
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

/-- **A bad step** at position `j ≥ start` of the log `ℓ`, against the pair `T`. -/
def StepEv (Step : SplitLog → HalfQuery × KeccakState → PermutationPair → Prop)
    (T : PermutationPair) (start : ℕ)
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

/-- **The step engine.** Every half query `q` at a log `ℓ` is bad on at most `c ℓ q` of the
completions of `ℓ`, the terminal event at a result `a` holds on at most `Φ ℓ + f a · κ` of the
completions of the final log, and a step's cost and the potential `Φ` after it are at most the
potential before it and `κ`. Then for a computation whose half queries and `f` of its result are
together at most `Q` on every run, the probability that a step is bad or the terminal event holds
is at most `Q κ + Φ ℓ` per completion of the start `ℓ`. -/
theorem sum_ext_prEvent_le {α : Type} (L : ℕ)
    (Step : SplitLog → HalfQuery × KeccakState → PermutationPair → Prop)
    (c : SplitLog → HalfQuery → ℝ≥0∞)
    (Φ : SplitLog → ℝ≥0∞) (κ : ℝ≥0∞) (f : α → ℕ) (Term : PermutationPair → α → SplitLog → Prop)
    (hStep : ∀ (ℓ : SplitLog) (q : HalfQuery), ℓ.length < L →
      ∑ T ∈ ext ℓ, ind (Step ℓ (q, T.ans q) T) ≤ c ℓ q * (ext ℓ).card)
    (hΦ : ∀ (ℓ : SplitLog) (q : HalfQuery) (y : KeccakState), ℓ.length < L →
      c ℓ q + Φ (ℓ ++ [(q, y)]) ≤ Φ ℓ + κ)
    (hTerm : ∀ (a : α) (ℓ : SplitLog), ℓ.length + f a ≤ L →
      ∑ T ∈ ext ℓ, ind (Term T a ℓ) ≤ (Φ ℓ + f a * κ) * (ext ℓ).card)
    (B : OracleComp SplitOracles α) :
    ∀ (Q : ℕ), QueryCostThenAtMost B halfCost f Q → ∀ ℓ : SplitLog, ℓ.length + Q ≤ L →
      ∑ T ∈ ext ℓ, Pr{let z ← (simulateQ (loggedSplit T) B).run ℓ}[
          StepEv Step T ℓ.length z.2 ∨ Term T z.1 z.2] ≤
        (Q * κ + Φ ℓ) * (ext ℓ).card := by
  induction B using OracleComp.inductionOn with
  | pure a =>
    intro Q hB ℓ hL
    have hfa : f a ≤ Q := hB
    have hS : ∀ T, ¬ StepEv Step T ℓ.length ℓ := by
      rintro T ⟨j, e, hj, he, -⟩
      rw [List.getElem?_eq_none (by omega)] at he
      cases he
    calc ∑ T ∈ ext ℓ, Pr{let z ← (simulateQ (loggedSplit T) (pure a)).run ℓ}[
            StepEv Step T ℓ.length z.2 ∨ Term T z.1 z.2]
        = ∑ T ∈ ext ℓ, ind (Term T a ℓ) := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [simulateQ_pure, StateT.run_pure, prEvent_pure_eq_ind, or_iff_right (hS T)]
      _ ≤ (Φ ℓ + f a * κ) * (ext ℓ).card := hTerm a ℓ (by omega)
      _ ≤ _ := by
          rw [add_comm]
          gcongr
  | query_bind t k ih =>
    intro Q hB ℓ hL
    rw [queryCostThen_query_bind_iff] at hB
    rcases t with n | q
    · -- a coin: averaged out
      have hQ : Q - halfCost (.inl n) = Q := by simp only [halfCost, Nat.sub_zero]
      have hrun : ∀ T : PermutationPair, (simulateQ (loggedSplit T)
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
              ((Q * κ + Φ ℓ) * (ext ℓ).card) := by
            gcongr with u
            rw [← Finset.mul_sum]
            gcongr
            exact ih u Q (hQ ▸ hB.2 u) ℓ hL
        _ = (∑ u, Pr{let x ← (unifSpec.query n : ProbComp (Fin (n + 1)))}[x = u]) *
              ((Q * κ + Φ ℓ) * (ext ℓ).card) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ((Q * κ + Φ ℓ) * (ext ℓ).card) := by
            gcongr
            exact (ENNReal.sum_le_tsum _).trans (tsum_prEvent_eq_one _).le
        _ = _ := one_mul _
    · -- a half query: the bad step now, or the completions extended by its answer
      have h1 : 1 ≤ Q := hB.1
      have hlen : ∀ y : KeccakState, (ℓ ++ [(q, y)]).length = ℓ.length + 1 := fun y ↦ by
        rw [List.length_append, List.length_singleton]
      have hev : ∀ T : PermutationPair, Pr{let z ← (simulateQ (loggedSplit T)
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
        _ ≤ c ℓ q * (ext ℓ).card +
              ∑ y : KeccakState, ((Q - 1 : ℕ) * κ + Φ (ℓ ++ [(q, y)])) *
                (ext (ℓ ++ [(q, y)])).card := by
            gcongr with y
            · exact hStep ℓ q (by omega)
            · have := ih y (Q - 1) (hB.2 y) (ℓ ++ [(q, y)]) (by rw [hlen]; omega)
              rw [hlen] at this ⊢
              exact this
        _ = ∑ y : KeccakState, (c ℓ q + Φ (ℓ ++ [(q, y)]) + (Q - 1 : ℕ) * κ) *
              (ext (ℓ ++ [(q, y)])).card := by
            rw [card_ext_eq_sum ℓ q, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            ring
        _ ≤ ∑ y : KeccakState, (Q * κ + Φ ℓ) * (ext (ℓ ++ [(q, y)])).card := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            gcongr ?_ * _
            have hQ' : (Q : ℝ≥0∞) = (Q - 1 : ℕ) + 1 := by
              exact_mod_cast (Nat.sub_add_cancel h1).symm
            calc c ℓ q + Φ (ℓ ++ [(q, y)]) + (Q - 1 : ℕ) * κ
                ≤ Φ ℓ + κ + (Q - 1 : ℕ) * κ := add_le_add (hΦ ℓ q y (by omega)) le_rfl
              _ = Q * κ + Φ ℓ := by rw [hQ']; ring
        _ = (Q * κ + Φ ℓ) * (ext ℓ).card := by
            rw [card_ext_eq_sum ℓ q, Finset.mul_sum]

/-! ## The experiment as an average over pairs -/

/-- **A computation after a uniform pair is the average over the pair.** -/
theorem prEvent_uniformPair_bind {β : Type} (k : PermutationPair → ProbComp β) (P : β → Prop) :
    Pr{let r ← uniformPair >>= k}[P r] =
      (∑ T : PermutationPair, Pr{let r ← k T}[P r]) / Fintype.card PermutationPair := by
  set c : ℝ≥0∞ := (Fintype.card (Equiv.Perm KeccakState) : ℝ≥0∞)
  unfold uniformPair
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

/-- **The split experiment is an average over the pair.** -/
theorem prEvent_splitExperiment {β : Type} (A : OracleComp SplitOracles β)
    (P : PermutationPair × β × SplitLog → Prop) :
    Pr{let r ← splitExperiment A}[P r] =
      (∑ T : PermutationPair, Pr{let z ← (simulateQ (loggedSplit T) A).run []}[P (T, z.1, z.2)]) /
        Fintype.card PermutationPair := by
  unfold splitExperiment
  rw [prEvent_uniformPair_bind]
  congr 1
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [bind_pure_comp, prEvent_map]

/-- A bound on the sum over the completions of the empty log bounds the experiment. -/
theorem prEvent_splitExperiment_le {β : Type} (A : OracleComp SplitOracles β)
    (P : PermutationPair × β × SplitLog → Prop) (b : ℝ≥0∞)
    (h : ∑ T ∈ ext [], Pr{let z ← (simulateQ (loggedSplit T) A).run []}[P (T, z.1, z.2)] ≤
      b * (ext []).card) :
    Pr{let r ← splitExperiment A}[P r] ≤ b := by
  rw [prEvent_splitExperiment]
  rw [ext_nil, Finset.card_univ] at h
  exact ENNReal.div_le_of_le_mul h

/-! ## The referee as half queries -/

/-- **The referee as a computation of half queries.** -/
def refereeR (r : OracleComp PSpec Unit) : OracleComp SplitOracles Unit := simulateQ halfCalls r

theorem run_simulateQ_recordP_from (T : PermutationPair) {β : Type} (oa : OracleComp PSpec β) :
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

theorem run_loggedSplit_halfP (T : PermutationPair) (s : KeccakState) (ℓ : SplitLog) :
    (simulateQ (loggedSplit T) (halfCalls s)).run ℓ = pure (T.perm s, ℓ ++ callHalves T s) := by
  simp only [halfCalls, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind]
  rw [run_loggedSplit_half, pure_bind, run_loggedSplit_half]
  simp only [PermutationPair.ans, callHalves, PermutationPair.perm, List.append_assoc,
    List.singleton_append]

/-- **The referee against the pair** returns deterministically, with its calls' half queries
appended to the log. -/
theorem run_simulateQ_halfP (T : PermutationPair) {β : Type} (oa : OracleComp PSpec β) :
    ∀ ℓ : SplitLog, (simulateQ (loggedSplit T) (simulateQ halfCalls oa)).run ℓ =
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

/-- An event of the referee's final log, against the pair. -/
theorem prEvent_run_refereeR (T : PermutationPair) (r : OracleComp PSpec Unit) (ℓ : SplitLog)
    (P : SplitLog → Prop) :
    Pr{let z ← (simulateQ (loggedSplit T) (refereeR r)).run ℓ}[P z.2] =
      ind (P (ℓ ++ refereeLog T r)) := by
  rw [refereeR, run_simulateQ_halfP, prEvent_pure_eq_ind]
  rfl

/-- **A referee of at most `t` calls makes at most `2 t` half queries.** -/
theorem queryCost_simulateQ_halfP {β : Type} (oa : OracleComp PSpec β) :
    ∀ t : ℕ, IsTotalQueryBound oa t →
      Common.QueryCostAtMost (simulateQ halfCalls oa) halfCost (2 * t) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro t _; trivial
  | query_bind s k ih =>
    intro t h
    rw [isTotalQueryBound_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_query]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
    have h1 : Common.QueryCostAtMost (halfCalls s) halfCost (1 + 1) :=
      Common.QueryCostAtMost.bind (Common.isWeightBound_query halfCost (.inr (.fwd .u s)))
        fun m ↦ Common.isWeightBound_query halfCost (.inr (.fwd .v m))
    exact (h1.bind fun u ↦ ih u (t - 1) (h.2 u)).mono (by omega)


/-! ## The main log -/

/-- A step of a log followed by more half queries: in the log, or at a later step. -/
theorem stepEv_append_imp {Step : SplitLog → HalfQuery × KeccakState → PermutationPair → Prop}
    {T : PermutationPair}
    {start : ℕ} {ℓA R : SplitLog} (h : StepEv Step T start (ℓA ++ R)) :
    StepEv Step T start ℓA ∨ StepEv Step T ℓA.length (ℓA ++ R) := by
  obtain ⟨j, e, hj, he, hb⟩ := h
  by_cases hjA : j < ℓA.length
  · left
    rw [List.getElem?_append_left hjA] at he
    rw [List.take_append_of_le_length hjA.le] at hb
    exact ⟨j, e, hj, he, hb⟩
  · exact Or.inr ⟨j, e, by omega, he, hb⟩

/-- **The step engine on the main log**: an adversary run from the log `ℓ₀`, then a referee on its
output `z` and log `ℓA`, of at most `m z` calls, the adversary's half queries and `2 m z` together
at most `Q` on every run. A step of the adversary's log after `ℓ₀` is bad for `StepA`, or a step of
the referee's for `StepR ℓA`, with probability at most `Q κ + Φ ℓ₀` per completion of `ℓ₀`, for
costs `c` and a potential `Φ` as in `sum_ext_prEvent_le` that bound both. -/
theorem sum_ext_mainLog_le {β : Type} (A : OracleComp SplitOracles β) (Q : ℕ) (m : β → ℕ)
    (hA : QueryCostThenAtMost A halfCost (fun z ↦ 2 * m z) Q)
    (ref : β → SplitLog → OracleComp PSpec Unit)
    (hR : ∀ z ℓA, IsTotalQueryBound (ref z ℓA) (m z)) (ℓ₀ : SplitLog)
    (StepA : SplitLog → HalfQuery × KeccakState → PermutationPair → Prop)
    (StepR : SplitLog → SplitLog → HalfQuery × KeccakState → PermutationPair → Prop)
    (c : SplitLog → HalfQuery → ℝ≥0∞) (Φ : SplitLog → ℝ≥0∞) (κ : ℝ≥0∞)
    (hStepA : ∀ (ℓ : SplitLog) (q : HalfQuery), ℓ.length < ℓ₀.length + Q →
      ∑ T ∈ ext ℓ, ind (StepA ℓ (q, T.ans q) T) ≤ c ℓ q * (ext ℓ).card)
    (hStepR : ∀ (ℓA ℓ : SplitLog) (q : HalfQuery), ℓ.length < ℓ₀.length + Q →
      ∑ T ∈ ext ℓ, ind (StepR ℓA ℓ (q, T.ans q) T) ≤ c ℓ q * (ext ℓ).card)
    (hΦ : ∀ (ℓ : SplitLog) (q : HalfQuery) (y : KeccakState), ℓ.length < ℓ₀.length + Q →
      c ℓ q + Φ (ℓ ++ [(q, y)]) ≤ Φ ℓ + κ) :
    ∑ T ∈ ext ℓ₀, Pr{let z ← (simulateQ (loggedSplit T) A).run ℓ₀}[
        StepEv StepA T ℓ₀.length z.2 ∨
          StepEv (StepR z.2) T z.2.length (mainLog T (ref z.1 z.2) z.2)] ≤
      (Q * κ + Φ ℓ₀) * (ext ℓ₀).card := by
  set L := ℓ₀.length + Q
  have hTerm : ∀ (z : β) (ℓA : SplitLog), ℓA.length + 2 * m z ≤ L →
      ∑ T ∈ ext ℓA, ind (StepEv (StepR ℓA) T ℓA.length (mainLog T (ref z ℓA) ℓA)) ≤
        (Φ ℓA + (2 * m z : ℕ) * κ) * (ext ℓA).card := by
    intro z ℓA hℓA
    have h := sum_ext_prEvent_le L (StepR ℓA) c Φ κ (fun _ ↦ 0) (fun _ _ _ ↦ False) (hStepR ℓA) hΦ
      (fun _ _ _ ↦ by
        rw [Finset.sum_eq_zero fun T _ ↦ ind_of_not not_false]; exact zero_le)
      (refereeR (ref z ℓA)) (2 * m z)
      ((QueryCostThenAtMost.of_queryCostAtMost (queryCost_simulateQ_halfP _ _ (hR _ _))
        fun _ ↦ le_rfl).mono (by omega)) ℓA hℓA
    simp only [or_false] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun T _ ↦ ?_) (h.trans (le_of_eq (by ring)))
    exact (prEvent_run_refereeR T (ref z ℓA) ℓA _).symm
  have heng := sum_ext_prEvent_le L StepA c Φ κ (fun z ↦ 2 * m z)
    (fun T z ℓA ↦ StepEv (StepR ℓA) T ℓA.length (mainLog T (ref z ℓA) ℓA))
    hStepA hΦ (fun z ℓA hℓA ↦ hTerm z ℓA hℓA) A Q hA ℓ₀ le_rfl
  exact heng

end
end Recursion.Split

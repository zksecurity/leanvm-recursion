/-
  Recursion.Salted.Preset.Domination

  The lazy permutation started from preset edges against the lazy permutation started from no edge,
  run on the simulation of the list: every event, up to the edges of the second run meeting the
  list.
-/

import RecursionStatement.Salted.Preset
import LeanVM.Guest.ExperimentBridge
import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
# The run from preset edges is dominated by the simulation of the list

Let `E₀` be a list of edges. The edges `L` of a run of the lazy permutation from no edge *meet* the
list (`Meets E₀ L`) when an input of `L` is an input of `E₀` or an output of `L` an output of `E₀`.
While they do not, a step of the lazy permutation from `L ++ E₀` is at least as likely to give an
answer as the same step from `L` is to give it without meeting the list: a recorded answer is the
same, and a fresh answer is uniform outside the outputs (inputs) of `L ++ E₀` in the first run and
outside those of `L` in the second (`lazyPerm_dominated`). The same holds for the simulation of the
list (`presetAnswers`), which answers the list's points from the list and leaves the edges alone
(`presetPerm_dominated`).

`RunDominated` is this domination for whole stateful computations, through the state map
`L ↦ L ++ E₀`; it composes along binds (`RunDominated.bind`) and holds for runs of the two handlers
(`runDominated_lazy`, `runDominated_preset`, from VCVio's `DominatedUntilBad`). Passing to
complements, an event of the run from `E₀` is at most the same event, or meeting the list, in the
run from no edge (`RunDominated.prEvent_le_or_bad`).

**`presetExperiment_le`**: in the preset experiment, every event of the salt, the records and the
check's answers has at most the probability of the same event or meeting the list in the run
without preset edges of the simulation of the list (`simulatedRun`), whose output is that of the
salted experiment for `presetSimulator E₀ B` (`simulatedRun_map`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash
open Common (PermutationEdges PermutationQuery forwardLookup inverseLookup uniformAvoiding
  lazyRandomPermutation lazyRandomPermutationOracles RandomPermutationOracles queryPermutation)
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-! ## A uniform draw outside more points -/

theorem prEvent_uniformAvoiding_and_not_le {S : Type} [Fintype S] [DecidableEq S]
    [SampleableType S] (l₁ l₂ : List S) (R : S → Prop) :
    Pr{let y ← uniformAvoiding l₁}[R y ∧ y ∉ l₂] ≤ Pr{let y ← uniformAvoiding (l₁ ++ l₂)}[R y] := by
  classical
  by_cases h₁ : ∃ y, y ∉ l₁
  · by_cases h₁₂ : ∃ y, y ∉ l₁ ++ l₂
    · rw [Common.prEvent_uniformAvoiding h₁, Common.prEvent_uniformAvoiding h₁₂]
      have hnum : (Finset.univ.filter fun y ↦ y ∉ l₁ ∧ (R y ∧ y ∉ l₂)) =
          Finset.univ.filter fun y ↦ y ∉ l₁ ++ l₂ ∧ R y := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append, not_or]
        tauto
      rw [hnum]
      refine ENNReal.div_le_div_left ?_ _
      exact_mod_cast Finset.card_le_card fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append, not_or] at hy ⊢
        exact hy.1
    · rw [Common.prEvent_uniformAvoiding h₁]
      have hnum : (Finset.univ.filter fun y ↦ y ∉ l₁ ∧ (R y ∧ y ∉ l₂)) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hy₁, -, hy₂⟩
        exact h₁₂ ⟨y, by simp [hy₁, hy₂]⟩
      rw [hnum]
      simp
  · have h₁₂ : ¬ ∃ y, y ∉ l₁ ++ l₂ := fun ⟨y, hy⟩ ↦ h₁ ⟨y, fun h ↦ hy (List.mem_append_left _ h)⟩
    simp only [uniformAvoiding, h₁, h₁₂, ↓reduceDIte]
    exact prEvent_mono _ _ _ fun y h ↦ h.1

/-! ## Lookups in a list with the preset edges appended -/

section Lookup

variable {S : Type} [DecidableEq S]

theorem forwardLookup_append_of_some {L : PermutationEdges S} {x y : S}
    (h : forwardLookup L x = some y) (E : PermutationEdges S) :
    forwardLookup (L ++ E) x = some y := by
  induction L with
  | nil => simp [forwardLookup] at h
  | cons e L ih =>
    obtain ⟨a, b⟩ := e
    by_cases hx : a = x
    · simpa [forwardLookup, hx] using h
    · simp only [forwardLookup, hx, ↓reduceIte] at h
      simp only [List.cons_append, forwardLookup, hx, ↓reduceIte]
      exact ih h

theorem forwardLookup_append_of_none {L : PermutationEdges S} {x : S}
    (h : forwardLookup L x = none) (E : PermutationEdges S) :
    forwardLookup (L ++ E) x = forwardLookup E x := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨a, b⟩ := e
    by_cases hx : a = x
    · simp [forwardLookup, hx] at h
    · simp only [forwardLookup, hx, ↓reduceIte] at h
      simp only [List.cons_append, forwardLookup, hx, ↓reduceIte]
      exact ih h

theorem inverseLookup_append_of_some {L : PermutationEdges S} {x y : S}
    (h : inverseLookup L y = some x) (E : PermutationEdges S) :
    inverseLookup (L ++ E) y = some x := by
  induction L with
  | nil => simp [inverseLookup] at h
  | cons e L ih =>
    obtain ⟨a, b⟩ := e
    by_cases hy : b = y
    · simpa [inverseLookup, hy] using h
    · simp only [inverseLookup, hy, ↓reduceIte] at h
      simp only [List.cons_append, inverseLookup, hy, ↓reduceIte]
      exact ih h

theorem inverseLookup_append_of_none {L : PermutationEdges S} {y : S}
    (h : inverseLookup L y = none) (E : PermutationEdges S) :
    inverseLookup (L ++ E) y = inverseLookup E y := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨a, b⟩ := e
    by_cases hy : b = y
    · simp [inverseLookup, hy] at h
    · simp only [inverseLookup, hy, ↓reduceIte] at h
      simp only [List.cons_append, inverseLookup, hy, ↓reduceIte]
      exact ih h

end Lookup

/-! ## Meeting the list -/

/-- **The edges `L` meet the list `E₀`**: an input of `L` is an input of `E₀`, or an output of `L`
an output of `E₀`. -/
def Meets {S : Type} (E₀ L : PermutationEdges S) : Prop :=
  (∃ x ∈ L.map Prod.fst, x ∈ E₀.map Prod.fst) ∨ ∃ y ∈ L.map Prod.snd, y ∈ E₀.map Prod.snd

theorem meets_of_suffix {S : Type} {E₀ L L' : PermutationEdges S} (hs : L <:+ L')
    (h : Meets E₀ L) : Meets E₀ L' := by
  rcases h with ⟨x, hx, hx₀⟩ | ⟨y, hy, hy₀⟩
  · exact Or.inl ⟨x, (hs.map Prod.fst).subset hx, hx₀⟩
  · exact Or.inr ⟨y, (hs.map Prod.snd).subset hy, hy₀⟩

theorem meets_cons_fst {S : Type} {E₀ L : PermutationEdges S} {x : S}
    (hx : x ∈ E₀.map Prod.fst) (y : S) : Meets E₀ ((x, y) :: L) :=
  Or.inl ⟨x, List.mem_cons_self, hx⟩

theorem meets_cons_snd {S : Type} {E₀ L : PermutationEdges S} {y : S}
    (hy : y ∈ E₀.map Prod.snd) (x : S) : Meets E₀ ((x, y) :: L) :=
  Or.inr ⟨y, List.mem_cons_self, hy⟩

/-! ## One query -/

section Step

variable {S : Type} [Fintype S] [DecidableEq S] [SampleableType S]

/-- **One query of the lazy permutation**: the step from edges `L`, read through `L ↦ L ++ E₀` and
kept off the list, puts on every event at most the mass of the step from `L ++ E₀`. -/
theorem lazyPerm_dominated (E₀ : PermutationEdges S) (q : PermutationQuery S)
    (L : PermutationEdges S) (P : S × PermutationEdges S → Prop) :
    Pr{let z ← (lazyRandomPermutation q).run L}[P (z.1, z.2 ++ E₀) ∧ ¬ Meets E₀ z.2] ≤
      Pr{let z ← (lazyRandomPermutation q).run (L ++ E₀)}[P z] := by
  cases q with
  | forward x =>
    simp only [lazyRandomPermutation, StateT.run_mk]
    rcases hx : forwardLookup L x with _ | y
    · by_cases hx₀ : x ∈ E₀.map Prod.fst
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hP ↦ ?_) bot_le
        simp only [support_map, Set.mem_image] at hz
        obtain ⟨y, -, rfl⟩ := hz
        exact hP.2 (meets_cons_fst hx₀ y)
      · have hx' : forwardLookup (L ++ E₀) x = none := by
          rw [forwardLookup_append_of_none hx, Common.fwdLookup_eq_none_iff]
          exact hx₀
        rw [hx', prEvent_map, prEvent_map, List.map_append]
        exact le_trans (prEvent_mono _ _ (fun y ↦ P (y, (x, y) :: (L ++ E₀)) ∧
          y ∉ E₀.map Prod.snd) fun y hy ↦ ⟨hy.1, fun hy₀ ↦ hy.2 (meets_cons_snd hy₀ x)⟩)
          (prEvent_uniformAvoiding_and_not_le _ _ _)
    · rw [forwardLookup_append_of_some hx]
      exact prEvent_pure_le_pure _ _ _ _ fun h ↦ h.1
  | inverse y =>
    simp only [lazyRandomPermutation, StateT.run_mk]
    rcases hy : inverseLookup L y with _ | x
    · by_cases hy₀ : y ∈ E₀.map Prod.snd
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hP ↦ ?_) bot_le
        simp only [support_map, Set.mem_image] at hz
        obtain ⟨x, -, rfl⟩ := hz
        exact hP.2 (meets_cons_snd hy₀ x)
      · have hy' : inverseLookup (L ++ E₀) y = none := by
          rw [inverseLookup_append_of_none hy, Common.invLookup_eq_none_iff]
          exact hy₀
        rw [hy', prEvent_map, prEvent_map, List.map_append]
        exact le_trans (prEvent_mono _ _ (fun x ↦ P (x, (x, y) :: (L ++ E₀)) ∧
          x ∉ E₀.map Prod.fst) fun x hx ↦ ⟨hx.1, fun hx₀ ↦ hx.2 (meets_cons_fst hx₀ y)⟩)
          (prEvent_uniformAvoiding_and_not_le _ _ _)
    · rw [inverseLookup_append_of_some hy]
      exact prEvent_pure_le_pure _ _ _ _ fun h ↦ h.1

end Step


/-! ## The lazy permutation's answers -/

theorem lazyOracles_forward_mem {L : PermutationEdges KeccakState} {x : KeccakState}
    {z : KeccakState × PermutationEdges KeccakState}
    (hz : z ∈ support ((lazyRandomPermutationOracles (.inr (.forward x))).run L)) :
    (x, z.1) ∈ z.2 :=
  Common.lazyPerm_answer_mem (.forward x) hz

theorem lazyOracles_suffix {L : PermutationEdges KeccakState} {q : PermutationQuery KeccakState}
    {z : KeccakState × PermutationEdges KeccakState}
    (hz : z ∈ support ((lazyRandomPermutationOracles (.inr q)).run L)) : L <:+ z.2 :=
  Common.lazyPerm_log_suffix q hz

theorem lazyOracles_isPartialPerm {L : PermutationEdges KeccakState}
    {q : PermutationQuery KeccakState} {z : KeccakState × PermutationEdges KeccakState}
    (hL : Common.IsPartialPerm L)
    (hz : z ∈ support ((lazyRandomPermutationOracles (.inr q)).run L)) : Common.IsPartialPerm z.2 :=
  Common.isPartialPerm_of_mem_support q hL hz

/-! ## The handlers -/

/-- **The simulation of the list against the lazy permutation**: the list's points answered from
the list, every other query by the lazy permutation. -/
noncomputable def presetLazy (E₀ : PermutationEdges KeccakState) :
    QueryImpl RandomPermutationOracles (StateT (PermutationEdges KeccakState) ProbComp) :=
  lazyRandomPermutationOracles ∘ₛ presetAnswers E₀

theorem lazyOracles_dominated (E₀ : PermutationEdges KeccakState)
    (t : RandomPermutationOracles.Domain) (L : PermutationEdges KeccakState)
    (P : RandomPermutationOracles.Range t × PermutationEdges KeccakState → Prop) :
    Pr{let z ← (lazyRandomPermutationOracles t).run L}[P (z.1, z.2 ++ E₀) ∧ ¬ Meets E₀ z.2] ≤
      Pr{let z ← (lazyRandomPermutationOracles t).run (L ++ E₀)}[P z] := by
  rcases t with n | q
  · simp only [lazyRandomPermutationOracles, liftM, StateT.run_monadLift]
    exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun _ ↦
      prEvent_pure_le_pure _ _ _ _ fun h ↦ h.1
  · exact lazyPerm_dominated E₀ q L P

theorem presetLazy_coin (E₀ : PermutationEdges KeccakState) (n : ℕ) :
    presetLazy E₀ (.inl n) = lazyRandomPermutationOracles (.inl n) := by
  simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, simulateQ_spec_query]

theorem presetLazy_forward_none {E₀ : PermutationEdges KeccakState} {x : KeccakState}
    (hx : forwardLookup E₀ x = none) :
    presetLazy E₀ (.inr (.forward x)) = lazyRandomPermutationOracles (.inr (.forward x)) := by
  simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, hx, simulateQ_spec_query]

theorem presetLazy_forward_some {E₀ : PermutationEdges KeccakState} {x y : KeccakState}
    (hx : forwardLookup E₀ x = some y) :
    presetLazy E₀ (.inr (.forward x)) = (pure y : StateT _ ProbComp _) := by
  simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, hx, simulateQ_pure]

theorem presetLazy_inverse_none {E₀ : PermutationEdges KeccakState} {y : KeccakState}
    (hy : inverseLookup E₀ y = none) :
    presetLazy E₀ (.inr (.inverse y)) = lazyRandomPermutationOracles (.inr (.inverse y)) := by
  simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, hy, simulateQ_spec_query]

theorem presetLazy_inverse_some {E₀ : PermutationEdges KeccakState} {x y : KeccakState}
    (hy : inverseLookup E₀ y = some x) :
    presetLazy E₀ (.inr (.inverse y)) = (pure x : StateT _ ProbComp _) := by
  simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, hy, simulateQ_pure]

theorem presetLazy_dominated (E₀ : PermutationEdges KeccakState)
    (t : RandomPermutationOracles.Domain) {L : PermutationEdges KeccakState} (hL : ¬ Meets E₀ L)
    (P : RandomPermutationOracles.Range t × PermutationEdges KeccakState → Prop) :
    Pr{let z ← (presetLazy E₀ t).run L}[P (z.1, z.2 ++ E₀) ∧ ¬ Meets E₀ z.2] ≤
      Pr{let z ← (lazyRandomPermutationOracles t).run (L ++ E₀)}[P z] := by
  rcases t with n | q
  · simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, simulateQ_spec_query]
    exact lazyOracles_dominated E₀ (.inl n) L P
  · cases q with
    | forward x =>
      rcases hx : forwardLookup E₀ x with _ | y
      · simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, hx, simulateQ_spec_query]
        exact lazyOracles_dominated E₀ (.inr (.forward x)) L P
      · simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, hx, simulateQ_pure,
          StateT.run_pure]
        have hxL : forwardLookup L x = none := by
          rw [Common.fwdLookup_eq_none_iff]
          exact fun hx' ↦ hL (Or.inl ⟨x, hx', List.mem_map.mpr
            ⟨(x, y), Common.mem_of_fwdLookup_eq_some hx, rfl⟩⟩)
        simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk,
          forwardLookup_append_of_none hxL, hx]
        exact prEvent_pure_le_pure _ _ _ _ fun h ↦ h.1
    | inverse y =>
      rcases hy : inverseLookup E₀ y with _ | x
      · simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, hy, simulateQ_spec_query]
        exact lazyOracles_dominated E₀ (.inr (.inverse y)) L P
      · simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, hy, simulateQ_pure,
          StateT.run_pure]
        have hyL : inverseLookup L y = none := by
          rw [Common.invLookup_eq_none_iff]
          exact fun hy' ↦ hL (Or.inr ⟨y, hy', List.mem_map.mpr
            ⟨(x, y), Common.mem_of_invLookup_eq_some hy, rfl⟩⟩)
        simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk,
          inverseLookup_append_of_none hyL, hy]
        exact prEvent_pure_le_pure _ _ _ _ fun h ↦ h.1

/-- Meeting the list is kept by the lazy permutation. -/
theorem preservesInv_meets_lazy (E₀ : PermutationEdges KeccakState) :
    QueryImpl.PreservesInv lazyRandomPermutationOracles (Meets E₀) := by
  intro t L hL z hz
  rcases t with n | q
  · simp only [lazyRandomPermutationOracles, liftM, StateT.run_monadLift, support_bind,
      support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact hL
  · exact meets_of_suffix (Common.lazyPerm_log_suffix q hz) hL

/-- Meeting the list is kept by the simulation of the list. -/
theorem preservesInv_meets_preset (E₀ : PermutationEdges KeccakState) :
    QueryImpl.PreservesInv (presetLazy E₀) (Meets E₀) := by
  intro t L hL z hz
  rcases t with n | q
  · simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, simulateQ_spec_query] at hz
    exact preservesInv_meets_lazy E₀ _ L hL z hz
  · cases q with
    | forward x =>
      rcases hx : forwardLookup E₀ x with _ | y
      · simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, hx,
          simulateQ_spec_query] at hz
        exact preservesInv_meets_lazy E₀ _ L hL z hz
      · simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, hx, simulateQ_pure,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hL
    | inverse y =>
      rcases hy : inverseLookup E₀ y with _ | x
      · simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, hy,
          simulateQ_spec_query] at hz
        exact preservesInv_meets_lazy E₀ _ L hL z hz
      · simp only [presetLazy, QueryImpl.apply_compose, presetAnswers, hy, simulateQ_pure,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hL

/-! ## Domination of whole runs -/

section Run

variable {σ₁ σ₂ α β : Type}

/-- **`c₁` is dominated by `c₂` through `f` until `bad`**: from every state `s`, the run of `c₁`,
its final state read through `f` and not `bad`, puts on every event at most the mass of the run of
`c₂` from `f s`. -/
def RunDominated (c₁ : StateT σ₁ ProbComp α) (c₂ : StateT σ₂ ProbComp α) (f : σ₁ → σ₂)
    (bad : σ₁ → Prop) : Prop :=
  ∀ s (P : α × σ₂ → Prop), Pr{let z ← c₁.run s}[P (z.1, f z.2) ∧ ¬ bad z.2] ≤
    Pr{let z ← c₂.run (f s)}[P z]

theorem runDominated_simulateQ {ι : Type} {spec : OracleSpec ι}
    {impl₁ : QueryImpl spec (StateT σ₁ ProbComp)} {impl₂ : QueryImpl spec (StateT σ₂ ProbComp)}
    {f : σ₁ → σ₂} {bad : σ₁ → Prop}
    (h : QueryImpl.DominatedUntilBad impl₁ impl₂ f (fun _ ↦ True) bad)
    (hbad : QueryImpl.PreservesInv impl₁ bad) (oa : OracleComp spec α) :
    RunDominated (simulateQ impl₁ oa) (simulateQ impl₂ oa) f bad :=
  fun s P ↦ h.prEvent_simulateQ_run_map_and_not_bad_le (fun _ _ _ _ _ ↦ trivial) hbad oa s
    trivial P

theorem RunDominated.bind {f : σ₁ → σ₂} {bad : σ₁ → Prop} {c₁ : StateT σ₁ ProbComp α}
    {c₂ : StateT σ₂ ProbComp α} {k₁ : α → StateT σ₁ ProbComp β} {k₂ : α → StateT σ₂ ProbComp β}
    (h : RunDominated c₁ c₂ f bad) (hk : ∀ a, RunDominated (k₁ a) (k₂ a) f bad)
    (hbad : ∀ a, StateT.PreservesInv (k₁ a) bad) :
    RunDominated (c₁ >>= k₁) (c₂ >>= k₂) f bad := by
  intro s P
  simp only [StateT.run_bind]
  let _ : MeasurableSpace (α × σ₁) := ⊤
  let _ : MeasurableSpace (α × σ₂) := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  let g : α × σ₂ → ℝ≥0∞ := fun y ↦ Pr{let w ← (k₂ y.1).run y.2}[P w]
  have hsupp : (fun z : α × σ₁ ↦
      Pr{let w ← (k₁ z.1).run z.2}[P (w.1, f w.2) ∧ ¬ bad w.2]).support ⊆ {z | ¬ bad z.2} :=
    fun z hz hb ↦ hz (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hw' ↦
      hw'.2 (hbad z.1 z.2 hb w hw))
  have hμ : Measure.map (fun z : α × σ₁ ↦ (z.1, f z.2))
      ((𝒟[c₁.run s]).restrict {z | ¬ bad z.2}) ≤ 𝒟[c₂.run (f s)] := by
    refine Measure.le_iff.2 fun A _ ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.restrict_apply MeasurableSet.of_discrete]
    simpa only [prEvent_eq_evalDist_of_discrete, Set.inter_def, Set.mem_ofPred_eq,
      Set.mem_preimage, Set.ofPred_mem_eq] using h s (· ∈ A)
  calc _ = ∫⁻ z in {z | ¬ bad z.2}, Pr{let w ← (k₁ z.1).run z.2}[P (w.1, f w.2) ∧ ¬ bad w.2]
          ∂𝒟[c₁.run s] := (setLIntegral_eq_of_support_subset hsupp).symm
    _ ≤ ∫⁻ z in {z | ¬ bad z.2}, g (z.1, f z.2) ∂𝒟[c₁.run s] :=
        setLIntegral_mono Measurable.of_discrete fun z _ ↦ hk z.1 z.2 P
    _ = ∫⁻ y, g y ∂(Measure.map (fun z : α × σ₁ ↦ (z.1, f z.2))
          ((𝒟[c₁.run s]).restrict {z | ¬ bad z.2})) :=
        (lintegral_map Measurable.of_discrete Measurable.of_discrete).symm
    _ ≤ _ := lintegral_mono' hμ le_rfl

theorem RunDominated.pure {f : σ₁ → σ₂} {bad : σ₁ → Prop} (a : α) :
    RunDominated (pure a : StateT σ₁ ProbComp α) (pure a) f bad :=
  fun _ _ ↦ by
    simp only [StateT.run_pure]
    exact prEvent_pure_le_pure _ _ _ _ fun h ↦ h.1

/-- **An event of the dominating run** is at most the same event, read through `f`, or `bad`, in
the dominated run. -/
theorem RunDominated.prEvent_le_or_bad {f : σ₁ → σ₂} {bad : σ₁ → Prop} {c₁ : StateT σ₁ ProbComp α}
    {c₂ : StateT σ₂ ProbComp α} (h : RunDominated c₁ c₂ f bad) (s : σ₁) (P : α × σ₂ → Prop) :
    Pr{let z ← c₂.run (f s)}[P z] ≤ Pr{let z ← c₁.run s}[P (z.1, f z.2) ∨ bad z.2] := by
  have hcore := h s fun z ↦ ¬ P z
  have e₁ := prEvent_add_prEvent_not_eq_prEvent_true (c₂.run (f s)) P
  have e₂ := prEvent_add_prEvent_not_eq_prEvent_true (c₁.run s) fun z ↦ P (z.1, f z.2) ∨ bad z.2
  rw [prEvent_true_eq_one] at e₁ e₂
  refine ENNReal.le_of_add_le_add_right
    (prEvent_ne_top ((fun z ↦ ¬ P z) <$> c₂.run (f s))) ?_
  rw [e₁, ← e₂]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) hcore)
  exact prEvent_congr _ _ _ fun z ↦ not_or

end Run

/-! ## The experiments -/

theorem dominatedUntilBad_lazy (E₀ : PermutationEdges KeccakState) :
    QueryImpl.DominatedUntilBad lazyRandomPermutationOracles lazyRandomPermutationOracles
      (· ++ E₀) (fun _ ↦ True) (Meets E₀) :=
  fun t L _ _ P ↦ lazyOracles_dominated E₀ t L P

theorem dominatedUntilBad_preset (E₀ : PermutationEdges KeccakState) :
    QueryImpl.DominatedUntilBad (presetLazy E₀) lazyRandomPermutationOracles (· ++ E₀)
      (fun _ ↦ True) (Meets E₀) :=
  fun t _ _ hL P ↦ presetLazy_dominated E₀ t hL P

/-- **The salted program over `π`**: the adversary's computation, then the check within `w`
evaluations of its records with Keccak-256 the sponge over `π` and Keccak-f[1600] `π`. -/
def saltedProgram (G : SaltedGuest) (A : OracleComp RandomPermutationOracles Records) (w : ℕ)
    (chk : Records → OracleComp KeccakCalls Unit) :
    OracleComp RandomPermutationOracles (Records × Unit × Log) :=
  A >>= fun r ↦ (fun v ↦ (r, v)) <$>
    simulateQ keccakCallsOverQueryPermutation (checkWithin G w chk r)

/-- **The run without preset edges of the simulation of the list**: a uniform salt, then the salted
program of `presetSimulator E₀ B` against the lazy permutation from no edge. The salt, the output
and the final edges. -/
noncomputable def simulatedRun (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (w : ℕ)
    (check : Salt → Records → OracleComp KeccakCalls Unit) :
    ProbComp (Salt × (Records × Unit × Log) × PermutationEdges KeccakState) := do
  let salt ← $ᵗ Salt
  let z ← (simulateQ lazyRandomPermutationOracles
    (saltedProgram G (seededAdversary G (presetSimulator E₀ B) salt) w (check salt))).run []
  pure (salt, z)

theorem presetExperiment_eq (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (w : ℕ)
    (check : Salt → Records → OracleComp KeccakCalls Unit) :
    presetExperiment G E₀ B w check = (do
      let salt ← $ᵗ Salt
      let z ← (simulateQ lazyRandomPermutationOracles
        (saltedProgram G (seededAdversary G B salt) w (check salt))).run E₀
      pure (salt, z.1)) := by
  unfold presetExperiment saltedProgram
  refine bind_congr fun salt ↦ ?_
  simp only [simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
    simulateQ_lazy_keccakCallsOverQueryPermutation, StateT.run'_eq, bind_assoc, bind_map_left]

theorem simulatedRun_map (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (w : ℕ)
    (check : Salt → Records → OracleComp KeccakCalls Unit) :
    (fun z ↦ (z.1, z.2.1)) <$> simulatedRun G E₀ B w check =
      (fun z ↦ (z.1, z.2.1)) <$> simulatedExperiment G E₀ B w check := by
  unfold simulatedRun simulatedExperiment saltedExperiment saltedProgram
  simp only [map_bind, map_pure]
  refine bind_congr fun salt ↦ ?_
  have hA := (logged_run_forget (seededAdversary G (presetSimulator E₀ B) salt) [] []).symm
  simp only [Rpm.runAdversaryThen, simulateQ_bind, simulateQ_map, StateT.run_bind,
    StateT.run_map, simulateQ_lazy_keccakCallsOverQueryPermutation, StateT.run'_eq, hA,
    bind_map_left, bind_assoc, pure_bind]

/-- **The run from preset edges is dominated by the simulation of the list**, for every salt. -/
theorem runDominated_saltedProgram (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (w : ℕ)
    (chk : Records → OracleComp KeccakCalls Unit) (salt : Salt) :
    RunDominated
      (simulateQ lazyRandomPermutationOracles
        (saltedProgram G (seededAdversary G (presetSimulator E₀ B) salt) w chk))
      (simulateQ lazyRandomPermutationOracles (saltedProgram G (seededAdversary G B salt) w chk))
      (· ++ E₀) (Meets E₀) := by
  unfold saltedProgram seededAdversary presetSimulator
  simp only [simulateQ_bind, ← QueryImpl.simulateQ_compose]
  refine RunDominated.bind (RunDominated.bind
    (runDominated_simulateQ (dominatedUntilBad_lazy E₀) (preservesInv_meets_lazy E₀) _)
    (fun _ ↦ runDominated_simulateQ (dominatedUntilBad_preset E₀) (preservesInv_meets_preset E₀) _)
    (fun _ ↦ simulateQ_run_preservesInv _ _ (preservesInv_meets_preset E₀) _))
    (fun _ ↦ runDominated_simulateQ (dominatedUntilBad_lazy E₀) (preservesInv_meets_lazy E₀) _)
    (fun _ ↦ simulateQ_run_preservesInv _ _ (preservesInv_meets_lazy E₀) _)

/-- **Every event of the preset experiment** has at most the probability of the same event, or the
final edges meeting the list, in the run without preset edges of the simulation of the list. -/
theorem presetExperiment_le (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (w : ℕ)
    (check : Salt → Records → OracleComp KeccakCalls Unit)
    (ev : Salt → Records × Unit × Log → Prop) :
    Pr{let z ← presetExperiment G E₀ B w check}[ev z.1 z.2] ≤
      Pr{let z ← simulatedRun G E₀ B w check}[ev z.1 z.2.1 ∨ Meets E₀ z.2.2] := by
  rw [presetExperiment_eq]
  unfold simulatedRun
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun salt ↦ ?_
  have e : ∀ {γ δ : Type} (mx : ProbComp γ) (g : γ → δ) (p : δ → Prop),
      Pr{let z ← mx >>= fun z ↦ pure (g z)}[p z] = Pr{let z ← mx}[p (g z)] := fun mx g p ↦ by
    rw [bind_pure_comp, prEvent_map]
  rw [e, e]
  have h := (runDominated_saltedProgram G E₀ B w (check salt) salt).prEvent_le_or_bad []
    fun z ↦ ev salt z.1
  rw [List.nil_append] at h
  exact h

end Recursion.Salted

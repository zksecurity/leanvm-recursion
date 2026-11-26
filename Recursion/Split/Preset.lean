/-
  Recursion.Split.Preset

  Half queries from preset edges: the answers a log of preset edges fixes, the adversary that reads
  them off the log instead of asking, and the steps of the engine after the preset edges.
-/

module

public import Recursion.Split.ProbTrial
public import Recursion.Split.Replay
public import Recursion.Split.ProbFlags

/-!
# Preset edges

A log `ℓ₀` of preset edges fixes some answers of the pair (`presetAns`): a half query the log
answers, and only such a query, is not new after it (`presetAns_eq_none_iff`), and every completion
of the log answers it so (`ans_of_presetAns`).

**The simulation of the preset edges** (`presetSim ℓ₀ B`): the adversary `B` with every half query
that `ℓ₀` answers answered from `ℓ₀`, and every other one asked. On every completion of `ℓ₀` it
has `B`'s output law from any log (`prEvent_presetSim`); it asks no half query that `ℓ₀` answers
(`new_of_mem_support_presetSim`), and no more than `B` (`queryCost_presetSim`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The answers of preset edges -/

theorem mem_of_forwardLookup {E : Common.PermutationEdges KeccakState} {x y : KeccakState}
    (h : Common.forwardLookup E x = some y) : (x, y) ∈ E := by
  induction E with
  | nil => simp [Common.forwardLookup] at h
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    simp only [Common.forwardLookup] at h
    split at h
    · rename_i hax
      subst hax
      cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem mem_of_inverseLookup {E : Common.PermutationEdges KeccakState} {x y : KeccakState}
    (h : Common.inverseLookup E y = some x) : (x, y) ∈ E := by
  induction E with
  | nil => simp [Common.inverseLookup] at h
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    simp only [Common.inverseLookup] at h
    split at h
    · rename_i hby
      subst hby
      cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- **The answer preset edges fix** for a half query, if any. -/
def presetAns (ℓ₀ : SplitLog) : HalfQuery → Option KeccakState
  | .fwd .u x => Common.forwardLookup (uEdges ℓ₀) x
  | .inv .u m => Common.inverseLookup (uEdges ℓ₀) m
  | .fwd .v m => Common.forwardLookup (vEdges ℓ₀) m
  | .inv .v y => Common.inverseLookup (vEdges ℓ₀) y

/-- **The preset edges leave a half query open exactly when it is new after them.** -/
theorem presetAns_eq_none_iff (ℓ₀ : SplitLog) (q : HalfQuery) :
    presetAns ℓ₀ q = none ↔ IsNew ℓ₀ q := by
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩
  · exact forwardLookup_eq_none_iff _ _
  · exact forwardLookup_eq_none_iff _ _
  · exact inverseLookup_eq_none_iff _ _
  · exact inverseLookup_eq_none_iff _ _

/-- **Every completion of the preset edges answers as they do.** -/
theorem ans_of_presetAns {ℓ₀ : SplitLog} {q : HalfQuery} {a : KeccakState}
    (h : presetAns ℓ₀ q = some a) {T : PermutationPair} (hT : T ∈ ext ℓ₀) : T.ans q = a := by
  rw [ext, Finset.mem_product, mem_extP, mem_extP] at hT
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩
  · exact hT.1 _ (mem_of_forwardLookup h)
  · exact hT.2 _ (mem_of_forwardLookup h)
  · have : T.1 a = y := hT.1 _ (mem_of_inverseLookup h)
    simp only [PermutationPair.ans]
    rw [← this, Equiv.symm_apply_apply]
  · have : T.2 a = y := hT.2 _ (mem_of_inverseLookup h)
    simp only [PermutationPair.ans]
    rw [← this, Equiv.symm_apply_apply]

/-! ## The simulation of the preset edges -/

/-- **The preset edges' answers, else the pair**: a coin is a coin; a half query the preset
edges answer is answered from them, every other one asked. -/
def presetAnswers (ℓ₀ : SplitLog) : QueryImpl SplitOracles (OracleComp SplitOracles)
  | .inl n => liftM (SplitOracles.query (.inl n))
  | .inr q => match presetAns ℓ₀ q with
    | some a => pure a
    | none => liftM (SplitOracles.query (.inr q))

/-- **The simulation of the preset edges**: `B` with the half queries the preset edges answer read
off them. -/
def presetSim (ℓ₀ : SplitLog) {β : Type} (B : OracleComp SplitOracles β) :
    OracleComp SplitOracles β :=
  simulateQ (presetAnswers ℓ₀) B

theorem presetSim_query_bind (ℓ₀ : SplitLog) {β : Type} (t : SplitOracles.Domain)
    (k : SplitOracles.Range t → OracleComp SplitOracles β) :
    presetSim ℓ₀ (liftM (SplitOracles.query t) >>= k) =
      presetAnswers ℓ₀ t >>= fun a ↦ presetSim ℓ₀ (k a) := by
  simp only [presetSim, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map]

theorem prEvent_bind_congr_fintype {α β γ : Type} [Fintype α] (mx : ProbComp α)
    (f : α → ProbComp β) (g : α → ProbComp γ) (p : β → Prop) (q : γ → Prop)
    (h : ∀ a, Pr{let z ← f a}[p z] = Pr{let z ← g a}[q z]) :
    Pr{let z ← mx >>= f}[p z] = Pr{let z ← mx >>= g}[q z] := by
  rw [prEvent_bind_eq_sum_fintype, prEvent_bind_eq_sum_fintype]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [h a]

/-- **On every completion of the preset edges the simulation has `B`'s output law**, from any
logs. -/
theorem prEvent_presetSim (ℓ₀ : SplitLog) {β : Type} {T : PermutationPair} (hT : T ∈ ext ℓ₀)
    (p : β → Prop) : ∀ (B : OracleComp SplitOracles β) (ℓ ℓ' : SplitLog),
      Pr{let z ← (simulateQ (loggedSplit T) (presetSim ℓ₀ B)).run ℓ}[p z.1] =
        Pr{let z ← (simulateQ (loggedSplit T) B).run ℓ'}[p z.1] := by
  intro B
  induction B using OracleComp.inductionOn with
  | pure a =>
    intro ℓ ℓ'
    simp [presetSim]
  | query_bind t k ih =>
    intro ℓ ℓ'
    rw [presetSim_query_bind, run_simulateQ_query_bind]
    rcases t with n | q
    · simp only [presetAnswers]
      rw [run_simulateQ_query_bind, run_loggedSplit_coin, run_loggedSplit_coin, bind_map_left,
        bind_map_left]
      exact prEvent_bind_congr_fintype _ _ _ _ _ fun u ↦ ih u ℓ ℓ'
    · rw [run_loggedSplit_half, pure_bind]
      simp only [presetAnswers]
      rcases ha : presetAns ℓ₀ q with _ | a
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, run_loggedSplit_half, pure_bind]
        exact ih _ _ _
      · rw [ans_of_presetAns ha hT]
        simp only [pure_bind]
        exact ih _ _ _

/-- **The simulation asks no half query that the preset edges answer**: its runs append to the
log only half queries new after them. -/
theorem new_of_mem_support_presetSim (ℓ₀ : SplitLog) (T : PermutationPair) {β : Type} :
    ∀ (B : OracleComp SplitOracles β) (ℓ : SplitLog) {z : β × SplitLog},
      z ∈ support ((simulateQ (loggedSplit T) (presetSim ℓ₀ B)).run ℓ) →
        ∃ r, z.2 = ℓ ++ r ∧ ∀ e ∈ r, IsNew ℓ₀ e.1 := by
  intro B
  induction B using OracleComp.inductionOn with
  | pure a =>
    intro ℓ z hz
    simp only [presetSim, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[], (List.append_nil _).symm, fun e he ↦ absurd he List.not_mem_nil⟩
  | query_bind t k ih =>
    intro ℓ z hz
    rw [presetSim_query_bind] at hz
    rcases t with n | q
    · simp only [presetAnswers, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind] at hz
      rw [run_loggedSplit_coin, bind_map_left, mem_support_bind_iff] at hz
      obtain ⟨u, -, hz⟩ := hz
      exact ih u ℓ hz
    · simp only [presetAnswers] at hz
      rcases ha : presetAns ℓ₀ q with _ | a
      · rw [ha] at hz
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, run_loggedSplit_half, pure_bind] at hz
        obtain ⟨r, hr, hnew⟩ := ih _ _ hz
        refine ⟨(q, T.ans q) :: r, by rw [hr, List.append_assoc, List.singleton_append], ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact (presetAns_eq_none_iff ℓ₀ q).mp ha
        · exact hnew e he
      · rw [ha] at hz
        simp only [pure_bind] at hz
        exact ih a ℓ hz

/-- **The simulation asks no more than `B`.** -/
theorem queryCost_presetSim (ℓ₀ : SplitLog) {β : Type} {f : β → ℕ} :
    ∀ (B : OracleComp SplitOracles β) (Q : ℕ), QueryCostThenAtMost B halfCost f Q →
      QueryCostThenAtMost (presetSim ℓ₀ B) halfCost f Q := by
  intro B
  induction B using OracleComp.inductionOn with
  | pure a =>
    intro Q h
    exact h
  | query_bind t k ih =>
    intro Q h
    rw [queryCostThen_query_bind_iff] at h
    rw [presetSim_query_bind]
    rcases t with n | q
    · simp only [presetAnswers]
      rw [queryCostThen_query_bind_iff]
      exact ⟨h.1, fun u ↦ ih u _ (h.2 u)⟩
    · simp only [presetAnswers]
      rcases presetAns ℓ₀ q with _ | a
      · simp only
        rw [queryCostThen_query_bind_iff]
        exact ⟨h.1, fun u ↦ ih u _ (h.2 u)⟩
      · simp only [pure_bind]
        exact (ih a _ (h.2 a)).mono (Nat.sub_le _ _)

/-! ## The steps after the preset edges -/

/-- **A bad answer for the preset edges**: a forward `V` answer whose `cap8` is that of a preset
input of `U`, or, while `seedPhase`, whose `laneDigest` is that of one; a forward `U` answer that
is a preset input of `V`. -/
def PresetBad (ℓ₀ : SplitLog) (seedPhase : Prop) (e : HalfQuery × KeccakState) : Prop :=
  (∃ m, e.1 = .fwd .v m ∧
      (cap8 e.2 ∈ (uDom ℓ₀).map cap8 ∨ (seedPhase ∧ laneDigest e.2 ∈ (uDom ℓ₀).map laneDigest))) ∨
    ∃ x, e.1 = .fwd .u x ∧ e.2 ∈ vDom ℓ₀

/-- The bound on a preset step: `|ℓ₀| (2^1088 + 1)`, and `|ℓ₀| 2^1344` while `seedPhase`, over the
fresh answers after `m` entries. -/
noncomputable def pPreset (p m : ℕ) (seedPhase : Prop) [Decidable seedPhase] : ℝ≥0∞ :=
  ((p : ℝ≥0∞) * (2 ^ 1088 + 1) + if seedPhase then (p : ℝ≥0∞) * 2 ^ 1344 else 0) /
    (2 ^ 1600 - m)

/-- **A preset step** is raised on at most `pPreset |ℓ₀| |ℓ|` of the completions of `ℓ`. -/
theorem sum_ext_presetBad_le (ℓ₀ ℓ : SplitLog) (seedPhase : Prop) [Decidable seedPhase]
    (q : HalfQuery) :
    ∑ T ∈ ext ℓ, ind (IsNew ℓ q ∧ PresetBad ℓ₀ seedPhase (q, T.ans q)) ≤
      pPreset ℓ₀.length ℓ.length seedPhase * (ext ℓ).card := by
  have hU : ((uDom ℓ₀).length : ℝ≥0∞) ≤ ℓ₀.length := by
    have := length_uEdges_add_vEdges_le ℓ₀
    exact_mod_cast (show (uDom ℓ₀).length ≤ ℓ₀.length by simp only [uDom, List.length_map]; omega)
  have hV : ((vDom ℓ₀).length : ℝ≥0∞) ≤ ℓ₀.length := by
    have := length_uEdges_add_vEdges_le ℓ₀
    exact_mod_cast (show (vDom ℓ₀).length ≤ ℓ₀.length by simp only [vDom, List.length_map]; omega)
  set p : ℝ≥0∞ := (ℓ₀.length : ℝ≥0∞)
  have hp : (1 : ℝ≥0∞) ≤ 2 ^ 1088 + 1 := le_add_self
  refine sum_ext_new_le ℓ q (fun y ↦ PresetBad ℓ₀ seedPhase (q, y)) _ ?_
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩
  · -- a forward `U` answer in the preset domain of `V`
    calc ∑ y, ind (PresetBad ℓ₀ seedPhase (.fwd .u x, y))
        ≤ ∑ y, ind (id y ∈ vDom ℓ₀) := by
          gcongr with y
          refine ind_mono fun h ↦ ?_
          rcases h with ⟨m, hm, -⟩ | ⟨x', -, hx⟩
          · cases hm
          · exact hx
      _ ≤ (vDom ℓ₀).length * 1 := sum_ind_mem_le' id _ 1 sum_id_le
      _ ≤ p * (2 ^ 1088 + 1) + if seedPhase then p * 2 ^ 1344 else 0 := by
          rw [mul_one]
          exact hV.trans ((le_mul_of_one_le_right zero_le hp).trans le_self_add)
  · -- a forward `V` answer by the preset domain of `U`
    have hb : ∀ y, ind (PresetBad ℓ₀ seedPhase (.fwd .v x, y)) ≤
        ind (cap8 y ∈ (uDom ℓ₀).map cap8) +
          if seedPhase then ind (laneDigest y ∈ (uDom ℓ₀).map laneDigest) else 0 := fun y ↦ by
      calc ind (PresetBad ℓ₀ seedPhase (.fwd .v x, y))
          ≤ ind (cap8 y ∈ (uDom ℓ₀).map cap8 ∨
              (seedPhase ∧ laneDigest y ∈ (uDom ℓ₀).map laneDigest)) := ind_mono fun h ↦ by
            rcases h with ⟨m, -, h⟩ | ⟨x', hx', -⟩
            · exact h
            · cases hx'
        _ ≤ ind (cap8 y ∈ (uDom ℓ₀).map cap8) +
              ind (seedPhase ∧ laneDigest y ∈ (uDom ℓ₀).map laneDigest) := ind_or_le _ _
        _ ≤ _ := by
            by_cases hs : seedPhase
            · simp only [hs, ↓reduceIte]
              exact add_le_add le_rfl (ind_mono fun h ↦ h.2)
            · simp only [hs, ↓reduceIte, false_and]
              rw [ind_of_not not_false]
    have hc : ∑ y : KeccakState, ind (cap8 y ∈ (uDom ℓ₀).map cap8) ≤ p * (2 ^ 1088 + 1) :=
      calc ∑ y, ind (cap8 y ∈ (uDom ℓ₀).map cap8)
          ≤ ((uDom ℓ₀).map cap8).length * 2 ^ 1088 := sum_ind_mem_le' cap8 _ _ sum_cap8_le'
        _ ≤ p * (2 ^ 1088 + 1) := by
            rw [List.length_map]
            exact mul_le_mul' hU le_self_add
    have hd : ∑ y : KeccakState, ind (laneDigest y ∈ (uDom ℓ₀).map laneDigest) ≤ p * 2 ^ 1344 :=
      calc ∑ y, ind (laneDigest y ∈ (uDom ℓ₀).map laneDigest)
          ≤ ((uDom ℓ₀).map laneDigest).length * 2 ^ 1344 :=
            sum_ind_mem_le' laneDigest _ _ sum_laneDigest_le'
        _ ≤ p * 2 ^ 1344 := by
            rw [List.length_map]
            exact mul_le_mul' hU le_rfl
    calc ∑ y, ind (PresetBad ℓ₀ seedPhase (.fwd .v x, y))
        ≤ ∑ y : KeccakState, (ind (cap8 y ∈ (uDom ℓ₀).map cap8) +
            if seedPhase then ind (laneDigest y ∈ (uDom ℓ₀).map laneDigest) else 0) :=
          Finset.sum_le_sum fun y _ ↦ hb y
      _ = ∑ y : KeccakState, ind (cap8 y ∈ (uDom ℓ₀).map cap8) +
            if seedPhase then ∑ y : KeccakState, ind (laneDigest y ∈ (uDom ℓ₀).map laneDigest)
            else 0 := by
          rw [Finset.sum_add_distrib]
          by_cases hs : seedPhase
          · simp only [hs, ↓reduceIte]
          · simp only [hs, ↓reduceIte, Finset.sum_const_zero]
      _ ≤ p * (2 ^ 1088 + 1) + if seedPhase then p * 2 ^ 1344 else 0 := by
          by_cases hs : seedPhase
          · simp only [hs, ↓reduceIte]
            exact add_le_add hc hd
          · simp only [hs, ↓reduceIte, add_zero]
            exact hc
  · calc ∑ z, ind (PresetBad ℓ₀ seedPhase (.inv .u y, z)) = 0 :=
          Finset.sum_eq_zero fun z _ ↦ ind_of_not fun h ↦ by
            rcases h with ⟨m, hm, -⟩ | ⟨x', hx', -⟩
            · cases hm
            · cases hx'
      _ ≤ _ := zero_le
  · calc ∑ z, ind (PresetBad ℓ₀ seedPhase (.inv .v y, z)) = 0 :=
          Finset.sum_eq_zero fun z _ ↦ ind_of_not fun h ↦ by
            rcases h with ⟨m, hm, -⟩ | ⟨x', hx', -⟩
            · cases hm
            · cases hx'
      _ ≤ _ := zero_le

end
end Recursion.Split

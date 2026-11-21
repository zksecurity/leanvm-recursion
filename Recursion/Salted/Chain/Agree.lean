/-
  Recursion.Salted.Chain.Agree

  The chain reading agrees with leanVM's extractor's reading against the lazily sampled permutation
  from no edge, except with probability at most `8Q²·2^-512`: `ChainReadingAgrees`, proved.
-/

import Recursion.Salted.Chain.Reading
import Recursion.Salted.Preset.Arith

/-!
# The two readings agree

The recorded run (`loggedRandomPermutationOracles`) keeps the edges `L` and the transcript `T`.
Along it the replay of `T` has the edges `L`, every forward query of `T` is an edge of `L`, `L` is a
partial bijection, and the replay has at most `|L| + 1` paths (`AgreeInv`).

A step keeps the replay's invariant (`ChainInv`) unless a fresh answer has a bad capacity
(`chainInv_step_fwd`, `chainInv_step_inv`):

* a fresh forward answer `y` at `x`: the capacity of a path's state, of an input of `L`, or of `x`;
* a fresh inverse answer `x`: the capacity of a path's state.

These are at most `2|L| + 2` capacities, so a step leaves the invariant with probability at most
`(2|L| + 2)·2^-512` times the fresh factor (`logged_step_le`), and a run of `Q` calls with
probability at most `Q(2Q + 2)·2^-512·fresh Q ≤ 8Q²·2^-512`. Under the invariant the readings agree
(`readings_agree`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open Recursion.Split (cap8 zero8 blockBytes sum_cap8_le sum_ind_mem_le)
open LeanVM.Protocol.Compile.Rom (ind)
open Common (PermutationEdges PermutationQuery forwardLookup inverseLookup uniformAvoiding
  lazyRandomPermutation RandomPermutationOracles)
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## A step of the replay -/

theorem step_fwd_old {R : TranscriptReplay} {x y y' : KeccakState}
    (hx : forwardLookup R.edges x = some y') : R.step (.forward x, y) = R := by
  simp only [TranscriptReplay.step, hx]

theorem step_inv_old {R : TranscriptReplay} {x x' y : KeccakState}
    (hy : inverseLookup R.edges y = some x') : R.step (.inverse y, x) = R := by
  simp only [TranscriptReplay.step, hy]

theorem step_inv_new {R : TranscriptReplay} {x y : KeccakState}
    (hy : inverseLookup R.edges y = none) :
    R.step (.inverse y, x) = ⟨(x, y) :: R.edges, R.spongePaths⟩ := by
  simp only [TranscriptReplay.step, hy]

/-- A fresh forward edge: the edges gain it, the paths gain at most one. -/
theorem step_fwd_new {R : TranscriptReplay} {x y : KeccakState}
    (hx : forwardLookup R.edges x = none) :
    (R.step (.forward x, y)).edges = (x, y) :: R.edges ∧
      (R.step (.forward x, y)).spongePaths.length ≤ R.spongePaths.length + 1 := by
  simp only [TranscriptReplay.step, hx]
  split <;> simp

/-- **A fresh forward answer of good capacity keeps the invariant.** -/
theorem chainInv_step_fwd {R : TranscriptReplay} (hI : ChainInv R) {x y : KeccakState}
    (hx : forwardLookup R.edges x = none)
    (hy : cap8 y ∉ (R.spongePaths.map fun p ↦ cap8 p.1) ++ (R.edges.map fun e ↦ cap8 e.1) ++
      [cap8 x]) :
    ChainInv (R.step (.forward x, y)) := by
  have hyP : cap8 y ∉ R.spongePaths.map fun p ↦ cap8 p.1 := fun h ↦
    hy (List.mem_append_left _ (List.mem_append_left _ h))
  have hyE : ∀ e ∈ (x, y) :: R.edges, cap8 y ≠ cap8 e.1 := by
    intro e he h
    rcases List.mem_cons.mp he with rfl | he
    · exact hy (List.mem_append_right _ (List.mem_singleton.mpr h))
    · exact hy (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨e, he, h.symm⟩)))
  simp only [TranscriptReplay.step, hx]
  split
  · rename_i s bs hfind
    have hsP : (s, bs) ∈ R.spongePaths := List.mem_of_find?_eq_some hfind
    have hsc : cap8 s = cap8 x := by
      have := List.find?_some hfind
      simpa [cap8] using this
    refine ⟨List.mem_cons_of_mem _ hI.zero_mem, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨hyP, hI.nodup⟩
    · intro p hp e he hc
      rcases List.mem_cons.mp hp with rfl | hp
      · exact absurd hc (hyE e he)
      rcases List.mem_cons.mp he with rfl | he
      · have hps : p = (s, bs) := List.inj_on_of_nodup_map hI.nodup hp hsP (hc.trans hsc.symm)
        subst hps
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hI.closed p hp e he hc)
  · rename_i hfind
    refine ⟨hI.zero_mem, hI.nodup, ?_⟩
    intro p hp e he hc
    rcases List.mem_cons.mp he with rfl | he
    · have := List.find?_eq_none.mp hfind p hp
      simp only [decide_eq_true_eq] at this
      exact absurd hc this
    · exact hI.closed p hp e he hc

/-- **A fresh inverse answer of good capacity keeps the invariant.** -/
theorem chainInv_step_inv {R : TranscriptReplay} (hI : ChainInv R) {x y : KeccakState}
    (hy : inverseLookup R.edges y = none) (hx : cap8 x ∉ R.spongePaths.map fun p ↦ cap8 p.1) :
    ChainInv (R.step (.inverse y, x)) := by
  rw [step_inv_new hy]
  refine ⟨hI.zero_mem, hI.nodup, ?_⟩
  intro p hp e he hc
  rcases List.mem_cons.mp he with rfl | he
  · exact absurd (List.mem_map.mpr ⟨p, hp, hc⟩) hx
  · exact hI.closed p hp e he hc

theorem chainInv_nil : ChainInv (replayOfT []) :=
  ⟨List.mem_singleton_self _, by simp, fun p _ e he ↦ by simp at he⟩

/-! ## The recorded run -/

/-- **The recorded run's invariant**: `L` is a partial bijection, the replay of `T` has the edges
`L`, every forward query of `T` is an edge of `L`, and the replay has at most `|L| + 1` paths. -/
def AgreeInv (s : PermutationEdges KeccakState × PermutationTranscript) : Prop :=
  Common.IsPartialPerm s.1 ∧ (replayOfT s.2).edges = s.1 ∧
    (∀ x y, (.forward x, y) ∈ s.2 → (x, y) ∈ s.1) ∧
    (replayOfT s.2).spongePaths.length ≤ s.1.length + 1

theorem agreeInv_nil : AgreeInv ([], []) :=
  ⟨Common.isPartialPerm_nil, rfl, fun _ _ h ↦ by simp at h, by simp [replayOfT]⟩

theorem logged_step_eq (q : PermutationQuery KeccakState)
    (s : PermutationEdges KeccakState × PermutationTranscript) :
    (loggedRandomPermutationOracles (.inr q)).run s =
      (fun r : KeccakState × PermutationEdges KeccakState ↦ (r.1, (r.2, s.2 ++ [(q, r.1)]))) <$>
        (Common.lazyRandomPermutationOracles (.inr q)).run s.1 := rfl

theorem logged_coin_support {n : ℕ} {s : PermutationEdges KeccakState × PermutationTranscript}
    {z : RandomPermutationOracles.Range (.inl n) × (PermutationEdges KeccakState ×
      PermutationTranscript)}
    (hz : z ∈ support ((loggedRandomPermutationOracles (.inl n)).run s)) : z.2 = s := by
  simp only [loggedRandomPermutationOracles, liftM, StateT.run_monadLift, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨a, -, rfl⟩ := hz
  rfl

/-- **The recorded run keeps its invariant.** -/
theorem preservesInv_agree : QueryImpl.PreservesInv loggedRandomPermutationOracles AgreeInv := by
  intro t s hs z hz
  rcases t with n | q
  · rw [logged_coin_support hz]
    exact hs
  obtain ⟨hpp, hed, hfw, hlen⟩ := hs
  rw [logged_step_eq, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hpp' := lazyOracles_isPartialPerm hpp hr
  have hsuf := lazyOracles_suffix hr
  refine ⟨hpp', ?_, ?_, ?_⟩
  · rw [replayOfT_append]
    cases q with
    | forward x =>
      simp only [Common.lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk] at hr
      rcases hx : forwardLookup s.1 x with _ | y
      · rw [hx] at hr
        rw [support_map] at hr
        obtain ⟨y, -, rfl⟩ := hr
        rw [← hed] at hx
        rw [(step_fwd_new hx).1, hed]
      · rw [hx] at hr
        rw [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        rw [← hed] at hx
        rw [step_fwd_old hx, hed]
    | inverse y =>
      simp only [Common.lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk] at hr
      rcases hy : inverseLookup s.1 y with _ | x
      · rw [hy] at hr
        rw [support_map] at hr
        obtain ⟨x, -, rfl⟩ := hr
        rw [← hed] at hy
        rw [step_inv_new hy, hed]
      · rw [hy] at hr
        rw [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        rw [← hed] at hy
        rw [step_inv_old hy, hed]
  · intro x y h
    rcases List.mem_append.mp h with h | h
    · exact hsuf.subset (hfw x y h)
    · rw [List.mem_singleton] at h
      cases q with
      | forward x' =>
        simp only [Prod.mk.injEq, PermutationQuery.forward.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact lazyOracles_forward_mem hr
      | inverse y' => simp at h
  · rw [replayOfT_append]
    cases q with
    | forward x =>
      simp only [Common.lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk] at hr
      rcases hx : forwardLookup s.1 x with _ | y
      · rw [hx] at hr
        rw [support_map] at hr
        obtain ⟨y, -, rfl⟩ := hr
        rw [← hed] at hx
        have := (step_fwd_new (y := y) hx).2
        simp only [List.length_cons]
        omega
      · rw [hx] at hr
        rw [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        rw [← hed] at hx
        rw [step_fwd_old hx]
        exact hlen
    | inverse y =>
      simp only [Common.lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk] at hr
      rcases hy : inverseLookup s.1 y with _ | x
      · rw [hy] at hr
        rw [support_map] at hr
        obtain ⟨x, -, rfl⟩ := hr
        rw [← hed] at hy
        rw [step_inv_new hy]
        simp only [List.length_cons]
        omega
      · rw [hy] at hr
        rw [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        rw [← hed] at hy
        rw [step_inv_old hy]
        exact hlen

/-- The edges grow by at most one per call. -/
theorem length_logged_le (t : RandomPermutationOracles.Domain)
    {s : PermutationEdges KeccakState × PermutationTranscript}
    {z : RandomPermutationOracles.Range t × (PermutationEdges KeccakState × PermutationTranscript)}
    (hz : z ∈ support ((loggedRandomPermutationOracles t).run s)) :
    z.2.1.length ≤ s.1.length + Common.permutationCallCost t := by
  rcases t with n | q
  · rw [logged_coin_support hz]
    exact Nat.le_add_right _ _
  · rw [logged_step_eq, support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact length_lazy_le (.inr q) hr

/-- **The step bound** at `N` calls: `(2N + 2)·2^-512` times the fresh factor. -/
noncomputable def agreeStep (N : ℕ) : ℝ≥0∞ := ((2 * N + 2 : ℕ) : ℝ≥0∞) * (2 ^ 512)⁻¹ * fresh N

/-- **A step leaves the invariant rarely.** -/
theorem logged_step_le (N : ℕ) (t : RandomPermutationOracles.Domain)
    (s : PermutationEdges KeccakState × PermutationTranscript) (hs : AgreeInv s)
    (hg : ¬ ¬ ChainInv (replayOfT s.2)) (hN : s.1.length + Common.permutationCallCost t ≤ N) :
    Pr{let z ← (loggedRandomPermutationOracles t).run s}[¬ ChainInv (replayOfT z.2.2)] ≤
      Common.permutationCallCost t * agreeStep N := by
  have hI := not_not.mp hg
  obtain ⟨-, hed, -, hlen⟩ := hs
  rcases t with n | q
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_) bot_le
    rw [logged_coin_support hz] at h
    exact h hI
  simp only [Common.permutationCallCost, Nat.cast_one, one_mul] at hN ⊢
  rw [logged_step_eq, prEvent_map]
  have hfr : fresh s.1.length ≤ fresh N := fresh_mono (by omega)
  cases q with
  | forward x =>
    simp only [replayOfT_append, Common.lazyRandomPermutationOracles,
      lazyRandomPermutation, StateT.run_mk]
    rcases hx : forwardLookup s.1 x with _ | y
    · rw [prEvent_map]
      set C := ((replayOfT s.2).spongePaths.map fun p ↦ cap8 p.1) ++
        ((replayOfT s.2).edges.map fun e ↦ cap8 e.1) ++ [cap8 x]
      have hx' : forwardLookup (replayOfT s.2).edges x = none := by rw [hed]; exact hx
      refine (prEvent_mono _ _ (fun y ↦ cap8 y ∈ C) fun y hy ↦
        by_contra fun hb ↦ hy (chainInv_step_fwd hI hx' hb)).trans ?_
      refine (prEvent_uniformAvoiding_le _ _ _).trans ?_
      have hC : C.length ≤ 2 * N + 2 := by
        simp only [C, List.length_append, List.length_map, List.length_singleton, hed]
        omega
      have hs := sum_ind_mem_le cap8 C _ sum_cap8_le
      rw [List.length_map, agreeStep]
      calc (∑ u, ind (cap8 u ∈ C)) / 2 ^ 1600 * fresh s.1.length
          ≤ (C.length : ℝ≥0∞) * (2 ^ 512)⁻¹ * fresh N := mul_le_mul' hs hfr
        _ ≤ ((2 * N + 2 : ℕ) : ℝ≥0∞) * (2 ^ 512)⁻¹ * fresh N :=
            mul_le_mul' (mul_le_mul' (by exact_mod_cast hC) le_rfl) le_rfl
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_) bot_le
      rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      have hx' : forwardLookup (replayOfT s.2).edges x = some y := by rw [hed]; exact hx
      exact h (by rw [step_fwd_old hx']; exact hI)
  | inverse y =>
    simp only [replayOfT_append, Common.lazyRandomPermutationOracles,
      lazyRandomPermutation, StateT.run_mk]
    rcases hy : inverseLookup s.1 y with _ | x
    · rw [prEvent_map]
      set C := (replayOfT s.2).spongePaths.map fun p ↦ cap8 p.1
      have hy' : inverseLookup (replayOfT s.2).edges y = none := by rw [hed]; exact hy
      refine (prEvent_mono _ _ (fun x ↦ cap8 x ∈ C) fun x hx ↦
        by_contra fun hb ↦ hx (chainInv_step_inv hI hy' hb)).trans ?_
      refine (prEvent_uniformAvoiding_le _ _ _).trans ?_
      have hC : C.length ≤ 2 * N + 2 := by
        simp only [C, List.length_map]
        omega
      have hs := sum_ind_mem_le cap8 C _ sum_cap8_le
      rw [List.length_map, agreeStep]
      calc (∑ u, ind (cap8 u ∈ C)) / 2 ^ 1600 * fresh s.1.length
          ≤ (C.length : ℝ≥0∞) * (2 ^ 512)⁻¹ * fresh N := mul_le_mul' hs hfr
        _ ≤ ((2 * N + 2 : ℕ) : ℝ≥0∞) * (2 ^ 512)⁻¹ * fresh N :=
            mul_le_mul' (mul_le_mul' (by exact_mod_cast hC) le_rfl) le_rfl
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_) bot_le
      rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      have hy' : inverseLookup (replayOfT s.2).edges y = some x := by rw [hed]; exact hy
      exact h (by rw [step_inv_old hy']; exact hI)

open Classical in
/-- **A run of `Q` calls leaves the invariant** with probability at most `Q · agreeStep Q`. -/
theorem prEvent_logged_not_chainInv_le {α : Type} (A : OracleComp RandomPermutationOracles α)
    (Q : ℕ) (hA : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← (simulateQ loggedRandomPermutationOracles A).run ([], [])}[
      ¬ ChainInv (replayOfT z.2.2)] ≤ Q * agreeStep Q := by
  have h := Common.prEvent_run_bad_le loggedRandomPermutationOracles
    (fun s ↦ ¬ ChainInv (replayOfT s.2)) AgreeInv Common.permutationCallCost
    (fun s ↦ s.1.length) Q (agreeStep Q) (fun t s hs z hz ↦ preservesInv_agree t s hs z hz)
    (fun t s _ z hz ↦ length_logged_le t hz) (fun t s hs hg hN ↦ logged_step_le Q t s hs hg hN)
    A Q hA ([], []) agreeInv_nil (by simp)
  have h0 := chainInv_nil
  simpa only [h0, not_true_eq_false, ↓reduceIte, zero_add] using h

theorem agreeBound_le (Q : ℕ) : (Q : ℝ≥0∞) * agreeStep Q ≤ chainAgreementBound Q ∨
    1 ≤ chainAgreementBound Q := by
  by_cases hQ : Q ≤ 2 ^ 590
  · left
    have hf := fresh_le_two hQ
    rw [agreeStep, chainAgreementBound, ENNReal.inv_pow]
    rcases Nat.eq_zero_or_pos Q with h0 | hpos
    · simp [h0]
    have hn : (2 * Q + 2) * 2 ≤ 8 * Q := by omega
    calc (Q : ℝ≥0∞) * (((2 * Q + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 512 * fresh Q)
        ≤ (Q : ℝ≥0∞) * (((2 * Q + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 512 * 2) := by gcongr
      _ = (Q : ℝ≥0∞) * (((2 * Q + 2) * 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 512 := by push_cast; ring
      _ ≤ (Q : ℝ≥0∞) * ((8 * Q : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 512 := by gcongr
      _ = 8 * (Q : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 512 := by push_cast; ring
  · right
    have hQ' : (2 : ℝ≥0∞) ^ 590 ≤ Q := by exact_mod_cast (Nat.lt_of_not_le hQ).le
    have h1 : (1 : ℝ≥0∞) ≤ Q := le_trans (one_le_pow₀ (by norm_num)) hQ'
    have hn' : (2 : ℝ≥0∞) ^ 512 ≤ 8 * (Q : ℝ≥0∞) ^ 2 :=
      calc (2 : ℝ≥0∞) ^ 512 ≤ 2 ^ 590 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ Q := hQ'
        _ = Q * 1 := (mul_one _).symm
        _ ≤ Q * Q := mul_le_mul' le_rfl h1
        _ = 1 * (Q : ℝ≥0∞) ^ 2 := by ring
        _ ≤ 8 * (Q : ℝ≥0∞) ^ 2 := mul_le_mul' (by norm_num) le_rfl
    rw [chainAgreementBound]
    calc (1 : ℝ≥0∞) = 2 ^ 512 * 2⁻¹ ^ 512 := (two_pow_mul_two_inv_pow 512).symm
      _ ≤ 8 * (Q : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 512 := mul_le_mul' hn' le_rfl

/-- **The chain reading agrees with the extractor's without preset edges.** -/
theorem chainReadingAgrees : ChainReadingAgrees := by
  intro α A Q hA
  have hrun := prEvent_logged_not_chainInv_le A Q hA
  have hmono : Pr{let z ← (simulateQ loggedRandomPermutationOracles A).run ([], [])}[
      ¬ ((∀ seed x, x ∈ chainList seed z.2.2 ↔ x ∈ queriedList seed z.2.2) ∧
        lookupEvaluation (chainEvaluations z.2.2) =
          lookupEvaluation (keccakEvaluationsOfTranscript z.2.2))] ≤
      Pr{let z ← (simulateQ loggedRandomPermutationOracles A).run ([], [])}[
        ¬ ChainInv (replayOfT z.2.2)] := by
    refine prEvent_mono_of_support _ _ _ fun z hz hn hI ↦ hn ?_
    obtain ⟨hpp, hed, hfw, -⟩ := simulateQ_run_preservesInv _ _ preservesInv_agree A _ agreeInv_nil
      z hz
    refine readings_agree hI (fun x y h ↦ hed ▸ hfw x y h) fun x y y' h h' ↦ ?_
    have e1 := forwardLookup_of_mem hpp (hfw x y h)
    have e2 := forwardLookup_of_mem hpp (hfw x y' h')
    rw [e1] at e2
    exact Option.some_inj.mp e2
  rcases agreeBound_le Q with hb | hb
  · exact hmono.trans (hrun.trans hb)
  · exact (prEvent_le_one ..).trans hb

end Recursion.Salted

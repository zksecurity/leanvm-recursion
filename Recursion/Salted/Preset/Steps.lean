/-
  Recursion.Salted.Preset.Steps

  One step of the lazy permutation and of the simulation of the list from a good state: the
  probability that it leaves the good states.
-/

import Recursion.Salted.Preset.Reach
import Recursion.Salted.Ideal.Transfer

/-!
# A step from a good state

A fresh answer of the lazy permutation with edges `L` is uniform outside at most `|L|` states, so an
event of it has at most the probability of the event over a uniform state times
`fresh |L| = 2^1600 / (2^1600 - |L|)` (`prEvent_uniformAvoiding_le`). The bad fresh answers
(`BadFwd`, `BadInv`) have probability at most `|E₀|·2^-1600 + (|E₀| + |L| + 1)·2^-512` over a
uniform state (`sum_badFwd_le`, `sum_badInv_le`). So a step from good edges leaves the good states
with probability at most `stepBound |E₀| |L|` (`stepBound`):

* a forward query of the lazy permutation at a state that is not an input of the list
  (`lazy_forward_good_le`), and every step of the simulation of the list (`presetLazy_good_le`);
* a coin leaves the edges alone.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash Recursion.Rom
open Recursion.Split (cap8 zero8 sum_cap8_le sum_laneDigest_le sum_ind_mem_le card_kstate_ennreal)
open Common (PermutationEdges PermutationQuery forwardLookup inverseLookup uniformAvoiding
  lazyRandomPermutation lazyRandomPermutationOracles RandomPermutationOracles queryPermutation)
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## A fresh answer -/

/-- **The factor of a fresh answer** after `m` edges: `2^1600 / (2^1600 - m)`. -/
noncomputable def fresh (m : ℕ) : ℝ≥0∞ := 2 ^ 1600 / ((2 ^ 1600 - m : ℕ) : ℝ≥0∞)

theorem two_pow_ne_zero (n : ℕ) : (2 ^ n : ℝ≥0∞) ≠ 0 := pow_ne_zero _ two_ne_zero

theorem two_pow_ne_top (n : ℕ) : (2 ^ n : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top

theorem one_le_fresh (m : ℕ) : 1 ≤ fresh m := by
  rw [fresh, ← ENNReal.div_self (two_pow_ne_zero 1600) (two_pow_ne_top 1600)]
  refine ENNReal.div_le_div_left ?_ _
  exact_mod_cast Nat.sub_le (2 ^ 1600) m

theorem fresh_mono {m m' : ℕ} (h : m ≤ m') : fresh m ≤ fresh m' := by
  unfold fresh
  gcongr

/-- At least `2^1600 - |l|` states are outside a list. -/
theorem card_filter_notMem_ge (l : List KeccakState) {_ : DecidablePred fun y ↦ y ∉ l} :
    2 ^ 1600 - l.length ≤ (Finset.univ.filter fun y ↦ y ∉ l).card := by
  classical
  calc 2 ^ 1600 - l.length ≤ 2 ^ 1600 - l.toFinset.card := Nat.sub_le_sub_left
        (List.toFinset_card_le l) _
    _ = (Finset.univ \ l.toFinset).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_kstate]
    _ ≤ _ := Finset.card_le_card fun y hy ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hy

/-- **An event of a fresh answer** is at most its probability over a uniform state times the
fresh factor. -/
theorem prEvent_uniformAvoiding_le (inst : Fintype KeccakState) (l : List KeccakState)
    (R : KeccakState → Prop) :
    Pr{let y ← @uniformAvoiding KeccakState _ inst _ l}[R y] ≤
      (∑ u ∈ @Finset.univ KeccakState instFintypeKState, ind (R u)) / 2 ^ 1600 *
        fresh l.length := by
  classical
  obtain rfl : inst = instFintypeKState := Subsingleton.elim _ _
  have hsplit : (∑ u, ind (R u)) / 2 ^ 1600 * fresh l.length =
      (∑ u, ind (R u)) / ((2 ^ 1600 - l.length : ℕ) : ℝ≥0∞) := by
    rw [fresh, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc _ (2 ^ 1600),
      ENNReal.inv_mul_cancel (two_pow_ne_zero 1600) (two_pow_ne_top 1600), one_mul]
  by_cases h : ∃ y, y ∉ l
  · rw [Common.prEvent_uniformAvoiding h, hsplit, sum_ind_eq_card]
    refine ENNReal.div_le_div ?_ ?_
    · exact_mod_cast Finset.card_le_card fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hy.2
    · exact_mod_cast card_filter_notMem_ge l
  · have e : uniformAvoiding l = $ᵗ KeccakState := by
      simp only [Common.uniformAvoiding, h, ↓reduceDIte]
    rw [e, SampleableType.prEvent_uniformSample, card_kstate, ← sum_ind_eq_card]
    calc (∑ u, ind (R u)) / ((2 ^ 1600 : ℕ) : ℝ≥0∞) = (∑ u, ind (R u)) / 2 ^ 1600 * 1 := by
          rw [mul_one]; norm_cast
      _ ≤ _ := mul_le_mul' le_rfl (one_le_fresh _)

/-! ## The bad answers, counted -/

theorem sum_ind_eq_le (x : KeccakState) :
    (∑ u : KeccakState, ind (id u = x)) / 2 ^ 1600 ≤ (2 ^ 1600 : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.div_eq_inv_mul]
  refine mul_le_of_le_one_right' (sum_ind_le_one fun u u' hu hu' ↦ hu.trans hu'.symm)

/-- **The bound of a step** with `P` preset edges and `m` edges: `(P·2^-1600 + (P + m + 1)·2^-512)`
times the fresh factor. -/
noncomputable def stepBound (P m : ℕ) : ℝ≥0∞ :=
  ((P : ℝ≥0∞) * (2 ^ 1600)⁻¹ + ((P + m + 1 : ℕ) : ℝ≥0∞) * (2 ^ 512)⁻¹) * fresh m

theorem stepBound_mono {P P' m m' : ℕ} (hP : P ≤ P') (hm : m ≤ m') :
    stepBound P m ≤ stepBound P' m' := by
  unfold stepBound
  gcongr
  · exact fresh_mono hm

theorem sum_badFwd_le (E₀ L : PermutationEdges KeccakState) (x : KeccakState) :
    (∑ u, ind (BadFwd E₀ L x u)) / 2 ^ 1600 ≤
      (E₀.length : ℝ≥0∞) * (2 ^ 1600)⁻¹ +
        ((E₀.length + L.length + 1 : ℕ) : ℝ≥0∞) * (2 ^ 512)⁻¹ := by
  have h1 := sum_ind_mem_le id (E₀.map Prod.snd) _ sum_ind_eq_le
  have h2 := sum_ind_mem_le cap8 ((E₀.map Prod.fst).map cap8) _ sum_cap8_le
  have h3 := sum_ind_mem_le cap8 ((x :: L.map Prod.fst).map cap8) _ sum_cap8_le
  simp only [List.length_map, List.length_cons, id] at h1 h2 h3
  calc (∑ u, ind (BadFwd E₀ L x u)) / 2 ^ 1600
      ≤ (∑ u, (ind (u ∈ E₀.map Prod.snd) + ind (cap8 u ∈ (E₀.map Prod.fst).map cap8) +
          ind (cap8 u ∈ (x :: L.map Prod.fst).map cap8))) / 2 ^ 1600 := by
        gcongr with u
        refine (ind_or_le _ _).trans ?_
        rw [add_assoc]
        exact add_le_add le_rfl (ind_or_le _ _)
    _ = (∑ u, ind (u ∈ E₀.map Prod.snd)) / 2 ^ 1600 +
          (∑ u, ind (cap8 u ∈ (E₀.map Prod.fst).map cap8)) / 2 ^ 1600 +
          (∑ u, ind (cap8 u ∈ (x :: L.map Prod.fst).map cap8)) / 2 ^ 1600 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ENNReal.add_div, ENNReal.add_div]
    _ ≤ (E₀.length : ℝ≥0∞) * (2 ^ 1600)⁻¹ + (E₀.length : ℝ≥0∞) * (2 ^ 512)⁻¹ +
          ((L.length + 1 : ℕ) : ℝ≥0∞) * (2 ^ 512)⁻¹ := by
        exact add_le_add (add_le_add h1 h2) (by exact_mod_cast h3)
    _ = _ := by
        rw [add_assoc, ← add_mul]
        congr 2
        push_cast
        ring

theorem sum_badInv_le (E₀ L : PermutationEdges KeccakState) :
    (∑ u, ind (BadInv E₀ L u)) / 2 ^ 1600 ≤
      (E₀.length : ℝ≥0∞) * (2 ^ 1600)⁻¹ +
        ((E₀.length + L.length + 1 : ℕ) : ℝ≥0∞) * (2 ^ 512)⁻¹ := by
  have h1 := sum_ind_mem_le id (E₀.map Prod.fst) _ sum_ind_eq_le
  have h2 := sum_ind_mem_le cap8 (zero8 :: (L.map Prod.snd).map cap8) _ sum_cap8_le
  simp only [List.length_map, List.length_cons, id] at h1 h2
  calc (∑ u, ind (BadInv E₀ L u)) / 2 ^ 1600
      ≤ (∑ u, (ind (u ∈ E₀.map Prod.fst) +
          ind (cap8 u ∈ zero8 :: (L.map Prod.snd).map cap8))) / 2 ^ 1600 := by
        gcongr with u
        exact ind_or_le _ _
    _ = (∑ u, ind (u ∈ E₀.map Prod.fst)) / 2 ^ 1600 +
          (∑ u, ind (cap8 u ∈ zero8 :: (L.map Prod.snd).map cap8)) / 2 ^ 1600 := by
        rw [Finset.sum_add_distrib, ENNReal.add_div]
    _ ≤ (E₀.length : ℝ≥0∞) * (2 ^ 1600)⁻¹ + ((L.length + 1 : ℕ) : ℝ≥0∞) * (2 ^ 512)⁻¹ := by
        exact add_le_add h1 (by exact_mod_cast h2)
    _ ≤ _ := by
        gcongr
        omega

/-! ## One step from a good state -/

variable {ρ : Digest} {σo : Option Digest} {E₀ : PermutationEdges KeccakState}

theorem prEvent_pure_not_good {α : Type} (a : α) {L : PermutationEdges KeccakState}
    (hg : Good ρ σo E₀ L) :
    Pr{let z ← (pure (a, L) : ProbComp (α × PermutationEdges KeccakState))}[¬ Good ρ σo E₀ z.2] =
      0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ by
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h hg

/-- **A forward query of the lazy permutation** at a state that is not an input of the list leaves
good edges good except with probability at most `stepBound |E₀| |L|`. -/
theorem lazy_forward_good_le {L : PermutationEdges KeccakState} (hg : Good ρ σo E₀ L)
    {x : KeccakState} (hx : x ∉ E₀.map Prod.fst) :
    Pr{let z ← (lazyRandomPermutationOracles (.inr (.forward x))).run L}[¬ Good ρ σo E₀ z.2] ≤
      stepBound E₀.length L.length := by
  simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk]
  rcases forwardLookup L x with _ | y
  · rw [prEvent_map]
    refine (prEvent_mono _ _ (fun y ↦ BadFwd E₀ L x y) fun y hy ↦
      by_contra fun hb ↦ hy (good_cons_fwd' hg hx hb)).trans ?_
    refine (prEvent_uniformAvoiding_le _ _ _).trans ?_
    rw [List.length_map, stepBound]
    exact mul_le_mul' (sum_badFwd_le E₀ L x) le_rfl
  · rw [prEvent_pure_not_good _ hg]
    exact zero_le

/-- **An inverse query of the lazy permutation** at a state that is not an output of the list
leaves good edges good except with probability at most `stepBound |E₀| |L|`. -/
theorem lazy_inverse_good_le {L : PermutationEdges KeccakState} (hg : Good ρ σo E₀ L)
    {y : KeccakState} (hy : y ∉ E₀.map Prod.snd) :
    Pr{let z ← (lazyRandomPermutationOracles (.inr (.inverse y))).run L}[¬ Good ρ σo E₀ z.2] ≤
      stepBound E₀.length L.length := by
  simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk]
  rcases inverseLookup L y with _ | x
  · rw [prEvent_map]
    refine (prEvent_mono _ _ (fun x ↦ BadInv E₀ L x) fun x hx ↦
      by_contra fun hb ↦ hx (good_cons_inv' hg hy hb)).trans ?_
    refine (prEvent_uniformAvoiding_le _ _ _).trans ?_
    rw [List.length_map, stepBound]
    exact mul_le_mul' (sum_badInv_le E₀ L) le_rfl
  · rw [prEvent_pure_not_good _ hg]
    exact zero_le

theorem lazy_coin_support {n : ℕ} {L : PermutationEdges KeccakState}
    {z : RandomPermutationOracles.Range (.inl n) × PermutationEdges KeccakState}
    (hz : z ∈ support ((lazyRandomPermutationOracles (.inl n)).run L)) : z.2 = L := by
  simp only [lazyRandomPermutationOracles, liftM, StateT.run_monadLift, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨a, -, rfl⟩ := hz
  rfl

theorem lazy_coin_good {n : ℕ} {L : PermutationEdges KeccakState} (hg : Good ρ σo E₀ L) :
    Pr{let z ← (lazyRandomPermutationOracles (.inl n)).run L}[¬ Good ρ σo E₀ z.2] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun _ hz h ↦ h (lazy_coin_support hz ▸ hg)

/-- **A step of the simulation of the list** leaves good edges good except with probability at
most its cost times `stepBound |E₀| |L|`. -/
theorem presetLazy_good_le {L : PermutationEdges KeccakState} (hg : Good ρ σo E₀ L)
    (t : RandomPermutationOracles.Domain) :
    Pr{let z ← (presetLazy E₀ t).run L}[¬ Good ρ σo E₀ z.2] ≤
      Common.permutationCallCost t * stepBound E₀.length L.length := by
  rcases t with n | q
  · rw [presetLazy_coin, lazy_coin_good hg]
    exact zero_le
  · simp only [Common.permutationCallCost, Nat.cast_one, one_mul]
    cases q with
    | forward x =>
      rcases hx : forwardLookup E₀ x with _ | y
      · rw [presetLazy_forward_none hx]
        exact lazy_forward_good_le hg (Common.fwdLookup_eq_none_iff.mp hx)
      · rw [presetLazy_forward_some hx, StateT.run_pure, prEvent_pure_not_good _ hg]
        exact zero_le
    | inverse y =>
      rcases hy : inverseLookup E₀ y with _ | x
      · rw [presetLazy_inverse_none hy]
        exact lazy_inverse_good_le hg (Common.invLookup_eq_none_iff.mp hy)
      · rw [presetLazy_inverse_some hy, StateT.run_pure, prEvent_pure_not_good _ hg]
        exact zero_le

theorem length_lazy_le {L : PermutationEdges KeccakState} (t : RandomPermutationOracles.Domain)
    {z : RandomPermutationOracles.Range t × PermutationEdges KeccakState}
    (hz : z ∈ support ((lazyRandomPermutationOracles t).run L)) :
    z.2.length ≤ L.length + Common.permutationCallCost t := by
  rcases t with n | q
  · rw [lazy_coin_support hz]
    exact Nat.le_add_right _ _
  · simp only [Common.permutationCallCost]
    cases q with
    | forward x =>
      simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact Nat.le_add_right _ _
      · simp only [support_map, Set.mem_image] at hz
        obtain ⟨y, -, rfl⟩ := hz
        simp
    | inverse y =>
      simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact Nat.le_add_right _ _
      · simp only [support_map, Set.mem_image] at hz
        obtain ⟨x, -, rfl⟩ := hz
        simp

theorem length_presetLazy_le {L : PermutationEdges KeccakState}
    (t : RandomPermutationOracles.Domain)
    {z : RandomPermutationOracles.Range t × PermutationEdges KeccakState}
    (hz : z ∈ support ((presetLazy E₀ t).run L)) :
    z.2.length ≤ L.length + Common.permutationCallCost t := by
  rcases t with n | q
  · rw [presetLazy_coin] at hz
    exact length_lazy_le _ hz
  · cases q with
    | forward x =>
      rcases hx : forwardLookup E₀ x with _ | y
      · rw [presetLazy_forward_none hx] at hz
        exact length_lazy_le _ hz
      · rw [presetLazy_forward_some hx, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        exact Nat.le_add_right _ _
    | inverse y =>
      rcases hy : inverseLookup E₀ y with _ | x
      · rw [presetLazy_inverse_none hy] at hz
        exact length_lazy_le _ hz
      · rw [presetLazy_inverse_some hy, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        exact Nat.le_add_right _ _

/-! ## The simulation of the list from a good state -/

open Classical in
/-- **A run of the simulation of the list** of at most `Q` calls of `π` and `π⁻¹`, from at most
`e - Q` edges, ends in a state that is not good with probability at most `[not good at the start]
+ Q · stepBound P₀ e`. -/
theorem prEvent_presetLazy_not_good_le {α : Type} (P₀ e : ℕ) (hE : E₀.length ≤ P₀)
    (oa : OracleComp RandomPermutationOracles α) (Q : ℕ)
    (hQ : Common.QueryCostAtMost oa Common.permutationCallCost Q)
    (L : PermutationEdges KeccakState) (hL : L.length + Q ≤ e) :
    Pr{let z ← (simulateQ (presetLazy E₀) oa).run L}[¬ Good ρ σo E₀ z.2] ≤
      (if ¬ Good ρ σo E₀ L then 1 else 0) + Q * stepBound P₀ e := by
  classical
  refine Common.prEvent_run_bad_le (presetLazy E₀) (fun L ↦ ¬ Good ρ σo E₀ L) (fun _ ↦ True)
    Common.permutationCallCost List.length e (stepBound P₀ e) (fun _ _ _ _ _ ↦ trivial)
    (fun t _ _ z hz ↦ length_presetLazy_le t hz) (fun t L _ hg hs ↦ ?_) oa Q hQ L trivial hL
  refine (presetLazy_good_le (not_not.mp hg) t).trans (mul_le_mul' le_rfl (stepBound_mono hE ?_))
  have : Common.permutationCallCost t ≤ 1 := by rcases t <;> simp [Common.permutationCallCost]
  omega

end Recursion.Salted

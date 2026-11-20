/-
  Recursion.Salted.Preset.Rooted

  Computations whose forward queries start at a root or keep the capacity of an earlier answer, and
  the probability that their run against the lazy permutation leaves the good states.
-/

import Recursion.Salted.Preset.Steps

/-!
# Rooted computations

A computation over the model's oracles is **rooted** (`RootedR roots X hist`) if it makes no
inverse query and every forward query is a root or has the capacity of an earlier answer of the
computation (`hist`, newest first). Rooted computations compose (`RootedR.bind`).

From good edges in which every earlier answer is the answer of an edge with a reached input, every
forward query of a rooted computation is reached, so it is not an input of the list, and its run
against the lazy permutation of at most `Q` calls of `π` leaves the good states with probability at
most `Q · stepBound P₀ e` (`prEvent_rooted_not_good_le`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash Recursion.Rom
open Recursion.Split (cap8 zero8)
open Common (PermutationEdges PermutationQuery forwardLookup inverseLookup uniformAvoiding
  lazyRandomPermutation lazyRandomPermutationOracles RandomPermutationOracles queryPermutation)
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The discipline -/

/-- **A rooted computation**: it makes no inverse query, and every forward query is a root or has
the capacity of an earlier answer of the computation (`hist`, newest first). -/
def RootedR (roots : KeccakState → Prop) {α : Type} :
    OracleComp RandomPermutationOracles α → List KeccakState → Prop
  | .pure _, _ => True
  | .liftBind (.inl _) k, hist => ∀ u, RootedR roots (k u) hist
  | .liftBind (.inr (.forward x)) k, hist =>
      (roots x ∨ ∃ y ∈ hist, cap8 x = cap8 y) ∧ ∀ y, RootedR roots (k y) (y :: hist)
  | .liftBind (.inr (.inverse _)) _, _ => False

variable {roots : KeccakState → Prop}

theorem rootedR_query_bind {α : Type} (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t → OracleComp RandomPermutationOracles α)
    (hist : List KeccakState) :
    RootedR roots (liftM (RandomPermutationOracles.query t) >>= k) hist ↔
      match t with
      | .inl _ => ∀ u, RootedR roots (k u) hist
      | .inr (.forward x) =>
          (roots x ∨ ∃ y ∈ hist, cap8 x = cap8 y) ∧ ∀ y, RootedR roots (k y) (y :: hist)
      | .inr (.inverse _) => False := by
  rcases t with n | q
  · exact Iff.rfl
  · cases q <;> exact Iff.rfl

/-- **More earlier answers.** -/
theorem RootedR.of_subset {α : Type} {X : OracleComp RandomPermutationOracles α}
    {hist hist' : List KeccakState} (hX : RootedR roots X hist) (hs : hist ⊆ hist') :
    RootedR roots X hist' := by
  induction X using OracleComp.inductionOn generalizing hist hist' with
  | pure a => trivial
  | query_bind t k ih =>
    rw [rootedR_query_bind] at hX ⊢
    rcases t with n | q
    · exact fun u ↦ ih u (hX u) hs
    · cases q with
      | forward x =>
        refine ⟨?_, fun y ↦ ih y (hX.2 y) (List.cons_subset_cons y hs)⟩
        rcases hX.1 with h | ⟨y, hy, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨y, hs hy, h⟩
      | inverse y => exact hX.elim

/-- **Sequencing.** -/
theorem RootedR.bind {α β : Type} {X : OracleComp RandomPermutationOracles α}
    {f : α → OracleComp RandomPermutationOracles β} {hist : List KeccakState}
    (hX : RootedR roots X hist) (hf : ∀ a, RootedR roots (f a) []) :
    RootedR roots (X >>= f) hist := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => simpa using (hf a).of_subset (List.nil_subset _)
  | query_bind t k ih =>
    rw [bind_assoc]
    rw [rootedR_query_bind] at hX ⊢
    rcases t with n | q
    · exact fun u ↦ ih u (hX u)
    · cases q with
      | forward x => exact ⟨hX.1, fun y ↦ ih y (hX.2 y)⟩
      | inverse y => exact hX.elim

/-! ## The run from good edges -/

/-- **A step, then a continuation**: an event of the continuation that is at most `[bad'] + b`
from every outcome of the step gives, after the step, at most the step's `bad'` plus `b`. -/
theorem prEvent_bind_le_of_step {β γ : Type} (mx : ProbComp β) (f : β → ProbComp γ)
    (bad : γ → Prop) (bad' : β → Prop) {a b : ℝ≥0∞} (h₁ : Pr{let z ← mx}[bad' z] ≤ a)
    (h₂ : ∀ z ∈ support mx, Pr{let y ← f z}[bad y] ≤ ind (bad' z) + b) :
    Pr{let y ← mx >>= f}[bad y] ≤ a + b := by
  classical
  let : MeasurableSpace β := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete]
  calc ∫⁻ z, Pr{let y ← f z}[bad y] ∂𝒟[mx]
      ≤ ∫⁻ z, (ind (bad' z) + b) ∂𝒟[mx] := by
        apply lintegral_mono_ae
        filter_upwards [ae_evalDist_of_forall_mem_support _ h₂] with z hz using hz
    _ ≤ Pr{let z ← mx}[bad' z] + b := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
        refine add_le_add (le_of_eq ?_) (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))
        rw [prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
        exact lintegral_congr fun z ↦ by by_cases h : bad' z <;> simp [h, Set.indicator, ind]
    _ ≤ a + b := add_le_add h₁ le_rfl

variable {ρ : Digest} {σo : Option Digest} {E₀ : PermutationEdges KeccakState}

/-- Every earlier answer is the answer of an edge with a reached input. -/
def AnswersReached (ρ : Digest) (σo : Option Digest) (L : PermutationEdges KeccakState)
    (hist : List KeccakState) : Prop :=
  ∀ y ∈ hist, ∃ x, (x, y) ∈ L ∧ Reach ρ σo L x

/-- **A rooted run from good edges**: a rooted computation of at most `Q` calls of `π`, from good
edges in which every earlier answer is the answer of an edge with a reached input and at most
`e - Q` edges, ends in a state that is not good with probability at most `[not good at the start]
+ Q · stepBound P₀ e`. -/
theorem prEvent_rooted_not_good_le {α : Type} (P₀ e : ℕ) (hE : E₀.length ≤ P₀)
    (oa : OracleComp RandomPermutationOracles α) :
    ∀ (hist : List KeccakState) (Q : ℕ) (L : PermutationEdges KeccakState),
      RootedR (IsRoot ρ σo) oa hist →
      Common.QueryCostAtMost oa Common.permutationCallCost Q → L.length + Q ≤ e →
      (Good ρ σo E₀ L → AnswersReached ρ σo L hist) →
      Pr{let z ← (simulateQ lazyRandomPermutationOracles oa).run L}[¬ Good ρ σo E₀ z.2] ≤
        ind (¬ Good ρ σo E₀ L) + Q * stepBound P₀ e := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro hist Q L _ _ _ _
    simp only [simulateQ_pure, StateT.run_pure]
    by_cases hg : Good ρ σo E₀ L
    · rw [prEvent_pure_not_good _ hg]
      exact zero_le
    · rw [ind_of hg]
      exact (prEvent_le_one ..).trans le_self_add
  | query_bind t k ih =>
    intro hist Q L hR hQ hL hh
    rw [Common.isWeightBound_query_bind_iff] at hQ
    obtain ⟨hwt, hk⟩ := hQ
    by_cases hg : Good ρ σo E₀ L
    swap
    · rw [ind_of hg]
      exact (prEvent_le_one ..).trans le_self_add
    rw [ind_of_not (not_not.mpr hg), zero_add]
    rw [rootedR_query_bind] at hR
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases t with n | q
    · simp only [Common.permutationCallCost, Nat.sub_zero] at hk ⊢
      have h := prEvent_bind_le_of_step ((lazyRandomPermutationOracles (.inl n)).run L)
        (fun z ↦ (simulateQ lazyRandomPermutationOracles (k z.1)).run z.2)
        (fun z : α × PermutationEdges KeccakState ↦ ¬ Good ρ σo E₀ z.2)
        (fun z : Fin (n + 1) × PermutationEdges KeccakState ↦ ¬ Good ρ σo E₀ z.2)
        (le_of_eq (lazy_coin_good hg)) fun z hz ↦ by
          rw [lazy_coin_support hz]
          exact ih z.1 hist Q L (hR z.1) (hk z.1) hL hh
      rwa [zero_add] at h
    · cases q with
      | forward x =>
        have hreach : Reach ρ σo L x := by
          rcases hR.1 with hr | ⟨y₀, hy₀, hc⟩
          · exact .root hr
          · obtain ⟨x', he, hr'⟩ := hh hg y₀ hy₀
            exact .step he hr' hc
        simp only [Common.permutationCallCost] at hwt hk ⊢
        have hL1 : L.length ≤ e := by omega
        refine (prEvent_bind_le_of_step ((lazyRandomPermutationOracles (.inr (.forward x))).run L)
          (fun z ↦ (simulateQ lazyRandomPermutationOracles (k z.1)).run z.2)
          (fun z : α × PermutationEdges KeccakState ↦ ¬ Good ρ σo E₀ z.2)
          (fun z : KeccakState × PermutationEdges KeccakState ↦ ¬ Good ρ σo E₀ z.2)
          (b := ((Q - 1 : ℕ) : ℝ≥0∞) * stepBound P₀ e)
          ((lazy_forward_good_le hg (hg.not_mem_fst hreach)).trans
            (stepBound_mono hE hL1)) fun z hz ↦ ?_).trans (le_of_eq ?_)
        · have hsuf := lazyOracles_suffix hz
          have hlen := length_lazy_le _ hz
          simp only [Common.permutationCallCost] at hlen
          refine ih z.1 (z.1 :: hist) (Q - 1) z.2 (hR.2 z.1) (hk z.1) (by omega) fun hg' y hy ↦ ?_
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨x, lazyOracles_forward_mem hz, hreach.mono fun e he ↦ hsuf.subset he⟩
          · obtain ⟨x', he, hr'⟩ := hh hg y hy
            exact ⟨x', hsuf.subset he, hr'.mono fun e he ↦ hsuf.subset he⟩
        · rw [← one_add_mul]
          congr 1
          rw [← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add]
          congr 1
          omega
      | inverse y => exact hR.elim

end Recursion.Salted

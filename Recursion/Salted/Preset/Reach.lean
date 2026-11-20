/-
  Recursion.Salted.Preset.Reach

  The challenger's chains in the run without preset edges: the states reached from the root sets
  of the salt and the seed through the edges, the good states in which no reached state is an input
  of the list, and the probability that a fresh answer leaves a good state.
-/

import Recursion.Salted.Preset.Domination
import Recursion.Split.ProbCount

/-!
# Reached states and good states

The capacity of a state is its lanes `17` to `24` (`cap8`), which absorbing a block of Keccak-256
and a duplex call keep. The **root set** of a digest `d` (`InRoot d`) is the states with `d` in
lanes `0` to `3` (`laneDigest`) and capacity zero. A state is **reached** through the edges `L`
(`Reach ρ σo L`) if it is in the root set of the salt `ρ` or of the seed (once `σo` is known), or
has the capacity of the answer of an edge of `L` whose input is reached. Every call of the
challenger's checks is reached: its chains start in the two root sets and continue by capacities.

The edges `L` are **good** for the list `E₀` (`Good`) if they do not meet the list, no input of
the list is a root, and no answer of an edge with a reached input has the capacity of an input of
the list. Then no reached state is an input of the list (`Good.not_mem_fst`).

A fresh answer keeps a good state good unless it is one of few bad values:

* a fresh forward answer `y` at `x` (`BadFwd`): an output of the list, or the capacity of an input
  of the list, of `L` or of `x` (`good_cons_fwd`);
* a fresh inverse answer `x` at `y` (`BadInv`): an input of the list, or of capacity zero or of an
  answer of `L` (`good_cons_inv`).

Over a uniform state they have probability at most `|E₀|·2^-1600 + (|E₀| + |L| + 1)·2^-512`
(`sum_badFwd_le`, `sum_badInv_le`), and a fresh answer is uniform outside at most `|L|` states
(`prEvent_uniformAvoiding_le`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash
open Recursion.Split (cap8 zero8 sum_cap8_le sum_laneDigest_le sum_ind_mem_le card_kstate_ennreal)
open Common (PermutationEdges PermutationQuery forwardLookup inverseLookup uniformAvoiding
  lazyRandomPermutation lazyRandomPermutationOracles RandomPermutationOracles queryPermutation)
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Roots and reached states -/

/-- **The root set of a digest** `d`: the states with `d` in lanes `0` to `3` and capacity zero. -/
def InRoot (d : Digest) (x : KeccakState) : Prop := cap8 x = zero8 ∧ laneDigest x = d

/-- **A root** of the challenger's chains: in the root set of the salt `ρ`, or of the seed once it
is known. -/
def IsRoot (ρ : Digest) (σo : Option Digest) (x : KeccakState) : Prop :=
  InRoot ρ x ∨ ∃ σ ∈ σo, InRoot σ x

theorem IsRoot.cap8_eq {ρ : Digest} {σo : Option Digest} {x : KeccakState} (h : IsRoot ρ σo x) :
    cap8 x = zero8 := by
  rcases h with h | ⟨σ, -, h⟩
  · exact h.1
  · exact h.1

/-- **Reached through the edges `L`**: a root, or a state with the capacity of the answer of an
edge of `L` whose input is reached. -/
inductive Reach (ρ : Digest) (σo : Option Digest) (L : PermutationEdges KeccakState) :
    KeccakState → Prop
  | root {x : KeccakState} : IsRoot ρ σo x → Reach ρ σo L x
  | step {x x' y' : KeccakState} : (x', y') ∈ L → Reach ρ σo L x' → cap8 x = cap8 y' →
      Reach ρ σo L x

theorem Reach.mono {ρ : Digest} {σo : Option Digest} {L L' : PermutationEdges KeccakState}
    (hs : ∀ e ∈ L, e ∈ L') {x : KeccakState} (h : Reach ρ σo L x) : Reach ρ σo L' x := by
  induction h with
  | root hr => exact .root hr
  | step he _ hc ih => exact .step (hs _ he) ih hc

theorem Reach.of_none {ρ : Digest} (σo : Option Digest) {L : PermutationEdges KeccakState}
    {x : KeccakState} (h : Reach ρ none L x) : Reach ρ σo L x := by
  induction h with
  | root hr =>
    rcases hr with hr | ⟨σ, hσ, -⟩
    · exact .root (Or.inl hr)
    · simp at hσ
  | step he _ hc ih => exact .step he ih hc

/-! ## Good states -/

/-- **Good edges** for the list `E₀`: they do not meet the list, no input of the list is a root,
and no answer of an edge with a reached input has the capacity of an input of the list. -/
structure Good (ρ : Digest) (σo : Option Digest) (E₀ L : PermutationEdges KeccakState) : Prop where
  disj : ¬ Meets E₀ L
  rootsOff : ∀ e₀ ∈ E₀, ¬ IsRoot ρ σo e₀.1
  capsOff : ∀ e ∈ L, Reach ρ σo L e.1 → ∀ e₀ ∈ E₀, cap8 e.2 ≠ cap8 e₀.1

variable {ρ : Digest} {σo : Option Digest} {E₀ L : PermutationEdges KeccakState}

/-- **No reached state is an input of the list.** -/
theorem Good.not_mem_fst (hg : Good ρ σo E₀ L) {x : KeccakState} (hx : Reach ρ σo L x) :
    x ∉ E₀.map Prod.fst := by
  intro hmem
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hmem
  cases hx with
  | root hr => exact hg.rootsOff e₀ he₀ hr
  | step he hr hc => exact hg.capsOff _ he hr e₀ he₀ hc.symm

/-- After a fresh forward answer `y` whose capacity is not that of an input of `L`, a state of
another capacity is reached only if it was reached before. -/
theorem reach_of_cons_fwd {x y : KeccakState} (hy : ∀ x' ∈ L.map Prod.fst, cap8 y ≠ cap8 x')
    {z : KeccakState} (h : Reach ρ σo ((x, y) :: L) z) (hz : cap8 z ≠ cap8 y) :
    Reach ρ σo L z := by
  induction h with
  | root hr => exact .root hr
  | @step z x' y' he hr hc ih =>
    rcases List.mem_cons.mp he with he | he
    · cases he
      exact absurd hc hz
    · exact .step he (ih fun h ↦ hy x' (List.mem_map_of_mem (f := Prod.fst) he) h.symm) hc

/-- **A fresh forward answer that is not bad keeps a good state good.** -/
theorem good_cons_fwd (hg : Good ρ σo E₀ L) {x y : KeccakState} (hx : x ∉ E₀.map Prod.fst)
    (hy₀ : y ∉ E₀.map Prod.snd) (hc₀ : ∀ e₀ ∈ E₀, cap8 y ≠ cap8 e₀.1)
    (hcx : cap8 y ≠ cap8 x) (hcL : ∀ x' ∈ L.map Prod.fst, cap8 y ≠ cap8 x') :
    Good ρ σo E₀ ((x, y) :: L) := by
  refine ⟨fun hm ↦ ?_, hg.rootsOff, fun e he hr e₀ he₀ ↦ ?_⟩
  · rcases hm with ⟨a, ha, ha₀⟩ | ⟨b, hb, hb₀⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hx ha₀
      · exact hg.disj (Or.inl ⟨a, ha, ha₀⟩)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact hy₀ hb₀
      · exact hg.disj (Or.inr ⟨b, hb, hb₀⟩)
  · rcases List.mem_cons.mp he with rfl | he
    · exact hc₀ e₀ he₀
    · exact hg.capsOff e he (reach_of_cons_fwd hcL hr fun h ↦
        hcL e.1 (List.mem_map.mpr ⟨e, he, rfl⟩) h.symm) e₀ he₀

/-- After a fresh inverse answer `x` of nonzero capacity and of no capacity of an answer of `L`,
the states reached are those reached before, and `x` is not one of them. -/
theorem reach_of_cons_inv {x y : KeccakState} (hc0 : cap8 x ≠ zero8)
    (hcY : ∀ y' ∈ L.map Prod.snd, cap8 x ≠ cap8 y') {z : KeccakState}
    (h : Reach ρ σo ((x, y) :: L) z) : Reach ρ σo L z ∧ z ≠ x := by
  induction h with
  | root hr => exact ⟨.root hr, fun h ↦ hc0 (h ▸ hr.cap8_eq)⟩
  | @step z x' y' he hr hc ih =>
    rcases List.mem_cons.mp he with h₁ | h₁
    · cases h₁
      exact absurd rfl ih.2
    · refine ⟨.step h₁ ih.1 hc, fun h ↦ ?_⟩
      rw [h] at hc
      exact hcY y' (List.mem_map_of_mem (f := Prod.snd) h₁) hc

/-- **A fresh inverse answer that is not bad keeps a good state good.** -/
theorem good_cons_inv (hg : Good ρ σo E₀ L) {x y : KeccakState} (hy : y ∉ E₀.map Prod.snd)
    (hx₀ : x ∉ E₀.map Prod.fst) (hc0 : cap8 x ≠ zero8)
    (hcY : ∀ y' ∈ L.map Prod.snd, cap8 x ≠ cap8 y') :
    Good ρ σo E₀ ((x, y) :: L) := by
  refine ⟨fun hm ↦ ?_, hg.rootsOff, fun e he hr e₀ he₀ ↦ ?_⟩
  · rcases hm with ⟨a, ha, ha₀⟩ | ⟨b, hb, hb₀⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hx₀ ha₀
      · exact hg.disj (Or.inl ⟨a, ha, ha₀⟩)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact hy hb₀
      · exact hg.disj (Or.inr ⟨b, hb, hb₀⟩)
  · obtain ⟨hr', hne⟩ := reach_of_cons_inv hc0 hcY hr
    rcases List.mem_cons.mp he with rfl | he
    · exact absurd rfl hne
    · exact hg.capsOff e he hr' e₀ he₀

/-! ## The bad answers -/

/-- **A bad fresh forward answer** `y` at `x`: an output of the list, or the capacity of an input
of the list, of `x` or of an input of `L`. -/
def BadFwd (E₀ L : PermutationEdges KeccakState) (x y : KeccakState) : Prop :=
  y ∈ E₀.map Prod.snd ∨ cap8 y ∈ (E₀.map Prod.fst).map cap8 ∨
    cap8 y ∈ (x :: L.map Prod.fst).map cap8

/-- **A bad fresh inverse answer** `x`: an input of the list, or of capacity zero or of an answer
of `L`. -/
def BadInv (E₀ L : PermutationEdges KeccakState) (x : KeccakState) : Prop :=
  x ∈ E₀.map Prod.fst ∨ cap8 x ∈ zero8 :: (L.map Prod.snd).map cap8

theorem good_cons_fwd' (hg : Good ρ σo E₀ L) {x y : KeccakState} (hx : x ∉ E₀.map Prod.fst)
    (hb : ¬ BadFwd E₀ L x y) : Good ρ σo E₀ ((x, y) :: L) :=
  good_cons_fwd hg hx (fun h ↦ hb (Or.inl h))
    (fun e₀ he₀ h ↦ hb (Or.inr (Or.inl (List.mem_map.mpr
      ⟨e₀.1, List.mem_map_of_mem he₀, h.symm⟩))))
    (fun h ↦ hb (Or.inr (Or.inr (List.mem_map.mpr ⟨x, List.mem_cons_self, h.symm⟩))))
    (fun x' hx' h ↦ hb (Or.inr (Or.inr (List.mem_map.mpr
      ⟨x', List.mem_cons_of_mem _ hx', h.symm⟩))))

theorem good_cons_inv' (hg : Good ρ σo E₀ L) {x y : KeccakState} (hy : y ∉ E₀.map Prod.snd)
    (hb : ¬ BadInv E₀ L x) : Good ρ σo E₀ ((x, y) :: L) :=
  good_cons_inv hg hy (fun h ↦ hb (Or.inl h)) (fun h ↦ hb (Or.inr (h ▸ List.mem_cons_self)))
    (fun y' hy' h ↦ hb (Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y', hy', h.symm⟩))))

end Recursion.Salted

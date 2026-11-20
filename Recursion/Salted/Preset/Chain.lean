/-
  Recursion.Salted.Preset.Chain

  The hash of the seed in the run without preset edges: it ends in good edges whose seed is not
  that of an input of the list, except with small probability; and computed again later, it returns
  the same seed and adds no edge.
-/

import Recursion.Salted.Preset.Rooted
import Recursion.Split.Referee
import Recursion.Split.Listing
import LeanVM.Wire.ReadWrite

/-!
# The seed's chain

The salt's string starts with the salt's `32` bytes, so the first call of its hash is in the salt's
root set (`blockInput_inRoot`), and every later call keeps the capacity of the answer before it
(`cap8_blockInput`). From no edge, each call is reached and fresh as long as no fresh answer was bad
(`ChainStart`); the last answer's lanes `0` to `3` are the seed. **`prEvent_chain_le`**: the hash
ends in edges that are good, whose inputs are all reached, and with a seed whose root set holds no
input of the list (`ChainEnd`), except with probability at most
`(n + 1) · stepBound P₀ e + |E₀| · 2^-256 · fresh e` for `n + 1` calls.

**The replay** (`replay_absorbWith`): a hash whose run once ended in edges `L₁` returns the same
digest and leaves the edges alone from every partial bijection that extends `L₁`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash Recursion.Rom
open Recursion.Split (cap8 zero8 sum_laneDigest_le sum_ind_mem_le blockInput cap8_blockInput
  laneDigest_eq)
open Common (PermutationEdges PermutationQuery forwardLookup inverseLookup uniformAvoiding
  lazyRandomPermutation lazyRandomPermutationOracles RandomPermutationOracles queryPermutation)
open LeanVM.Wire (toNat_littleEndianLane lanes_flatMap_wordBytes)
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The root block -/

theorem lane_eq_getD {s : KeccakState} {i : ℕ} (hi : i < 25) : Keccak.lane s i = s[i] := by
  simp [Keccak.lane, Array.getD, hi]

theorem littleEndianLane_congr {bs bs' : List UInt8} {i : ℕ}
    (h : ∀ k < 8, bs.getD (8 * i + k) 0 = bs'.getD (8 * i + k) 0) :
    littleEndianLane bs i = littleEndianLane bs' i := by
  apply UInt64.toNat_inj.mp
  rw [toNat_littleEndianLane, toNat_littleEndianLane]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)]

theorem littleEndianLane_digestBytes (d : Digest) {i : ℕ} (hi : i < 4) :
    littleEndianLane (digestBytes d) i = d[i] := by
  have h := lanes_flatMap_wordBytes [] d.toList
  rw [List.append_nil] at h
  have h' := congrArg (fun l : List UInt64 ↦ l[i]?) h
  simp only [List.getElem?_map,
    Vector.getElem?_toList] at h'
  rw [digestBytes]
  simpa [hi] using h'

theorem lane_blockInput_zero {block : List UInt8} {i : ℕ} (hi : i < 17) :
    Keccak.lane (blockInput (Vector.replicate 25 0) block) i = littleEndianLane block i := by
  rw [blockInput, lane_ofFn _ _ (by omega)]
  simp [hi, Keccak.lane, Array.getD, show i < 25 by omega]

theorem vec4_eq (d : Digest) : (#v[d[0], d[1], d[2], d[3]] : Digest) = d := by
  ext i hi
  interval_cases i <;> rfl

theorem laneDigest_of_lanes {s : KeccakState} {d : Digest}
    (hl : ∀ (i : ℕ) (hi : i < 4), Keccak.lane s i = d[i]) : laneDigest s = d := by
  simp only [laneDigest, hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hl 3 (by omega)]
  exact vec4_eq d

/-- **The first call of a hash of bytes starting with a digest's** is in that digest's root set. -/
theorem blockInput_inRoot {d : Digest} {block : List UInt8}
    (h : ∀ j < 32, block.getD j 0 = (digestBytes d).getD j 0) :
    InRoot d (blockInput (Vector.replicate 25 0) block) := by
  refine ⟨by rw [cap8_blockInput]; rfl, laneDigest_of_lanes fun i hi ↦ ?_⟩
  rw [lane_blockInput_zero (by omega),
    littleEndianLane_congr (bs' := digestBytes d) fun k hk ↦ h _ (by omega),
    littleEndianLane_digestBytes d hi]

theorem getD_take_lt {bs : List UInt8} {j n : ℕ} (hj : j < n) :
    (bs.take n).getD j 0 = bs.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_true]

theorem getD_padBlock_lt {bs : List UInt8} {j : ℕ} (hj : j < bs.length) (h135 : j < 135) :
    (padBlock bs).getD j 0 = bs.getD j 0 := by
  simp only [padBlock, rate, List.getD_eq_getElem?_getD, List.getElem?_modify,
    show ¬ (135 = j) by omega, show ¬ (bs.length = j) by omega, ite_false, Option.map_eq_map,
    Option.map_id', List.getElem?_append_left hj]

/-! ## The chain from no edge -/

variable {ρ : Digest} {E₀ : PermutationEdges KeccakState}

/-- Every input of the edges is reached. -/
def AllReach (ρ : Digest) (σo : Option Digest) (L : PermutationEdges KeccakState) : Prop :=
  ∀ e ∈ L, Reach ρ σo L e.1

theorem AllReach.cons {σo : Option Digest} {L : PermutationEdges KeccakState}
    (h : AllReach ρ σo L) {x y : KeccakState} (hx : Reach ρ σo L x) :
    AllReach ρ σo ((x, y) :: L) := by
  intro e he
  have hs : ∀ e ∈ L, e ∈ (x, y) :: L := fun e he ↦ List.mem_cons_of_mem _ he
  rcases List.mem_cons.mp he with rfl | he
  · exact hx.mono hs
  · exact (h e he).mono hs

/-- **Where the chain stands**: at the zero state with no edge and the salt's bytes ahead, or at
the answer of an edge with a reached input, whose capacity is that of no input. -/
def ChainStart (ρ : Digest) (L : PermutationEdges KeccakState) (st : KeccakState)
    (data : List UInt8) : Prop :=
  (st = Vector.replicate 25 0 ∧ L = [] ∧ 32 ≤ data.length ∧
      ∀ j < 32, data.getD j 0 = (digestBytes ρ).getD j 0) ∨
    ∃ x, (x, st) ∈ L ∧ Reach ρ none L x ∧ ∀ x' ∈ L.map Prod.fst, cap8 st ≠ cap8 x'

/-- **The chain's end**: good edges whose inputs are all reached, and a last answer whose lanes
`0` to `3` are not those of a root of an input of the list. -/
def ChainEnd (ρ : Digest) (E₀ : PermutationEdges KeccakState) (y : KeccakState)
    (L : PermutationEdges KeccakState) : Prop :=
  Good ρ none E₀ L ∧ AllReach ρ none L ∧ ∀ e₀ ∈ E₀, ¬ InRoot (laneDigest y) e₀.1

/-- The next call of the chain is reached and fresh. -/
theorem ChainStart.next {L : PermutationEdges KeccakState} {st : KeccakState} {data : List UInt8}
    (h : ChainStart ρ L st data) {block : List UInt8}
    (hb : 32 ≤ data.length → ∀ j < 32, block.getD j 0 = data.getD j 0) :
    Reach ρ none L (blockInput st block) ∧ forwardLookup L (blockInput st block) = none := by
  rcases h with ⟨rfl, rfl, hlen, hd⟩ | ⟨x, he, hr, hc⟩
  · exact ⟨.root (Or.inl (blockInput_inRoot fun j hj ↦ (hb hlen j hj).trans (hd j hj))), rfl⟩
  · refine ⟨.step he hr (cap8_blockInput _ _), Common.fwdLookup_eq_none_iff.mpr fun hm ↦ ?_⟩
    exact hc _ hm (cap8_blockInput _ _).symm

theorem simulateQ_queryPermutation_run (x : KeccakState) (L : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles (queryPermutation x)).run L =
      (lazyRandomPermutationOracles (.inr (.forward x))).run L := by
  simp only [queryPermutation, simulateQ_spec_query]

theorem absorbBlockWith_eq {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (st : KeccakState) (block : List UInt8) :
    absorbBlockWith π st block = π (blockInput st block) := rfl

/-- **The chain's last call**: from a good state at a reached fresh input, the answer leaves the
chain's end except with probability at most `stepBound |E₀| |L| + |E₀| · 2^-256 · fresh |L|`. -/
theorem prEvent_last_le {L : PermutationEdges KeccakState} {x : KeccakState}
    (hg : Good ρ none E₀ L) (ha : AllReach ρ none L) (hr : Reach ρ none L x)
    (hf : forwardLookup L x = none) :
    Pr{let z ← (lazyRandomPermutationOracles (.inr (.forward x))).run L}[¬ ChainEnd ρ E₀ z.1 z.2] ≤
      stepBound E₀.length L.length + E₀.length * (2 ^ 256 : ℝ≥0∞)⁻¹ * fresh L.length := by
  have himp : ∀ y, ¬ (BadFwd E₀ L x y ∨ laneDigest y ∈ (E₀.map Prod.fst).map laneDigest) →
      ChainEnd ρ E₀ y ((x, y) :: L) := fun y hb ↦ by
    push Not at hb
    refine ⟨good_cons_fwd' hg (hg.not_mem_fst hr) hb.1, ha.cons hr, fun e₀ he₀ hroot ↦ hb.2 ?_⟩
    exact List.mem_map.mpr ⟨e₀.1, List.mem_map_of_mem he₀, hroot.2⟩
  simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk, hf]
  rw [prEvent_map]
  refine (prEvent_mono _ _ (fun y ↦ BadFwd E₀ L x y ∨
    laneDigest y ∈ (E₀.map Prod.fst).map laneDigest) fun y hy ↦
      by_contra fun hb ↦ hy (himp y hb)).trans ?_
  refine (prEvent_uniformAvoiding_le _ _ _).trans ?_
  rw [List.length_map, stepBound, ← add_mul]
  refine mul_le_mul' ?_ le_rfl
  have h2 := sum_ind_mem_le laneDigest ((E₀.map Prod.fst).map laneDigest) _ sum_laneDigest_le
  rw [List.length_map, List.length_map] at h2
  calc (∑ u, ind (BadFwd E₀ L x u ∨ laneDigest u ∈ (E₀.map Prod.fst).map laneDigest)) / 2 ^ 1600
      ≤ (∑ u, (ind (BadFwd E₀ L x u) + ind (laneDigest u ∈ (E₀.map Prod.fst).map laneDigest))) /
          2 ^ 1600 := by
        gcongr with u
        exact ind_or_le _ _
    _ = (∑ u, ind (BadFwd E₀ L x u)) / 2 ^ 1600 +
          (∑ u, ind (laneDigest u ∈ (E₀.map Prod.fst).map laneDigest)) / 2 ^ 1600 := by
        rw [Finset.sum_add_distrib, ENNReal.add_div]
    _ ≤ _ := add_le_add (sum_badFwd_le E₀ L x) h2

/-- **The seed's chain from no edge**: `n + 1` calls from a chain start in good edges whose inputs
are all reached end at the chain's end except with probability at most
`(n + 1) · stepBound P₀ e + P₀ · 2^-256 · fresh e`. -/
theorem prEvent_chain_le (P₀ e : ℕ) (hE : E₀.length ≤ P₀) (n : ℕ) :
    ∀ (st : KeccakState) (data : List UInt8) (L : PermutationEdges KeccakState),
      ChainStart ρ L st data → Good ρ none E₀ L → AllReach ρ none L → L.length + n + 1 ≤ e →
      Pr{let z ← (simulateQ lazyRandomPermutationOracles
          (absorbWith queryPermutation n st data)).run L}[¬ ChainEnd ρ E₀ z.1 z.2] ≤
        (n + 1) * stepBound P₀ e + P₀ * (2 ^ 256 : ℝ≥0∞)⁻¹ * fresh e := by
  induction n with
  | zero =>
    intro st data L hs hg ha hl
    obtain ⟨hr, hf⟩ := hs.next (block := padBlock data) fun hlen j hj ↦
      getD_padBlock_lt (by omega) (by omega)
    simp only [absorbWith, absorbBlockWith_eq, simulateQ_queryPermutation_run]
    refine (prEvent_last_le hg ha hr hf).trans ?_
    rw [Nat.cast_zero, zero_add, one_mul]
    exact add_le_add (stepBound_mono hE (by omega))
      (mul_le_mul' (mul_le_mul' (by exact_mod_cast hE) le_rfl) (fresh_mono (by omega)))
  | succ n ih =>
    intro st data L hs hg ha hl
    obtain ⟨hr, hf⟩ := hs.next (block := data.take rate) fun _ j hj ↦
      getD_take_lt (by unfold rate; omega)
    simp only [absorbWith, absorbBlockWith_eq, simulateQ_bind, StateT.run_bind,
      simulateQ_queryPermutation_run]
    set x := blockInput st (data.take rate)
    refine (prEvent_bind_le_of_step ((lazyRandomPermutationOracles (.inr (.forward x))).run L)
      (fun z ↦ (simulateQ lazyRandomPermutationOracles
        (absorbWith queryPermutation n z.1 (data.drop rate))).run z.2)
      (fun z : KeccakState × PermutationEdges KeccakState ↦ ¬ ChainEnd ρ E₀ z.1 z.2)
      (fun z : KeccakState × PermutationEdges KeccakState ↦ ¬ (Good ρ none E₀ z.2 ∧
        AllReach ρ none z.2 ∧ ChainStart ρ z.2 z.1 (data.drop rate)))
      (a := stepBound P₀ e)
      (b := ((n : ℝ≥0∞) + 1) * stepBound P₀ e + P₀ * (2 ^ 256 : ℝ≥0∞)⁻¹ * fresh e)
      ?_ fun z hz ↦ ?_).trans (le_of_eq ?_)
    · have himp : ∀ y, ¬ BadFwd E₀ L x y → Good ρ none E₀ ((x, y) :: L) ∧
          AllReach ρ none ((x, y) :: L) ∧ ChainStart ρ ((x, y) :: L) y (data.drop rate) :=
        fun y hb ↦ ⟨good_cons_fwd' hg (hg.not_mem_fst hr) hb, ha.cons hr,
          Or.inr ⟨x, List.mem_cons_self, hr.mono fun e he ↦ List.mem_cons_of_mem _ he,
            fun x' hx' h ↦ hb (Or.inr (Or.inr (List.mem_map.mpr
              ⟨x', by simpa using hx', h.symm⟩)))⟩⟩
      simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk, hf]
      rw [prEvent_map]
      refine (prEvent_mono _ _ (fun y ↦ BadFwd E₀ L x y) fun y hy ↦
        by_contra fun hb ↦ hy (himp y hb)).trans ?_
      refine (prEvent_uniformAvoiding_le _ _ _).trans ?_
      rw [List.length_map]
      exact (mul_le_mul' (sum_badFwd_le E₀ L x) le_rfl).trans (stepBound_mono hE (by omega))
    · by_cases hb : Good ρ none E₀ z.2 ∧ AllReach ρ none z.2 ∧ ChainStart ρ z.2 z.1 (data.drop rate)
      · rw [ind_of_not (not_not.mpr hb), zero_add]
        have hlen := length_lazy_le _ hz
        simp only [Common.permutationCallCost] at hlen
        exact ih z.1 (data.drop rate) z.2 hb.2.2 hb.1 hb.2.1 (by omega)
      · rw [ind_of hb]
        exact (prEvent_le_one ..).trans le_self_add
    · push_cast
      ring

/-! ## The replay -/

theorem forwardLookup_of_mem {L : PermutationEdges KeccakState} (hL : Common.IsPartialPerm L)
    {x y : KeccakState} (h : (x, y) ∈ L) : forwardLookup L x = some y := by
  induction L with
  | nil => simp at h
  | cons e L ih =>
    obtain ⟨a, b⟩ := e
    have hL' : Common.IsPartialPerm L := ⟨(List.nodup_cons.mp hL.1).2, (List.nodup_cons.mp hL.2).2⟩
    by_cases hax : a = x
    · subst hax
      simp only [forwardLookup, ↓reduceIte, Option.some.injEq]
      rcases List.mem_cons.mp h with h | h
      · exact (Prod.mk.inj h).2.symm
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) (List.nodup_cons.mp hL.1).1
    · simp only [forwardLookup, hax, ↓reduceIte]
      rcases List.mem_cons.mp h with h | h
      · exact absurd (Prod.mk.inj h).1.symm hax
      · exact ih hL' h

theorem suffix_of_mem_support_lazy {α : Type} (oa : OracleComp RandomPermutationOracles α)
    {L : PermutationEdges KeccakState} {z : α × PermutationEdges KeccakState}
    (hz : z ∈ support ((simulateQ lazyRandomPermutationOracles oa).run L)) : L <:+ z.2 :=
  simulateQ_run_preservesInv lazyRandomPermutationOracles (fun L' ↦ L <:+ L') (fun t s hs w hw ↦ by
    rcases t with n | q
    · rw [lazy_coin_support hw]
      exact hs
    · exact hs.trans (lazyOracles_suffix hw)) oa L (List.suffix_refl _) z hz

/-- **The replay**: a hash whose run once ended in edges `L₁` returns the same digest and leaves the
edges alone from every partial bijection extending `L₁`. -/
theorem replay_absorbWith (n : ℕ) :
    ∀ (st : KeccakState) (data : List UInt8) (L₀ L : PermutationEdges KeccakState)
      (r : KeccakState × PermutationEdges KeccakState),
      r ∈ support ((simulateQ lazyRandomPermutationOracles
        (absorbWith queryPermutation n st data)).run L₀) → r.2 <:+ L → Common.IsPartialPerm L →
      (simulateQ lazyRandomPermutationOracles (absorbWith queryPermutation n st data)).run L =
        pure (r.1, L) := by
  induction n with
  | zero =>
    intro st data L₀ L r hr hs hL
    simp only [absorbWith, absorbBlockWith_eq, simulateQ_queryPermutation_run] at hr ⊢
    have hm := hs.subset (lazyOracles_forward_mem hr)
    simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk,
      forwardLookup_of_mem hL hm]
  | succ n ih =>
    intro st data L₀ L r hr hs hL
    simp only [absorbWith, absorbBlockWith_eq, simulateQ_bind, StateT.run_bind,
      simulateQ_queryPermutation_run, mem_support_bind_iff] at hr ⊢
    obtain ⟨z, hz, hr⟩ := hr
    have hm := ((suffix_of_mem_support_lazy _ hr).trans hs).subset (lazyOracles_forward_mem hz)
    have e : (lazyRandomPermutationOracles (.inr (.forward (blockInput st (data.take rate))))).run L =
        pure (z.1, L) := by
      simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk,
        forwardLookup_of_mem hL hm]
    rw [e, pure_bind]
    exact ih z.1 (data.drop rate) z.2 L r hr hs hL

end Recursion.Salted

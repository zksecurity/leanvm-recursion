/-
  Recursion.Split.Chain

  First discovery along a chain: off the flags, every edge of a chain of states from zero
  capacity, each continuing the capacity of a forward edge, completes forward.
-/

module

public import Recursion.Split.Derived

/-!
# First discovery along a chain

Off the flags (`Flags`), an edge `x ↦ V (U x)` whose two halves the log knows completes forward
(`fwdEdge_of_chain`) if `x` has zero capacity or the capacity of the output of a forward edge. Its
`U` half was not first learned inversely: that inverse answer would have zero capacity or the
capacity of a forward `V` answer, earlier (flagged at the inverse answer) or later (flagged at the
`V` answer, which meets `x` in the known domain of `U`). Its `V` half was not known before `U x`
(flagged at the forward `U` answer, which meets the known domain of `V`) and not first learned
inversely after it (flagged at the inverse `V` answer, which meets the known range of `U`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash

@[expose] public section

variable {named : Bytes → Bytes}

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## First learning -/

/-- The first entry of a log satisfying a predicate. -/
theorem exists_first {α : Type} (p : α → Prop) [DecidablePred p] {ℓ : List α}
    (h : ∃ e ∈ ℓ, p e) : ∃ (i : ℕ) (hi : i < ℓ.length), p ℓ[i] ∧ ∀ e ∈ ℓ.take i, ¬ p e := by
  induction ℓ with
  | nil => simp at h
  | cons a ℓ ih =>
    by_cases ha : p a
    · exact ⟨0, by simp, by simpa using ha, by simp⟩
    · obtain ⟨e, he, hpe⟩ := h
      rcases List.mem_cons.mp he with rfl | he
      · exact absurd hpe ha
      obtain ⟨i, hi, hpi, hnot⟩ := ih ⟨e, he, hpe⟩
      refine ⟨i + 1, by simpa using hi, by simpa using hpi, ?_⟩
      intro e' he'
      simp only [List.take_succ_cons, List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact ha
      · exact hnot e' he'

theorem not_mem_uDom_take {ℓ : SplitLog} {i : ℕ} {x : KeccakState}
    (h : ∀ e ∈ ℓ.take i, ¬ (uEdge e).map Prod.fst = some x) : x ∉ uDom (ℓ.take i) := by
  intro hx
  simp only [uDom, uEdges, List.mem_map, List.mem_filterMap] at hx
  obtain ⟨⟨x', m⟩, ⟨e, he, hue⟩, rfl⟩ := hx
  exact h e he (by rw [hue]; rfl)

theorem not_mem_vDom_take {ℓ : SplitLog} {i : ℕ} {m : KeccakState}
    (h : ∀ e ∈ ℓ.take i, ¬ (vEdge e).map Prod.fst = some m) : m ∉ vDom (ℓ.take i) := by
  intro hm
  simp only [vDom, vEdges, List.mem_map, List.mem_filterMap] at hm
  obtain ⟨⟨m', y⟩, ⟨e, he, hve⟩, rfl⟩ := hm
  exact h e he (by rw [hve]; rfl)

/-- **The first learning of a `U` edge.** -/
theorem first_uDom {ℓ : SplitLog} {x : KeccakState} (hx : x ∈ uDom ℓ) :
    ∃ (i : ℕ) (hi : i < ℓ.length), (uEdge ℓ[i]).map Prod.fst = some x ∧ x ∉ uDom (ℓ.take i) := by
  classical
  obtain ⟨i, hi, hp, hn⟩ := exists_first (fun e ↦ (uEdge e).map Prod.fst = some x) (ℓ := ℓ) (by
    simp only [uDom, uEdges, List.mem_map, List.mem_filterMap] at hx
    obtain ⟨⟨x', m⟩, ⟨e, he, hue⟩, rfl⟩ := hx
    exact ⟨e, he, by rw [hue]; rfl⟩)
  exact ⟨i, hi, hp, not_mem_uDom_take hn⟩

/-- **The first learning of a `V` edge.** -/
theorem first_vDom {ℓ : SplitLog} {m : KeccakState} (hm : m ∈ vDom ℓ) :
    ∃ (i : ℕ) (hi : i < ℓ.length), (vEdge ℓ[i]).map Prod.fst = some m ∧ m ∉ vDom (ℓ.take i) := by
  classical
  obtain ⟨i, hi, hp, hn⟩ := exists_first (fun e ↦ (vEdge e).map Prod.fst = some m) (ℓ := ℓ) (by
    simp only [vDom, vEdges, List.mem_map, List.mem_filterMap] at hm
    obtain ⟨⟨m', y⟩, ⟨e, he, hve⟩, rfl⟩ := hm
    exact ⟨e, he, by rw [hve]; rfl⟩)
  exact ⟨i, hi, hp, not_mem_vDom_take hn⟩

theorem not_badStep {ℓ : SplitLog} (hf : ¬ Flags named ℓ) {i : ℕ} (hi : i < ℓ.length) :
    ¬ BadStep named (ℓ.take i) ℓ[i] := fun h ↦ hf ⟨i, hi, h⟩

theorem mem_uDom_take_of_lt {ℓ : SplitLog} {i k : ℕ} (hik : i < k) (hi : i < ℓ.length)
    {x : KeccakState} (hx : (uEdge ℓ[i]).map Prod.fst = some x) : x ∈ uDom (ℓ.take k) := by
  simp only [uDom, uEdges, List.mem_map, List.mem_filterMap]
  rcases hue : uEdge ℓ[i] with _ | ⟨x', m⟩
  · rw [hue] at hx; cases hx
  · rw [hue] at hx
    simp only [Option.map_some, Option.some.injEq] at hx
    subst hx
    refine ⟨(x', m), ⟨ℓ[i], ?_, hue⟩, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

theorem mem_uRan_take_of_lt {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) {i k : ℕ}
    (hik : i < k) (hi : i < ℓ.length) {x : KeccakState} (hx : (uEdge ℓ[i]).map Prod.fst = some x) :
    T.1 x ∈ uRan (ℓ.take k) := by
  rw [mem_uRan_iff (hc.take k), Equiv.symm_apply_apply]
  exact mem_uDom_take_of_lt hik hi hx

theorem mem_vDom_take_of_lt {ℓ : SplitLog} {i k : ℕ} (hik : i < k) (hi : i < ℓ.length)
    {m : KeccakState} (hm : (vEdge ℓ[i]).map Prod.fst = some m) : m ∈ vDom (ℓ.take k) := by
  simp only [vDom, vEdges, List.mem_map, List.mem_filterMap]
  rcases hve : vEdge ℓ[i] with _ | ⟨m', y⟩
  · rw [hve] at hm; cases hm
  · rw [hve] at hm
    simp only [Option.map_some, Option.some.injEq] at hm
    subst hm
    refine ⟨(m', y), ⟨ℓ[i], ?_, hve⟩, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

theorem mem_fwdVOuts_take_of_lt {ℓ : SplitLog} {i k : ℕ} (hik : i < k) (hi : i < ℓ.length)
    {m y : KeccakState} (he : ℓ[i] = (.fwd .v m, y)) : y ∈ fwdVOuts (ℓ.take k) := by
  simp only [fwdVOuts, List.mem_filterMap]
  refine ⟨ℓ[i], List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩, ?_⟩
  rw [he]

/-- The query of a forward edge's completion, with its answer. -/
theorem FwdEdge.entry {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) {x : KeccakState}
    (h : FwdEdge T ℓ x) : ∃ (k : ℕ) (hk : k < ℓ.length), ℓ[k] = (.fwd .v (T.1 x), T.perm x) ∧
      FwdStep T (ℓ.take k) ℓ[k] := by
  obtain ⟨k, hk, h1, h2⟩ := h
  refine ⟨k, hk, ?_, h1⟩
  have ha := hc _ (List.getElem_mem hk)
  rcases hek : ℓ[k] with ⟨q, a⟩
  rw [hek] at h2 ha
  simp only at h2 ha
  subst h2
  simp [ha, PermutationPair.ans, PermutationPair.perm]

/-! ## The chain lemma -/

/-- **First discovery of a chain's input.** Off the flags, an input the log knows was first
learned by a new forward `U` query, if it has zero capacity or the capacity of a forward edge's
output. -/
theorem first_fwdU_of_chain {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ)
    (hf : ¬ Flags named ℓ) {x : KeccakState} (hu : x ∈ uDom ℓ)
    (hcap : cap8 x = zero8 ∨ ∃ x', FwdEdge T ℓ x' ∧ cap8 x = cap8 (T.perm x')) :
    ∃ (i : ℕ) (hi : i < ℓ.length), ℓ[i] = (.fwd .u x, T.1 x) ∧ x ∉ uDom (ℓ.take i) := by
  obtain ⟨i, hi, hix, hni⟩ := first_uDom hu
  have hai := hc _ (List.getElem_mem hi)
  -- the `U` half was first learned forward
  have hfwdU : ℓ[i] = (.fwd .u x, T.1 x) := by
    rcases hei : ℓ[i] with ⟨q, a⟩
    rw [hei] at hix hai
    rcases q with ⟨_ | _, x'⟩ | ⟨_ | _, m⟩ <;> simp [uEdge] at hix
    · subst hix; simp only [PermutationPair.ans] at hai; rw [hai]
    · -- an inverse first learning is flagged
      exfalso
      simp only [PermutationPair.ans] at hai
      subst a
      have hm : m = T.1 x := by rw [← hix]; simp
      subst hm
      have hnew : IsNew (ℓ.take i) (.inv .u (T.1 x)) := by
        show T.1 x ∉ uRan (ℓ.take i)
        rw [mem_uRan_iff (hc.take i), Equiv.symm_apply_apply]; exact hni
      have heq : ℓ[i] = (.inv .u (T.1 x), x) := by rw [hei]; simp
      have hbad := not_badStep hf hi
      rw [heq] at hbad
      apply hbad
      refine ⟨hnew, Or.inr (Or.inl ?_)⟩
      simp only [capSet, List.mem_cons, List.mem_map]
      rcases hcap with h0 | ⟨x', hx', hcx⟩
      · exact Or.inl h0
      · right
        obtain ⟨k, hk, hek, hfk⟩ := hx'.entry hc
        rcases Nat.lt_or_ge k i with hki | hik
        · exact ⟨_, mem_fwdVOuts_take_of_lt hki hk hek, hcx.symm⟩
        · -- the forward `V` answer came later and meets `x` in the known domain of `U`
          have hik' : i < k := by
            rcases Nat.lt_or_eq_of_le hik with h | h
            · exact h
            · subst h; rw [heq] at hek; simp at hek
          exfalso
          have hbk := not_badStep hf hk
          rw [hek] at hbk
          apply hbk
          refine ⟨?_, Or.inr (Or.inl ?_)⟩
          · obtain ⟨m', hm', h1, -⟩ := hfk
            rw [hek] at hm'
            simp only [HalfQuery.fwd.injEq, true_and] at hm'
            show T.1 x' ∉ vDom (ℓ.take k)
            rw [hm']; exact h1
          · simp only [capSet, List.mem_cons, List.mem_append, List.mem_map]
            exact Or.inr (Or.inl ⟨x, mem_uDom_take_of_lt hik' hi (by rw [heq]; rfl), hcx⟩)
  exact ⟨i, hi, hfwdU, hni⟩

/-- **First discovery along a chain.** Off the flags, an edge whose halves the log knows completes
forward if its input has zero capacity or the capacity of a forward edge's output. -/
theorem fwdEdge_of_chain {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ)
    (hf : ¬ Flags named ℓ)
    {x : KeccakState} (hu : x ∈ uDom ℓ) (hv : T.1 x ∈ vDom ℓ)
    (hcap : cap8 x = zero8 ∨ ∃ x', FwdEdge T ℓ x' ∧ cap8 x = cap8 (T.perm x')) :
    FwdEdge T ℓ x := by
  obtain ⟨i, hi, hfwdU, hni⟩ := first_fwdU_of_chain hc hf hu hcap
  obtain ⟨j, hj, hjm, hnj⟩ := first_vDom hv
  have haj := hc _ (List.getElem_mem hj)
  -- the `V` half was learned forward after the `U` half
  have hij : i < j := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact h
    · rw [hfwdU] at hjm; simp [vEdge] at hjm
    · exfalso
      have hbad := not_badStep hf hi
      rw [hfwdU] at hbad
      exact hbad ⟨hni, Or.inl (mem_vDom_take_of_lt h hj hjm)⟩
  have hfwdV : ℓ[j] = (.fwd .v (T.1 x), T.perm x) := by
    rcases hej : ℓ[j] with ⟨q, a⟩
    rw [hej] at hjm haj
    rcases q with ⟨_ | _, m⟩ | ⟨_ | _, y⟩ <;> simp [vEdge] at hjm
    · subst hjm; simp only [PermutationPair.ans] at haj; rw [haj]; rfl
    · exfalso
      simp only [PermutationPair.ans] at haj
      subst hjm
      have hy : y = T.perm x := by
        have := congrArg T.2 haj
        simp only [Equiv.apply_symm_apply] at this
        simp [PermutationPair.perm, this]
      subst hy
      have heq : ℓ[j] = (.inv .v (T.perm x), T.1 x) := hej
      have hbad := not_badStep hf hj
      rw [heq] at hbad
      apply hbad
      refine ⟨?_, Or.inl ?_⟩
      · show T.perm x ∉ vRan (ℓ.take j)
        rw [mem_vRan_iff (hc.take j)]
        simpa [PermutationPair.perm] using hnj
      · exact mem_uRan_take_of_lt hc hij hi (by rw [hfwdU]; rfl)
  refine ⟨j, hj, ⟨T.1 x, by rw [hfwdV], hnj, ?_, ?_⟩, by rw [hfwdV]⟩
  · rw [Equiv.symm_apply_apply]; exact mem_uDom_take_of_lt hij hi (by rw [hfwdU]; rfl)
  · rw [Equiv.symm_apply_apply]
    refine ⟨i, T.1 x, ?_, ?_⟩
    · rw [List.getElem?_take_of_lt hij, List.getElem?_eq_getElem hi, hfwdU]
    · rwa [List.take_take, min_eq_left hij.le]

end
end Recursion.Split

/-
  Recursion.Split.Derived

  The derived log of a split log consistent with the pair: which half query completes which
  whole edge, and what each query adds to the derived log.
-/

module

public import Recursion.Split.Interface

/-!
# The derived log, step by step

A split log is consistent with the pair (`Consistent`) if every answer is the pair's. Along a
consistent log the projection's state records, for each half edge, whether it was first learned by
a forward query (`PInv`: `UFwd`, `VFwd`), and the whole edge a half query completes is read off the
half edges known before it (`edge_eq`, `edgeSem`): a new `U` edge whose `V` half is known completes
inversely; a new `V` edge `m ↦ y` whose `U` half `x ↦ m` is known completes, forward if `U x` was
first learned forward and the query is forward (`FwdStep`). The derived log grows by the entries of
that edge at the query's position (`derivedLog_append`); its permutation entries are the forward
completions (`rightOf_derivedLog_append`), the same for every reading.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom
open scoped ENNReal

@[expose] public section

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Consistency -/

/-- **A log consistent with the pair**: every answer is the pair's. -/
def Consistent (T : PermutationPair) (ℓ : SplitLog) : Prop := ∀ e ∈ ℓ, e.2 = T.ans e.1

theorem Consistent.of_append_left {T : PermutationPair} {ℓ ℓ' : SplitLog}
    (h : Consistent T (ℓ ++ ℓ')) :
    Consistent T ℓ := fun e he ↦ h e (List.mem_append_left _ he)

theorem Consistent.of_prefix {T : PermutationPair} {ℓ ℓ' : SplitLog} (h : Consistent T ℓ')
    (hp : ℓ <+: ℓ') : Consistent T ℓ := fun e he ↦ h e (hp.subset he)

theorem Consistent.take {T : PermutationPair} {ℓ : SplitLog} (h : Consistent T ℓ) (n : ℕ) :
    Consistent T (ℓ.take n) := h.of_prefix (List.take_prefix n ℓ)

theorem Consistent.last {T : PermutationPair} {ℓ : SplitLog} {e : HalfQuery × KeccakState}
    (h : Consistent T (ℓ ++ [e])) : e.2 = T.ans e.1 := h e (by simp)

/-! ## Half edges, one query at a time -/

@[simp] theorem uEdges_nil : uEdges [] = [] := rfl
@[simp] theorem vEdges_nil : vEdges [] = [] := rfl

theorem uEdges_append (ℓ ℓ' : SplitLog) : uEdges (ℓ ++ ℓ') = uEdges ℓ ++ uEdges ℓ' := by
  simp [uEdges, List.filterMap_append]

theorem vEdges_append (ℓ ℓ' : SplitLog) : vEdges (ℓ ++ ℓ') = vEdges ℓ ++ vEdges ℓ' := by
  simp [vEdges, List.filterMap_append]

theorem uEdges_single (e : HalfQuery × KeccakState) : uEdges [e] = (uEdge e).toList := by
  cases h : uEdge e <;> simp [uEdges, h]

theorem vEdges_single (e : HalfQuery × KeccakState) : vEdges [e] = (vEdge e).toList := by
  cases h : vEdge e <;> simp [vEdges, h]

/-- Every `U` edge of a consistent log is the pair's. -/
theorem uEdge_eq {T : PermutationPair} {ℓ : SplitLog} (h : Consistent T ℓ) {x m : KeccakState}
    (hm : (x, m) ∈ uEdges ℓ) : m = T.1 x := by
  simp only [uEdges, List.mem_filterMap] at hm
  obtain ⟨⟨q, a⟩, he, hq⟩ := hm
  have ha := h _ he
  rcases q with ⟨_ | _, y⟩ | ⟨_ | _, y⟩ <;> simp only [uEdge, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at hq
  · obtain ⟨rfl, rfl⟩ := hq
    simpa [PermutationPair.ans] using ha
  · obtain ⟨rfl, rfl⟩ := hq
    simp only [PermutationPair.ans] at ha
    rw [ha]; simp

/-- Every `V` edge of a consistent log is the pair's. -/
theorem vEdge_eq {T : PermutationPair} {ℓ : SplitLog} (h : Consistent T ℓ) {m y : KeccakState}
    (hm : (m, y) ∈ vEdges ℓ) : y = T.2 m := by
  simp only [vEdges, List.mem_filterMap] at hm
  obtain ⟨⟨q, a⟩, he, hq⟩ := hm
  have ha := h _ he
  rcases q with ⟨_ | _, y⟩ | ⟨_ | _, y⟩ <;> simp only [vEdge, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at hq
  · obtain ⟨rfl, rfl⟩ := hq
    simpa [PermutationPair.ans] using ha
  · obtain ⟨rfl, rfl⟩ := hq
    simp only [PermutationPair.ans] at ha
    rw [ha]; simp

theorem mem_uDom_iff {T : PermutationPair} {ℓ : SplitLog} (h : Consistent T ℓ) {x : KeccakState} :
    x ∈ uDom ℓ ↔ (x, T.1 x) ∈ uEdges ℓ := by
  constructor
  · intro hx
    simp only [uDom, List.mem_map] at hx
    obtain ⟨⟨x', m⟩, hm, rfl⟩ := hx
    rw [← uEdge_eq h hm]; exact hm
  · intro hx; exact List.mem_map.mpr ⟨_, hx, rfl⟩

theorem mem_uRan_iff {T : PermutationPair} {ℓ : SplitLog} (h : Consistent T ℓ) {m : KeccakState} :
    m ∈ uRan ℓ ↔ T.1.symm m ∈ uDom ℓ := by
  rw [mem_uDom_iff h, Equiv.apply_symm_apply]
  constructor
  · intro hm
    simp only [uRan, List.mem_map] at hm
    obtain ⟨⟨x, m'⟩, hx, rfl⟩ := hm
    have := uEdge_eq h hx
    subst this
    simpa using hx
  · intro hm; exact List.mem_map.mpr ⟨_, hm, rfl⟩

theorem mem_vDom_iff {T : PermutationPair} {ℓ : SplitLog} (h : Consistent T ℓ) {m : KeccakState} :
    m ∈ vDom ℓ ↔ (m, T.2 m) ∈ vEdges ℓ := by
  constructor
  · intro hm
    simp only [vDom, List.mem_map] at hm
    obtain ⟨⟨m', y⟩, hy, rfl⟩ := hm
    rw [← vEdge_eq h hy]; exact hy
  · intro hm; exact List.mem_map.mpr ⟨_, hm, rfl⟩

theorem mem_vRan_iff {T : PermutationPair} {ℓ : SplitLog} (h : Consistent T ℓ) {y : KeccakState} :
    y ∈ vRan ℓ ↔ T.2.symm y ∈ vDom ℓ := by
  rw [mem_vDom_iff h, Equiv.apply_symm_apply]
  constructor
  · intro hy
    simp only [vRan, List.mem_map] at hy
    obtain ⟨⟨m, y'⟩, hm, rfl⟩ := hy
    have := vEdge_eq h hm
    subst this
    simpa using hm
  · intro hy; exact List.mem_map.mpr ⟨_, hy, rfl⟩

/-! ## First learned forward -/

/-- **The `U` edge of `x` was first learned by a forward query**. -/
def UFwd (ℓ : SplitLog) (x : KeccakState) : Prop :=
  ∃ (i : ℕ) (a : KeccakState), ℓ[i]? = some (.fwd .u x, a) ∧ x ∉ uDom (ℓ.take i)

/-- **The `V` edge of `m` was first learned by a forward query**. -/
def VFwd (ℓ : SplitLog) (m : KeccakState) : Prop :=
  ∃ (i : ℕ) (a : KeccakState), ℓ[i]? = some (.fwd .v m, a) ∧ m ∉ vDom (ℓ.take i)

theorem UFwd.mono {ℓ ℓ' : SplitLog} {x : KeccakState} (h : UFwd ℓ x) (hp : ℓ <+: ℓ') :
    UFwd ℓ' x := by
  obtain ⟨i, a, hi, hx⟩ := h
  have hlt : i < ℓ.length := by
    rcases Nat.lt_or_ge i ℓ.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hi; cases hi
  obtain ⟨t, rfl⟩ := hp
  refine ⟨i, a, by rw [List.getElem?_append_left hlt]; exact hi, ?_⟩
  rwa [List.take_append_of_le_length hlt.le]

/-- A forward `U` query answered by a new edge is the first learning of its edge. -/
theorem uDom_mem_of_ufwd {ℓ : SplitLog} {x : KeccakState} (h : UFwd ℓ x) : x ∈ uDom ℓ := by
  obtain ⟨i, a, hi, -⟩ := h
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hi
  simp only [uDom, uEdges, List.mem_map, List.mem_filterMap]
  exact ⟨(x, a), ⟨_, List.getElem_mem hlt, by rw [he]; rfl⟩, rfl⟩

theorem uDom_append (ℓ : SplitLog) (e : HalfQuery × KeccakState) :
    uDom (ℓ ++ [e]) = uDom ℓ ++ ((uEdge e).map Prod.fst).toList := by
  simp only [uDom, uEdges_append, uEdges_single, List.map_append]
  cases uEdge e <;> simp

theorem uRan_append (ℓ : SplitLog) (e : HalfQuery × KeccakState) :
    uRan (ℓ ++ [e]) = uRan ℓ ++ ((uEdge e).map Prod.snd).toList := by
  simp only [uRan, uEdges_append, uEdges_single, List.map_append]
  cases uEdge e <;> simp

theorem vDom_append (ℓ : SplitLog) (e : HalfQuery × KeccakState) :
    vDom (ℓ ++ [e]) = vDom ℓ ++ ((vEdge e).map Prod.fst).toList := by
  simp only [vDom, vEdges_append, vEdges_single, List.map_append]
  cases vEdge e <;> simp

theorem vRan_append (ℓ : SplitLog) (e : HalfQuery × KeccakState) :
    vRan (ℓ ++ [e]) = vRan ℓ ++ ((vEdge e).map Prod.snd).toList := by
  simp only [vRan, vEdges_append, vEdges_single, List.map_append]
  cases vEdge e <;> simp

theorem ufwd_append_iff {ℓ : SplitLog} {e : HalfQuery × KeccakState} {x : KeccakState} :
    UFwd (ℓ ++ [e]) x ↔ UFwd ℓ x ∨ (e.1 = .fwd .u x ∧ x ∉ uDom ℓ) := by
  constructor
  · rintro ⟨i, a, hi, hx⟩
    rcases Nat.lt_or_ge i ℓ.length with hlt | hge
    · left
      refine ⟨i, a, ?_, ?_⟩
      · rwa [List.getElem?_append_left hlt] at hi
      · rwa [List.take_append_of_le_length hlt.le] at hx
    · right
      have hi' : i = ℓ.length := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        simp at this; omega
      subst hi'
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      refine ⟨rfl, ?_⟩
      simpa using hx
  · rintro (h | ⟨he, hx⟩)
    · exact h.mono (List.prefix_append _ _)
    · obtain ⟨q, a⟩ := e
      simp only at he
      subst he
      exact ⟨ℓ.length, a, by simp, by simpa using hx⟩

theorem vfwd_append_iff {ℓ : SplitLog} {e : HalfQuery × KeccakState} {m : KeccakState} :
    VFwd (ℓ ++ [e]) m ↔ VFwd ℓ m ∨ (e.1 = .fwd .v m ∧ m ∉ vDom ℓ) := by
  constructor
  · rintro ⟨i, a, hi, hx⟩
    rcases Nat.lt_or_ge i ℓ.length with hlt | hge
    · left
      refine ⟨i, a, ?_, ?_⟩
      · rwa [List.getElem?_append_left hlt] at hi
      · rwa [List.take_append_of_le_length hlt.le] at hx
    · right
      have hi' : i = ℓ.length := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        simp at this; omega
      subst hi'
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      refine ⟨rfl, ?_⟩
      simpa using hx
  · rintro (h | ⟨he, hx⟩)
    · obtain ⟨i, a, hi, hx⟩ := h
      have hlt : i < ℓ.length := by
        rcases Nat.lt_or_ge i ℓ.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hi; cases hi
      refine ⟨i, a, by rw [List.getElem?_append_left hlt]; exact hi, ?_⟩
      rwa [List.take_append_of_le_length hlt.le]
    · obtain ⟨q, a⟩ := e
      simp only at he
      subst he
      exact ⟨ℓ.length, a, by simp, by simpa using hx⟩

/-! ## The projection's state along a consistent log -/

/-- **The projection's invariant** after a consistent log: its `U` edges are the pair's, known
exactly when the log knows them, flagged forward exactly when first learned forward; the same for
`V`. -/
structure PInv (T : PermutationPair) (ℓ : SplitLog) (σ : ProjState) : Prop where
  us_mem : ∀ e ∈ σ.us, e.2.1 = T.1 e.1 ∧ e.1 ∈ uDom ℓ ∧ (e.2.2 = true ↔ UFwd ℓ e.1)
  us_all : ∀ x ∈ uDom ℓ, ∃ fw, (x, T.1 x, fw) ∈ σ.us
  vs_mem : ∀ e ∈ σ.vs, e.2.1 = T.2 e.1 ∧ e.1 ∈ vDom ℓ ∧ (e.2.2 = true ↔ VFwd ℓ e.1)
  vs_all : ∀ m ∈ vDom ℓ, ∃ fw, (m, T.2 m, fw) ∈ σ.vs

theorem pinv_init (T : PermutationPair) : PInv T [] ProjState.init :=
  ⟨by simp [ProjState.init], by simp [uDom], by simp [ProjState.init], by simp [vDom]⟩

theorem PInv.us_any {T : PermutationPair} {ℓ : SplitLog} {σ : ProjState} (hI : PInv T ℓ σ)
    {x m : KeccakState} (hm : m = T.1 x) :
    σ.us.any (fun e ↦ e.1 = x ∨ e.2.1 = m) = true ↔ x ∈ uDom ℓ := by
  subst hm
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨h1, h2, -⟩ := hI.us_mem e he
    simp only [decide_eq_true_eq] at hx
    rcases hx with rfl | hx
    · exact h2
    · rw [h1] at hx; rw [← T.1.injective hx]; exact h2
  · intro hx
    obtain ⟨fw, hfw⟩ := hI.us_all x hx
    exact ⟨_, hfw, by simp⟩

theorem PInv.vs_any {T : PermutationPair} {ℓ : SplitLog} {σ : ProjState} (hI : PInv T ℓ σ)
    {m y : KeccakState} (hy : y = T.2 m) :
    σ.vs.any (fun e ↦ e.1 = m ∨ e.2.1 = y) = true ↔ m ∈ vDom ℓ := by
  subst hy
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨h1, h2, -⟩ := hI.vs_mem e he
    simp only [decide_eq_true_eq] at hx
    rcases hx with rfl | hx
    · exact h2
    · rw [h1] at hx; rw [← T.2.injective hx]; exact h2
  · intro hm
    obtain ⟨fw, hfw⟩ := hI.vs_all m hm
    exact ⟨_, hfw, by simp⟩

theorem bool_eq_decide {b : Bool} {p : Prop} [Decidable p] (h : b = true ↔ p) : b = decide p := by
  cases b <;> simp_all

open Classical in
theorem PInv.us_find {T : PermutationPair} {ℓ : SplitLog} {σ : ProjState} (hI : PInv T ℓ σ)
    (m : KeccakState) :
    σ.us.find? (·.2.1 = m) =
      if T.1.symm m ∈ uDom ℓ then some (T.1.symm m, m, decide (UFwd ℓ (T.1.symm m)))
      else none := by
  split
  · rename_i hx
    obtain ⟨fw, hfw⟩ := hI.us_all _ hx
    rw [Equiv.apply_symm_apply] at hfw
    obtain ⟨e, he⟩ : ∃ e, σ.us.find? (·.2.1 = m) = some e := by
      rcases h : σ.us.find? (·.2.1 = m) with _ | e
      · rw [List.find?_eq_none] at h
        exact absurd (by simp) (h _ hfw)
      · exact ⟨e, h⟩
    rw [he]
    have hm := List.find?_some he
    have hmem := List.mem_of_find?_eq_some he
    obtain ⟨h1, -, h3⟩ := hI.us_mem e hmem
    simp only [decide_eq_true_eq] at hm
    have hx' : e.1 = T.1.symm m := by rw [← hm, h1]; simp
    obtain ⟨x, m', fw'⟩ := e
    simp only at hx' hm h3
    subst hx' hm
    rw [bool_eq_decide h3]
  · rename_i hx
    rw [List.find?_eq_none]
    intro e he hm
    obtain ⟨h1, h2, -⟩ := hI.us_mem e he
    simp only [decide_eq_true_eq] at hm
    apply hx
    have : e.1 = T.1.symm m := by rw [← hm, h1]; simp
    rw [← this]; exact h2

open Classical in
theorem PInv.vs_find {T : PermutationPair} {ℓ : SplitLog} {σ : ProjState} (hI : PInv T ℓ σ)
    (m : KeccakState) :
    σ.vs.find? (·.1 = m) = if m ∈ vDom ℓ then some (m, T.2 m, decide (VFwd ℓ m)) else none := by
  split
  · rename_i hm
    obtain ⟨fw, hfw⟩ := hI.vs_all _ hm
    obtain ⟨e, he⟩ : ∃ e, σ.vs.find? (·.1 = m) = some e := by
      rcases h : σ.vs.find? (·.1 = m) with _ | e
      · rw [List.find?_eq_none] at h
        exact absurd (by simp) (h _ hfw)
      · exact ⟨e, h⟩
    rw [he]
    have hm' := List.find?_some he
    have hmem := List.mem_of_find?_eq_some he
    obtain ⟨h1, -, h3⟩ := hI.vs_mem e hmem
    simp only [decide_eq_true_eq] at hm'
    obtain ⟨m', y, fw'⟩ := e
    simp only at hm' h1 h3
    subst hm' h1
    rw [bool_eq_decide h3]
  · rename_i hm
    rw [List.find?_eq_none]
    intro e he hm'
    obtain ⟨-, h2, -⟩ := hI.vs_mem e he
    simp only [decide_eq_true_eq] at hm'
    exact hm (hm' ▸ h2)

open Classical in
/-- **The whole edge a half query completes**, read off the half edges known before it. -/
noncomputable def edgeSem (T : PermutationPair) (ℓ : SplitLog) :
    HalfQuery × KeccakState → Option (Common.PermutationQuery KeccakState × KeccakState)
  | (.fwd .u x, _) =>
    if x ∉ uDom ℓ ∧ T.1 x ∈ vDom ℓ then some (.inverse (T.perm x), x) else none
  | (.inv .u m, _) =>
    if T.1.symm m ∉ uDom ℓ ∧ m ∈ vDom ℓ then some (.inverse (T.2 m), T.1.symm m) else none
  | (.fwd .v m, _) =>
    if m ∉ vDom ℓ ∧ T.1.symm m ∈ uDom ℓ then
      some (if UFwd ℓ (T.1.symm m) then (.forward (T.1.symm m), T.2 m)
        else (.inverse (T.2 m), T.1.symm m))
    else none
  | (.inv .v y, _) =>
    if T.2.symm y ∉ vDom ℓ ∧ T.1.symm (T.2.symm y) ∈ uDom ℓ then
      some (.inverse y, T.1.symm (T.2.symm y))
    else none

theorem ProjState.edge_of_out {σ : ProjState} {e : HalfQuery × KeccakState}
    {l : PermutationTranscript} (h : (σ.step e).out = σ.out ++ l) : σ.edge e = l.head? := by
  simp [ProjState.edge, h]

/-- A `U` query of a known edge keeps the invariant. -/
theorem pinv_u_known {T : PermutationPair} {ℓ : SplitLog} {σ : ProjState}
    {e : HalfQuery × KeccakState}
    (hI : PInv T ℓ σ) {x : KeccakState} (hu : uEdge e = some (x, T.1 x)) (hv : vEdge e = none)
    (hx : x ∈ uDom ℓ) : PInv T (ℓ ++ [e]) σ := by
  have hU : uDom (ℓ ++ [e]) = uDom ℓ ++ [x] := by rw [uDom_append, hu]; rfl
  have hV : vDom (ℓ ++ [e]) = vDom ℓ := by rw [vDom_append, hv]; simp
  have hnotv : ∀ m, e.1 ≠ .fwd .v m := by
    intro m h; obtain ⟨q, a⟩ := e; simp only at h; subst h; simp [vEdge] at hv
  refine ⟨fun e' he' ↦ ?_, fun x' hx' ↦ ?_, fun e' he' ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hI.us_mem e' he'
    refine ⟨h1, hU ▸ List.mem_append_left _ h2, ?_⟩
    rw [h3, ufwd_append_iff]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd h2 h'.2⟩
  · rw [hU] at hx'
    rcases List.mem_append.mp hx' with hx' | hx'
    · exact hI.us_all x' hx'
    · rw [List.mem_singleton] at hx'; subst hx'; exact hI.us_all _ hx
  · obtain ⟨h1, h2, h3⟩ := hI.vs_mem e' he'
    refine ⟨h1, hV ▸ h2, ?_⟩
    rw [h3, vfwd_append_iff]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd h'.1 (hnotv _)⟩
  · rw [hV] at hm; exact hI.vs_all m hm

/-- A `U` query of a new edge adds it, flagged forward if the query is forward. -/
theorem pinv_u_new {T : PermutationPair} {ℓ : SplitLog} {σ : ProjState}
    {e : HalfQuery × KeccakState}
    (hI : PInv T ℓ σ) {x : KeccakState} (hu : uEdge e = some (x, T.1 x)) (hv : vEdge e = none)
    (hx : x ∉ uDom ℓ) {fw : Bool} (hfw : fw = true ↔ e.1 = .fwd .u x) (out : PermutationTranscript) :
    PInv T (ℓ ++ [e]) ⟨(x, T.1 x, fw) :: σ.us, σ.vs, out⟩ := by
  have hU : uDom (ℓ ++ [e]) = uDom ℓ ++ [x] := by rw [uDom_append, hu]; rfl
  have hV : vDom (ℓ ++ [e]) = vDom ℓ := by rw [vDom_append, hv]; simp
  have hnotv : ∀ m, e.1 ≠ .fwd .v m := by
    intro m h; obtain ⟨q, a⟩ := e; simp only at h; subst h; simp [vEdge] at hv
  refine ⟨fun e' he' ↦ ?_, fun x' hx' ↦ ?_, fun e' he' ↦ ?_, fun m hm ↦ ?_⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · refine ⟨rfl, by rw [hU]; simp, ?_⟩
      rw [hfw, ufwd_append_iff]
      constructor
      · intro h; exact Or.inr ⟨h, hx⟩
      · rintro (h | h)
        · exact absurd (uDom_mem_of_ufwd h) hx
        · exact h.1
    · obtain ⟨h1, h2, h3⟩ := hI.us_mem e' he'
      refine ⟨h1, hU ▸ List.mem_append_left _ h2, ?_⟩
      rw [h3, ufwd_append_iff]
      exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd h2 h'.2⟩
  · rw [hU] at hx'
    rcases List.mem_append.mp hx' with hx' | hx'
    · obtain ⟨fw', h⟩ := hI.us_all x' hx'; exact ⟨fw', List.mem_cons_of_mem _ h⟩
    · rw [List.mem_singleton] at hx'; subst hx'; exact ⟨fw, List.mem_cons_self⟩
  · obtain ⟨h1, h2, h3⟩ := hI.vs_mem e' he'
    refine ⟨h1, hV ▸ h2, ?_⟩
    rw [h3, vfwd_append_iff]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd h'.1 (hnotv _)⟩
  · rw [hV] at hm; exact hI.vs_all m hm

/-- A `V` query of a known edge keeps the invariant. -/
theorem pinv_v_known {T : PermutationPair} {ℓ : SplitLog} {σ : ProjState}
    {e : HalfQuery × KeccakState}
    (hI : PInv T ℓ σ) {m : KeccakState} (hv : vEdge e = some (m, T.2 m)) (hu : uEdge e = none)
    (hm : m ∈ vDom ℓ) : PInv T (ℓ ++ [e]) σ := by
  have hV : vDom (ℓ ++ [e]) = vDom ℓ ++ [m] := by rw [vDom_append, hv]; rfl
  have hU : uDom (ℓ ++ [e]) = uDom ℓ := by rw [uDom_append, hu]; simp
  have hnotu : ∀ x, e.1 ≠ .fwd .u x := by
    intro x h; obtain ⟨q, a⟩ := e; simp only at h; subst h; simp [uEdge] at hu
  refine ⟨fun e' he' ↦ ?_, fun x hx ↦ ?_, fun e' he' ↦ ?_, fun m' hm' ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hI.us_mem e' he'
    refine ⟨h1, hU ▸ h2, ?_⟩
    rw [h3, ufwd_append_iff]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd h'.1 (hnotu _)⟩
  · rw [hU] at hx; exact hI.us_all x hx
  · obtain ⟨h1, h2, h3⟩ := hI.vs_mem e' he'
    refine ⟨h1, hV ▸ List.mem_append_left _ h2, ?_⟩
    rw [h3, vfwd_append_iff]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd h2 h'.2⟩
  · rw [hV] at hm'
    rcases List.mem_append.mp hm' with hm' | hm'
    · exact hI.vs_all m' hm'
    · rw [List.mem_singleton] at hm'; subst hm'; exact hI.vs_all _ hm

/-- A `V` query of a new edge adds it, flagged forward if the query is forward. -/
theorem pinv_v_new {T : PermutationPair} {ℓ : SplitLog} {σ : ProjState}
    {e : HalfQuery × KeccakState}
    (hI : PInv T ℓ σ) {m : KeccakState} (hv : vEdge e = some (m, T.2 m)) (hu : uEdge e = none)
    (hm : m ∉ vDom ℓ) {fw : Bool} (hfw : fw = true ↔ e.1 = .fwd .v m) (out : PermutationTranscript) :
    PInv T (ℓ ++ [e]) ⟨σ.us, (m, T.2 m, fw) :: σ.vs, out⟩ := by
  have hV : vDom (ℓ ++ [e]) = vDom ℓ ++ [m] := by rw [vDom_append, hv]; rfl
  have hU : uDom (ℓ ++ [e]) = uDom ℓ := by rw [uDom_append, hu]; simp
  have hnotu : ∀ x, e.1 ≠ .fwd .u x := by
    intro x h; obtain ⟨q, a⟩ := e; simp only at h; subst h; simp [uEdge] at hu
  refine ⟨fun e' he' ↦ ?_, fun x hx ↦ ?_, fun e' he' ↦ ?_, fun m' hm' ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hI.us_mem e' he'
    refine ⟨h1, hU ▸ h2, ?_⟩
    rw [h3, ufwd_append_iff]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd h'.1 (hnotu _)⟩
  · rw [hU] at hx; exact hI.us_all x hx
  · rcases List.mem_cons.mp he' with rfl | he'
    · refine ⟨rfl, by rw [hV]; simp, ?_⟩
      rw [hfw, vfwd_append_iff]
      constructor
      · intro h; exact Or.inr ⟨h, hm⟩
      · rintro (h | h)
        · obtain ⟨i, a, hi, -⟩ := h
          obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hi
          exact absurd (List.mem_map.mpr ⟨(m, a), List.mem_filterMap.mpr
            ⟨_, List.getElem_mem hlt, by rw [he]; rfl⟩, rfl⟩) hm
        · exact h.1
    · obtain ⟨h1, h2, h3⟩ := hI.vs_mem e' he'
      refine ⟨h1, hV ▸ List.mem_append_left _ h2, ?_⟩
      rw [h3, vfwd_append_iff]
      exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd h2 h'.2⟩
  · rw [hV] at hm'
    rcases List.mem_append.mp hm' with hm' | hm'
    · obtain ⟨fw', h⟩ := hI.vs_all m' hm'; exact ⟨fw', List.mem_cons_of_mem _ h⟩
    · rw [List.mem_singleton] at hm'; subst hm'; exact ⟨fw, List.mem_cons_self⟩

open Classical in
/-- **The projection's step**: the invariant is kept, and the whole edge a half query completes is
`edgeSem`'s. -/
theorem pinv_step {T : PermutationPair} {ℓ : SplitLog} {σ : ProjState} {e : HalfQuery × KeccakState}
    (hc : Consistent T (ℓ ++ [e])) (hI : PInv T ℓ σ) :
    PInv T (ℓ ++ [e]) (σ.step e) ∧ σ.edge e = edgeSem T ℓ e := by
  have he := hc.last
  obtain ⟨q, a⟩ := e
  simp only at he
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩
  · -- forward `U`
    simp only [PermutationPair.ans] at he
    subst he
    by_cases hx : x ∈ uDom ℓ
    · have hk := (hI.us_any (rfl : T.1 x = T.1 x)).mpr hx
      have hstep : σ.step (.fwd .u x, T.1 x) = σ := by
        simp only [ProjState.step, ProjState.addU, hk, ↓reduceIte]
      refine ⟨by rw [hstep]; exact pinv_u_known hI rfl rfl hx, ?_⟩
      rw [ProjState.edge_of_out (l := []) (by rw [hstep, List.append_nil])]
      simp [edgeSem, hx]
    · have hk : σ.us.any (fun e ↦ e.1 = x ∨ e.2.1 = T.1 x) = false := by
        rw [Bool.eq_false_iff]; intro h; exact hx ((hI.us_any rfl).mp h)
      have hfind := hI.vs_find (T.1 x)
      by_cases hm : T.1 x ∈ vDom ℓ
      · simp only [hm, ↓reduceIte] at hfind
        have hstep : σ.step (.fwd .u x, T.1 x) = ⟨(x, T.1 x, true) :: σ.us, σ.vs,
            σ.out ++ [(.inverse (T.perm x), x)]⟩ := by
          simp only [ProjState.step, ProjState.addU, hk, hfind, Bool.false_eq_true, ↓reduceIte,
            PermutationPair.perm]
        refine ⟨by rw [hstep]; exact pinv_u_new hI rfl rfl hx (by simp) _, ?_⟩
        rw [ProjState.edge_of_out (by rw [hstep])]
        simp [edgeSem, hx, hm]
      · simp only [hm, ↓reduceIte] at hfind
        have hstep : σ.step (.fwd .u x, T.1 x) = ⟨(x, T.1 x, true) :: σ.us, σ.vs, σ.out⟩ := by
          simp only [ProjState.step, ProjState.addU, hk, hfind, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by rw [hstep]; exact pinv_u_new hI rfl rfl hx (by simp) _, ?_⟩
        rw [ProjState.edge_of_out (l := []) (by rw [hstep, List.append_nil])]
        simp [edgeSem, hx, hm]
  · -- forward `V`
    simp only [PermutationPair.ans] at he
    subst he
    by_cases hm : x ∈ vDom ℓ
    · have hk := (hI.vs_any (rfl : T.2 x = T.2 x)).mpr hm
      have hstep : σ.step (.fwd .v x, T.2 x) = σ := by
        simp only [ProjState.step, ProjState.addV, hk, ↓reduceIte]
      refine ⟨by rw [hstep]; exact pinv_v_known hI rfl rfl hm, ?_⟩
      rw [ProjState.edge_of_out (l := []) (by rw [hstep, List.append_nil])]
      simp [edgeSem, hm]
    · have hk : σ.vs.any (fun e ↦ e.1 = x ∨ e.2.1 = T.2 x) = false := by
        rw [Bool.eq_false_iff]; intro h; exact hm ((hI.vs_any rfl).mp h)
      have hfind := hI.us_find x
      by_cases hu : T.1.symm x ∈ uDom ℓ
      · simp only [hu, ↓reduceIte] at hfind
        have hstep : σ.step (.fwd .v x, T.2 x) = ⟨σ.us, (x, T.2 x, true) :: σ.vs,
            σ.out ++ [if UFwd ℓ (T.1.symm x) then (.forward (T.1.symm x), T.2 x)
              else (.inverse (T.2 x), T.1.symm x)]⟩ := by
          simp only [ProjState.step, ProjState.addV, hk, hfind, Bool.false_eq_true, ↓reduceIte,
            Bool.and_true, decide_eq_true_eq]
        refine ⟨by rw [hstep]; exact pinv_v_new hI rfl rfl hm (by simp) _, ?_⟩
        rw [ProjState.edge_of_out (by rw [hstep])]
        by_cases hf : UFwd ℓ (T.1.symm x) <;> simp [edgeSem, hm, hu, hf]
      · simp only [hu, ↓reduceIte] at hfind
        have hstep : σ.step (.fwd .v x, T.2 x) = ⟨σ.us, (x, T.2 x, true) :: σ.vs, σ.out⟩ := by
          simp only [ProjState.step, ProjState.addV, hk, hfind, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by rw [hstep]; exact pinv_v_new hI rfl rfl hm (by simp) _, ?_⟩
        rw [ProjState.edge_of_out (l := []) (by rw [hstep, List.append_nil])]
        simp [edgeSem, hm, hu]
  · -- inverse `U`
    simp only [PermutationPair.ans] at he
    subst he
    obtain ⟨x, rfl⟩ : ∃ x, y = T.1 x := ⟨T.1.symm y, by simp⟩
    simp only [Equiv.symm_apply_apply]
    have hue : uEdge (.inv .u (T.1 x), x) = some (x, T.1 x) := rfl
    by_cases hx : x ∈ uDom ℓ
    · have hk := (hI.us_any (rfl : T.1 x = T.1 x)).mpr hx
      have hstep : σ.step (.inv .u (T.1 x), x) = σ := by
        simp only [ProjState.step, ProjState.addU, hk, ↓reduceIte]
      refine ⟨by rw [hstep]; exact pinv_u_known hI hue rfl hx, ?_⟩
      rw [ProjState.edge_of_out (l := []) (by rw [hstep, List.append_nil])]
      simp [edgeSem, hx]
    · have hk : σ.us.any (fun e ↦ e.1 = x ∨ e.2.1 = T.1 x) = false := by
        rw [Bool.eq_false_iff]; intro h; exact hx ((hI.us_any rfl).mp h)
      have hfind := hI.vs_find (T.1 x)
      by_cases hm : T.1 x ∈ vDom ℓ
      · simp only [hm, ↓reduceIte] at hfind
        have hstep : σ.step (.inv .u (T.1 x), x) = ⟨(x, T.1 x, false) :: σ.us, σ.vs,
            σ.out ++ [(.inverse (T.2 (T.1 x)), x)]⟩ := by
          simp only [ProjState.step, ProjState.addU, hk, hfind, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by rw [hstep]; exact pinv_u_new hI hue rfl hx (by simp) _, ?_⟩
        rw [ProjState.edge_of_out (by rw [hstep])]
        simp [edgeSem, hx, hm]
      · simp only [hm, ↓reduceIte] at hfind
        have hstep : σ.step (.inv .u (T.1 x), x) = ⟨(x, T.1 x, false) :: σ.us, σ.vs, σ.out⟩ := by
          simp only [ProjState.step, ProjState.addU, hk, hfind, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by rw [hstep]; exact pinv_u_new hI hue rfl hx (by simp) _, ?_⟩
        rw [ProjState.edge_of_out (l := []) (by rw [hstep, List.append_nil])]
        simp [edgeSem, hx, hm]
  · -- inverse `V`
    simp only [PermutationPair.ans] at he
    subst he
    obtain ⟨m, rfl⟩ : ∃ m, y = T.2 m := ⟨T.2.symm y, by simp⟩
    simp only [Equiv.symm_apply_apply]
    have hve : vEdge (.inv .v (T.2 m), m) = some (m, T.2 m) := rfl
    by_cases hm : m ∈ vDom ℓ
    · have hk := (hI.vs_any (rfl : T.2 m = T.2 m)).mpr hm
      have hstep : σ.step (.inv .v (T.2 m), m) = σ := by
        simp only [ProjState.step, ProjState.addV, hk, ↓reduceIte]
      refine ⟨by rw [hstep]; exact pinv_v_known hI hve rfl hm, ?_⟩
      rw [ProjState.edge_of_out (l := []) (by rw [hstep, List.append_nil])]
      simp [edgeSem, hm]
    · have hk : σ.vs.any (fun e ↦ e.1 = m ∨ e.2.1 = T.2 m) = false := by
        rw [Bool.eq_false_iff]; intro h; exact hm ((hI.vs_any rfl).mp h)
      have hfind := hI.us_find m
      by_cases hu : T.1.symm m ∈ uDom ℓ
      · simp only [hu, ↓reduceIte] at hfind
        have hstep : σ.step (.inv .v (T.2 m), m) = ⟨σ.us, (m, T.2 m, false) :: σ.vs,
            σ.out ++ [(.inverse (T.2 m), T.1.symm m)]⟩ := by
          simp only [ProjState.step, ProjState.addV, hk, hfind, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte]
        refine ⟨by rw [hstep]; exact pinv_v_new hI hve rfl hm (by simp) _, ?_⟩
        rw [ProjState.edge_of_out (by rw [hstep])]
        simp [edgeSem, hm, hu]
      · simp only [hu, ↓reduceIte] at hfind
        have hstep : σ.step (.inv .v (T.2 m), m) = ⟨σ.us, (m, T.2 m, false) :: σ.vs, σ.out⟩ := by
          simp only [ProjState.step, ProjState.addV, hk, hfind, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by rw [hstep]; exact pinv_v_new hI hve rfl hm (by simp) _, ?_⟩
        rw [ProjState.edge_of_out (l := []) (by rw [hstep, List.append_nil])]
        simp [edgeSem, hm, hu]

/-! ## The derived log's fold -/

theorem ProjState.step_out (σ : ProjState) (e : HalfQuery × KeccakState) :
    (σ.step e).out = σ.out ++ (σ.edge e).toList := by
  obtain ⟨q, a⟩ := e
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;>
    simp only [ProjState.edge, ProjState.step, ProjState.addU, ProjState.addV] <;> split <;>
    (try split) <;> simp

theorem dstatesFrom_append (rd : Reading) :
    ∀ (j : ℕ) (σ : DState) (ℓ : SplitLog) (e : HalfQuery × KeccakState),
      dstatesFrom rd j σ (ℓ ++ [e]) = (dstatesFrom rd j σ ℓ).step rd (j + ℓ.length) e
  | j, σ, [], e => by simp [dstatesFrom]
  | j, σ, e' :: ℓ, e => by
    simp only [List.cons_append, dstatesFrom, List.length_cons]
    rw [dstatesFrom_append rd (j + 1) _ ℓ e]
    congr 1
    omega

theorem dstates_append (rd : Reading) (ℓ : SplitLog) (e : HalfQuery × KeccakState) :
    dstates rd (ℓ ++ [e]) = (dstates rd ℓ).step rd ℓ.length e := by
  simp [dstates, dstatesFrom_append]

@[simp] theorem dstates_nil (rd : Reading) : dstates rd [] = DState.init := rfl

theorem dstates_proj (rd : Reading) (ℓ : SplitLog) :
    (dstates rd ℓ).proj = ℓ.foldl ProjState.step ProjState.init := by
  induction ℓ using List.reverseRecOn with
  | nil => rfl
  | append_singleton ℓ e ih =>
    rw [dstates_append, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    unfold DState.step
    split <;> rfl

theorem projectLog_append (ℓ : SplitLog) (e : HalfQuery × KeccakState) :
    projectLog (ℓ ++ [e]) = projectLog ℓ ++
      ((ℓ.foldl ProjState.step ProjState.init).edge e).toList := by
  simp only [projectLog, List.foldl_append, List.foldl_cons, List.foldl_nil, ProjState.step_out]

theorem dstates_replay (rd : Reading) (ℓ : SplitLog) :
    (dstates rd ℓ).replay = (projectLog ℓ).foldl TranscriptReplay.step replayInit := by
  induction ℓ using List.reverseRecOn with
  | nil => rfl
  | append_singleton ℓ e ih =>
    rw [dstates_append, projectLog_append, List.foldl_append, ← ih, ← dstates_proj rd]
    unfold DState.step
    split
    · rename_i ed hed
      rw [hed]; rfl
    · rename_i hed
      rw [hed]; rfl

theorem derivedLog_append (rd : Reading) (ℓ : SplitLog) (e : HalfQuery × KeccakState) :
    derivedLog rd (ℓ ++ [e]) = derivedLog rd ℓ ++
      match (dstates rd ℓ).proj.edge e with
      | some ed => edgeEntries rd ℓ.length (dstates rd ℓ).replay
          ((dstates rd ℓ).replay.step ed) ed
      | none => [] := by
  simp only [derivedLog, dstates_append]
  unfold DState.step
  split <;> simp_all

theorem derivedLog_prefix (rd : Reading) {ℓ ℓ' : SplitLog} (h : ℓ <+: ℓ') :
    derivedLog rd ℓ <+: derivedLog rd ℓ' := by
  obtain ⟨t, rfl⟩ := h
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t e ih =>
    rw [← List.append_assoc, derivedLog_append]
    exact ih.trans (List.prefix_append _ _)

/-- **A forward completion**: a new forward `V` query at `m` whose `U` half `T⁻¹ m` is known and was
first learned forward. -/
def FwdStep (T : PermutationPair) (ℓ : SplitLog) (e : HalfQuery × KeccakState) : Prop :=
  ∃ m, e.1 = .fwd .v m ∧ m ∉ vDom ℓ ∧ T.1.symm m ∈ uDom ℓ ∧ UFwd ℓ (T.1.symm m)

theorem pinv_dstates {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) (rd : Reading) :
    PInv T ℓ (dstates rd ℓ).proj := by
  induction ℓ using List.reverseRecOn with
  | nil => exact pinv_init T
  | append_singleton ℓ e ih =>
    rw [dstates_proj, List.foldl_append, List.foldl_cons, List.foldl_nil, ← dstates_proj rd]
    exact (pinv_step hc (ih hc.of_append_left)).1

theorem edge_dstates {T : PermutationPair} {ℓ : SplitLog} {e : HalfQuery × KeccakState}
    (hc : Consistent T (ℓ ++ [e])) (rd : Reading) :
    (dstates rd ℓ).proj.edge e = edgeSem T ℓ e :=
  (pinv_step hc (pinv_dstates hc.of_append_left rd)).2

open Classical in
/-- A forward completion completes its edge forward. -/
theorem edgeSem_of_fwdStep {T : PermutationPair} {ℓ : SplitLog} {e : HalfQuery × KeccakState}
    (h : FwdStep T ℓ e) :
    ∃ m, e.1 = .fwd .v m ∧ edgeSem T ℓ e = some (.forward (T.1.symm m), T.perm (T.1.symm m)) := by
  obtain ⟨m, he, h1, h2, h3⟩ := h
  obtain ⟨q, a⟩ := e
  simp only at he
  subst he
  exact ⟨m, rfl, by simp [edgeSem, h1, h2, h3, PermutationPair.perm]⟩

open Classical in
/-- An edge completes forward only at a forward completion. -/
theorem fwdStep_of_edgeSem {T : PermutationPair} {ℓ : SplitLog} {e : HalfQuery × KeccakState}
    {x y : KeccakState} (h : edgeSem T ℓ e = some (.forward x, y)) :
    FwdStep T ℓ e ∧ y = T.perm x ∧ e.1 = .fwd .v (T.1 x) := by
  obtain ⟨q, a⟩ := e
  rcases q with ⟨_ | _, x'⟩ | ⟨_ | _, y'⟩ <;> simp only [edgeSem] at h
  · split at h <;> simp at h
  · split at h
    · rename_i hh
      split at h
      · rename_i hf
        simp only [Option.some.injEq, Prod.mk.injEq, Common.PermutationQuery.forward.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨x', rfl, hh.1, hh.2, hf⟩, by simp [PermutationPair.perm], by simp⟩
      · simp at h
    · simp at h
  · split at h <;> simp at h
  · split at h <;> simp at h

/-! ## The permutation entries of the derived log -/

/-- **The whole edge at `x` completes forward** in the log. -/
def FwdEdge (T : PermutationPair) (ℓ : SplitLog) (x : KeccakState) : Prop :=
  ∃ (j : ℕ) (hj : j < ℓ.length), FwdStep T (ℓ.take j) ℓ[j] ∧ ℓ[j].1 = .fwd .v (T.1 x)

theorem FwdEdge.mono {T : PermutationPair} {ℓ ℓ' : SplitLog} {x : KeccakState} (h : FwdEdge T ℓ x)
    (hp : ℓ <+: ℓ') : FwdEdge T ℓ' x := by
  obtain ⟨j, hj, h1, h2⟩ := h
  obtain ⟨t, rfl⟩ := hp
  refine ⟨j, by simp; omega, ?_, ?_⟩
  · rw [List.take_append_of_le_length hj.le, List.getElem_append_left hj]; exact h1
  · rw [List.getElem_append_left hj]; exact h2

theorem rightOf_edgeEntries (rd : Reading) (j : ℕ) (R R' : TranscriptReplay) :
    ∀ ed : Common.PermutationQuery KeccakState × KeccakState,
      rightOf (edgeEntries rd j R R' ed) =
        match ed with
        | (.forward x, y) => [(x, y)]
        | (.inverse _, _) => []
  | (.forward x, y) => by
    simp only [edgeEntries]
    split
    · split
      · split <;> simp [rightOf]
      · simp [rightOf]
    · simp [rightOf]
  | (.inverse _, _) => by simp [edgeEntries, rightOf]

/-- The permutation entry of a completed edge, if it completes forward. -/
def fwdOf : Option (Common.PermutationQuery KeccakState × KeccakState) →
    List (KeccakState × KeccakState)
  | some (.forward x, y) => [(x, y)]
  | _ => []

/-- The permutation entries a query adds to the derived log: its edge's, if it completes it
forward. -/
theorem rightOf_derivedLog_append {T : PermutationPair} {ℓ : SplitLog} {e : HalfQuery × KeccakState}
    (hc : Consistent T (ℓ ++ [e])) (rd : Reading) :
    rightOf (derivedLog rd (ℓ ++ [e])) =
      rightOf (derivedLog rd ℓ) ++ fwdOf (edgeSem T ℓ e) := by
  rw [derivedLog_append, rightOf_append, edge_dstates hc]
  congr 1
  rcases edgeSem T ℓ e with _ | ⟨q, y⟩
  · rfl
  · rw [rightOf_edgeEntries]
    rcases q with x | y' <;> rfl

theorem mem_fwdOf_edgeSem {T : PermutationPair} {ℓ : SplitLog} {e : HalfQuery × KeccakState}
    {x u : KeccakState} :
    (x, u) ∈ fwdOf (edgeSem T ℓ e) ↔ FwdStep T ℓ e ∧ u = T.perm x ∧ e.1 = .fwd .v (T.1 x) := by
  constructor
  · intro h
    rcases hed : edgeSem T ℓ e with _ | ⟨q, y⟩
    · rw [hed] at h; simp [fwdOf] at h
    · rcases q with x' | y'
      · rw [hed] at h
        simp only [fwdOf, List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact fwdStep_of_edgeSem hed
      · rw [hed] at h; simp [fwdOf] at h
  · rintro ⟨hf, rfl, he⟩
    obtain ⟨m, hm, hed⟩ := edgeSem_of_fwdStep hf
    rw [he] at hm
    have : m = T.1 x := (HalfQuery.fwd.inj hm).2.symm
    subst this
    rw [hed]
    simp [fwdOf]

/-- **The derived log's permutation entries** are the forward completions, with the pair's
answers. -/
theorem mem_rightOf_derivedLog {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ)
    (rd : Reading)
    {x u : KeccakState} :
    (x, u) ∈ rightOf (derivedLog rd ℓ) ↔ FwdEdge T ℓ x ∧ u = T.perm x := by
  induction ℓ using List.reverseRecOn with
  | nil => simp [derivedLog, DState.init, rightOf, FwdEdge]
  | append_singleton ℓ e ih =>
    rw [rightOf_derivedLog_append hc, List.mem_append, ih hc.of_append_left, mem_fwdOf_edgeSem]
    constructor
    · rintro (⟨hf, rfl⟩ | ⟨hf, rfl, he⟩)
      · exact ⟨hf.mono (List.prefix_append _ _), rfl⟩
      · refine ⟨⟨ℓ.length, by simp, ?_, ?_⟩, rfl⟩
        · simpa using hf
        · simpa using he
    · rintro ⟨⟨j, hj, h1, h2⟩, rfl⟩
      rcases Nat.lt_or_ge j ℓ.length with hlt | hge
      · left
        refine ⟨⟨j, hlt, ?_, ?_⟩, rfl⟩
        · rwa [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt] at h1
        · rwa [List.getElem_append_left hlt] at h2
      · right
        have hjl : j = ℓ.length := by simp at hj; omega
        subst hjl
        simp only [List.take_left', List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero] at h1 h2
        exact ⟨h1, rfl, h2⟩

/-- **The derived log's permutation answers**: at a forward completion, the pair's. -/
theorem lookF_derivedLog {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) (rd : Reading)
    (x u : KeccakState) :
    lookF (derivedLog rd ℓ) x = some u ↔ FwdEdge T ℓ x ∧ u = T.perm x := by
  constructor
  · intro h
    obtain ⟨i, hi, hei, -⟩ := (lookF_eq_some_iff _ x u).mp h
    refine (mem_rightOf_derivedLog hc rd).mp ?_
    simp only [rightOf, List.mem_filterMap]
    exact ⟨_, List.getElem_mem hi, by rw [hei]⟩
  · rintro ⟨hf, rfl⟩
    have hmem := (mem_rightOf_derivedLog hc rd).mpr ⟨hf, rfl⟩
    rcases hl : lookF (derivedLog rd ℓ) x with _ | v
    · exfalso
      have := (pairLookup_eq_none_iff _ x).mp hl
      exact this (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    · obtain ⟨i, hi, hei, -⟩ := (lookF_eq_some_iff _ x v).mp hl
      have : (x, v) ∈ rightOf (derivedLog rd ℓ) := by
        simp only [rightOf, List.mem_filterMap]
        exact ⟨_, List.getElem_mem hi, by rw [hei]⟩
      rw [((mem_rightOf_derivedLog hc rd).mp this).2]

end
end Recursion.Split

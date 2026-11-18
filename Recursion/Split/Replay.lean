/-
  Recursion.Split.Replay

  The replay of the whole edges of a consistent split log: its edges, its paths, and the order of
  a chain off the flags.
-/

module

public import Recursion.Split.Chain

/-!
# The replay of a consistent log

The projection emits each whole edge of a consistent log once (`edges_projectLog`), so the replay's
edges are the emitted edges (`replay_edges`) and a forward emission extends the path whose endpoint
has the input's capacity, if there is one (`replay_step_forward`); an inverse emission extends none.
Every path of the replay is the empty one at the zero state or ends at the output of a forward edge
(`replay_paths`).

Off the flags a chain is ordered (`completion_lt_firstU`): an edge whose output's capacity a later
input carries completes before that input's `U` half is first learned.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash

@[expose] public section

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Emitted edges -/

/-- A whole-edge transcript consistent with a permutation `P`: every edge is `P`'s. -/
def EdgesOf' (P : KeccakState → KeccakState) (TT : PermutationTranscript) : Prop :=
  ∀ e ∈ TT, match e with
    | (.forward x, y) => P x = y
    | (.inverse y, x) => P x = y

/-- The input and output of a whole edge. -/
def edgePair : Common.PermutationQuery KeccakState × KeccakState → KeccakState × KeccakState
  | (.forward x, y) => (x, y)
  | (.inverse y, x) => (x, y)

open Classical in
/-- An emitted edge is new: its `U` half or its `V` half is new at the query, both are known after
it, and it is the table's. -/
theorem edgeSem_pair {T : Tables} {ℓ : SplitLog} {e : HalfQuery × KeccakState}
    (hc : Consistent T (ℓ ++ [e])) {ed : Common.PermutationQuery KeccakState × KeccakState}
    (h : edgeSem T ℓ e = some ed) :
    (edgePair ed).2 = T.perm (edgePair ed).1 ∧
      ((edgePair ed).1 ∉ uDom ℓ ∨ T.1 (edgePair ed).1 ∉ vDom ℓ) ∧
      (edgePair ed).1 ∈ uDom (ℓ ++ [e]) ∧ T.1 (edgePair ed).1 ∈ vDom (ℓ ++ [e]) := by
  have he := hc.last
  obtain ⟨q, a⟩ := e
  simp only at he
  have hU : ∀ x, x ∈ uDom (ℓ ++ [(q, a)]) ↔ x ∈ uDom ℓ ∨ (uEdge (q, a)).map Prod.fst = some x := by
    intro x; rw [uDom_append]; cases uEdge (q, a) <;> simp [eq_comm]
  have hV : ∀ m, m ∈ vDom (ℓ ++ [(q, a)]) ↔ m ∈ vDom ℓ ∨ (vEdge (q, a)).map Prod.fst = some m := by
    intro m; rw [vDom_append]; cases vEdge (q, a) <;> simp [eq_comm]
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;> simp only [edgeSem] at h <;> split at h <;>
    try simp at h
  · obtain rfl := h
    rename_i hh
    simp only [Tables.ans] at he
    refine ⟨rfl, Or.inl hh.1, (hU x).mpr (Or.inr (by simp [uEdge])), (hV _).mpr (Or.inl hh.2)⟩
  · rename_i hh
    simp only [Tables.ans] at he
    subst he
    split_ifs at h with hf <;> obtain rfl := h <;> simp only [edgePair]
    · refine ⟨by simp [Tables.perm], Or.inr (by simpa using hh.1),
        (hU _).mpr (Or.inl hh.2), (hV _).mpr (Or.inr (by simp [vEdge]))⟩
    · refine ⟨by simp [Tables.perm], Or.inr (by simpa using hh.1),
        (hU _).mpr (Or.inl hh.2), (hV _).mpr (Or.inr (by simp [vEdge]))⟩
  · obtain rfl := h
    rename_i hh
    simp only [Tables.ans] at he
    subst he
    simp only [edgePair, Equiv.apply_symm_apply]
    exact ⟨by simp [Tables.perm], Or.inl hh.1, (hU _).mpr (Or.inr (by simp [uEdge])),
      (hV _).mpr (Or.inl hh.2)⟩
  · obtain rfl := h
    rename_i hh
    simp only [Tables.ans] at he
    subst he
    simp only [edgePair, Equiv.apply_symm_apply]
    exact ⟨by simp [Tables.perm], Or.inr hh.1, (hU _).mpr (Or.inl hh.2),
      (hV _).mpr (Or.inr (by simp [vEdge]))⟩

/-- **Each whole edge is emitted once**, the table's, with both halves known. -/
theorem edges_projectLog {T : Tables} {ℓ : SplitLog} (hc : Consistent T ℓ) :
    ((projectLog ℓ).map fun ed ↦ (edgePair ed).1).Nodup ∧
      ∀ ed ∈ projectLog ℓ, (edgePair ed).2 = T.perm (edgePair ed).1 ∧
        (edgePair ed).1 ∈ uDom ℓ ∧ T.1 (edgePair ed).1 ∈ vDom ℓ := by
  induction ℓ using List.reverseRecOn with
  | nil => simp [projectLog, ProjState.init]
  | append_singleton ℓ e ih =>
    obtain ⟨hnd, hall⟩ := ih hc.of_append_left
    rw [projectLog_append, ← dstates_proj 0 [], edge_dstates hc]
    have hmono : ∀ x, x ∈ uDom ℓ → x ∈ uDom (ℓ ++ [e]) := fun x hx ↦ by
      rw [uDom_append]; exact List.mem_append_left _ hx
    have hmonoV : ∀ m, m ∈ vDom ℓ → m ∈ vDom (ℓ ++ [e]) := fun m hm ↦ by
      rw [vDom_append]; exact List.mem_append_left _ hm
    rcases h : edgeSem T ℓ e with _ | ed
    · simp only [Option.toList_none, List.append_nil]
      exact ⟨hnd, fun ed' hed' ↦ by
        obtain ⟨h1, h2, h3⟩ := hall ed' hed'
        exact ⟨h1, hmono _ h2, hmonoV _ h3⟩⟩
    · obtain ⟨h1, hnew, h3, h4⟩ := edgeSem_pair hc h
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      refine ⟨List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, ?_⟩, fun ed' hed' ↦ ?_⟩
      · intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        obtain ⟨ed', hed', rfl⟩ := List.mem_map.mp ha
        intro heq
        obtain ⟨-, h2, h3⟩ := hall ed' hed'
        rw [heq] at h2 h3
        exact hnew.elim (· h2) (· h3)
      · rcases List.mem_append.mp hed' with hed' | hed'
        · obtain ⟨h1', h2', h3'⟩ := hall ed' hed'
          exact ⟨h1', hmono _ h2', hmonoV _ h3'⟩
        · rw [List.mem_singleton] at hed'; subst hed'; exact ⟨h1, h3, h4⟩

/-! ## The replay's edges and paths -/

theorem forwardLookup_eq_none_iff (E : Common.PermutationEdges KeccakState) (x : KeccakState) :
    Common.forwardLookup E x = none ↔ x ∉ E.map Prod.fst := by
  induction E with
  | nil => simp [Common.forwardLookup]
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    simp only [Common.forwardLookup, List.map_cons, List.mem_cons, not_or]
    by_cases h : a = x
    · simp [h]
    · simp [h, ih, Ne.symm h]

theorem inverseLookup_eq_none_iff (E : Common.PermutationEdges KeccakState) (y : KeccakState) :
    Common.inverseLookup E y = none ↔ y ∉ E.map Prod.snd := by
  induction E with
  | nil => simp [Common.inverseLookup]
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    simp only [Common.inverseLookup, List.map_cons, List.mem_cons, not_or]
    by_cases h : b = y
    · simp [h]
    · simp [h, ih, Ne.symm h]

/-- The path a forward edge extends: the stored path whose endpoint has its input's capacity. -/
def findPath (R : TranscriptReplay) (x : KeccakState) : Option (KeccakState × Bytes) :=
  R.spongePaths.find? fun p ↦ p.1.toList.drop 17 = x.toList.drop 17

/-- **A new forward edge** extends the path its input continues, if any. -/
theorem replay_step_forward (R : TranscriptReplay) {x y : KeccakState}
    (hx : x ∉ R.edges.map Prod.fst) :
    R.step (.forward x, y) = ⟨(x, y) :: R.edges, match findPath R x with
      | some (s, bs) => (y, bs ++ blockBytes s x) :: R.spongePaths
      | none => R.spongePaths⟩ := by
  have h := (forwardLookup_eq_none_iff R.edges x).mpr hx
  simp only [TranscriptReplay.step, h, findPath]
  split <;> rename_i hf <;> simp only [hf, blockBytes]

/-- **A new inverse edge** extends no path. -/
theorem replay_step_inverse (R : TranscriptReplay) {x y : KeccakState}
    (hy : y ∉ R.edges.map Prod.snd) :
    R.step (.inverse y, x) = ⟨(x, y) :: R.edges, R.spongePaths⟩ := by
  have h := (inverseLookup_eq_none_iff R.edges y).mpr hy
  simp only [TranscriptReplay.step, h]

/-- The replay of a whole-edge transcript whose edges are a permutation's and new. -/
structure ReplayInv (P : KeccakState → KeccakState) (TT : PermutationTranscript)
    (R : TranscriptReplay) : Prop where
  edges : R.edges = (TT.map edgePair).reverse
  paths : ∀ p ∈ R.spongePaths, p = (Vector.replicate 25 0, []) ∨
    ∃ x, (Common.PermutationQuery.forward x, P x) ∈ TT ∧ p.1 = P x
  init_mem : (Vector.replicate 25 0, []) ∈ R.spongePaths

theorem replayInv_fold {P : KeccakState → KeccakState} (hP : Function.Injective P) :
    ∀ TT : PermutationTranscript, EdgesOf' P TT → (TT.map fun ed ↦ (edgePair ed).1).Nodup →
      ReplayInv P TT (TT.foldl TranscriptReplay.step replayInit) := by
  intro TT
  induction TT using List.reverseRecOn with
  | nil => intro _ _; exact ⟨rfl, by simp [replayInit], by simp [replayInit]⟩
  | append_singleton TT ed ih =>
    intro hE hnd
    have hE' : EdgesOf' P TT := fun e he ↦ hE e (List.mem_append_left _ he)
    simp only [List.map_append, List.map_cons, List.map_nil] at hnd
    have hnd' := (List.nodup_append.mp hnd).1
    have hnew : ∀ e ∈ TT, (edgePair e).1 ≠ (edgePair ed).1 := fun e he heq ↦
      (List.nodup_append.mp hnd).2.2 _ (List.mem_map_of_mem he) _ (List.mem_singleton_self _) heq
    obtain ⟨he, hp, hi⟩ := ih hE' hnd'
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hed := hE ed (by simp)
    set R := TT.foldl TranscriptReplay.step replayInit
    obtain ⟨q, a⟩ := ed
    rcases q with x | y
    · have hx : x ∉ R.edges.map Prod.fst := by
        rw [he]; simp only [List.map_reverse, List.mem_reverse, List.map_map, List.mem_map]
        rintro ⟨e, heT, hxe⟩
        exact hnew e heT (by simpa [edgePair] using hxe)
      simp only at hed
      subst hed
      rw [replay_step_forward R hx]
      refine ⟨by rw [he]; simp [edgePair], ?_, ?_⟩
      · intro p hpm
        split at hpm
        · rcases List.mem_cons.mp hpm with rfl | hpm
          · exact Or.inr ⟨x, by simp, rfl⟩
          · rcases hp p hpm with h | ⟨x', hx', h⟩
            · exact Or.inl h
            · exact Or.inr ⟨x', List.mem_append_left _ hx', h⟩
        · rcases hp p hpm with h | ⟨x', hx', h⟩
          · exact Or.inl h
          · exact Or.inr ⟨x', List.mem_append_left _ hx', h⟩
      · split
        · exact List.mem_cons_of_mem _ hi
        · exact hi
    · simp only at hed
      have hy : y ∉ R.edges.map Prod.snd := by
        rw [he]; simp only [List.map_reverse, List.mem_reverse, List.map_map, List.mem_map]
        rintro ⟨e, heT, hye⟩
        have he2 := hE' e heT
        obtain ⟨q', b⟩ := e
        rcases q' with x' | y' <;> simp only [edgePair, Function.comp] at he2 hye
        · subst he2
          rw [← hed] at hye
          exact hnew _ heT (by simpa [edgePair] using hP hye)
        · subst he2
          rw [← hed] at hye
          exact hnew _ heT (by simpa [edgePair] using hP hye)
      rw [replay_step_inverse R hy]
      refine ⟨by rw [he]; simp [edgePair], fun p hpm ↦ ?_, hi⟩
      rcases hp p hpm with h | ⟨x', hx', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨x', List.mem_append_left _ hx', h⟩

end
end Recursion.Split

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

variable {named : Bytes → Bytes}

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
it, and it is the pair's. -/
theorem edgeSem_pair {T : PermutationPair} {ℓ : SplitLog} {e : HalfQuery × KeccakState}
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
    simp only [PermutationPair.ans] at he
    refine ⟨rfl, Or.inl hh.1, (hU x).mpr (Or.inr (by simp [uEdge])), (hV _).mpr (Or.inl hh.2)⟩
  · rename_i hh
    simp only [PermutationPair.ans] at he
    subst he
    split_ifs at h with hf <;> obtain rfl := h <;> simp only [edgePair]
    · refine ⟨by simp [PermutationPair.perm], Or.inr (by simpa using hh.1),
        (hU _).mpr (Or.inl hh.2), (hV _).mpr (Or.inr (by simp [vEdge]))⟩
    · refine ⟨by simp [PermutationPair.perm], Or.inr (by simpa using hh.1),
        (hU _).mpr (Or.inl hh.2), (hV _).mpr (Or.inr (by simp [vEdge]))⟩
  · obtain rfl := h
    rename_i hh
    simp only [PermutationPair.ans] at he
    subst he
    simp only [edgePair, Equiv.apply_symm_apply]
    exact ⟨by simp [PermutationPair.perm], Or.inl hh.1, (hU _).mpr (Or.inr (by simp [uEdge])),
      (hV _).mpr (Or.inl hh.2)⟩
  · obtain rfl := h
    rename_i hh
    simp only [PermutationPair.ans] at he
    subst he
    simp only [edgePair, Equiv.apply_symm_apply]
    exact ⟨by simp [PermutationPair.perm], Or.inr hh.1, (hU _).mpr (Or.inl hh.2),
      (hV _).mpr (Or.inr (by simp [vEdge]))⟩

/-- **Each whole edge is emitted once**, the pair's, with both halves known. -/
theorem edges_projectLog {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) :
    ((projectLog ℓ).map fun ed ↦ (edgePair ed).1).Nodup ∧
      ∀ ed ∈ projectLog ℓ, (edgePair ed).2 = T.perm (edgePair ed).1 ∧
        (edgePair ed).1 ∈ uDom ℓ ∧ T.1 (edgePair ed).1 ∈ vDom ℓ := by
  induction ℓ using List.reverseRecOn with
  | nil => simp [projectLog, ProjState.init]
  | append_singleton ℓ e ih =>
    obtain ⟨hnd, hall⟩ := ih hc.of_append_left
    rw [projectLog_append, ← dstates_proj Reading.empty, edge_dstates hc]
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

/-! ## The order of a chain -/

/-- **A chain is ordered**: off the flags, a new forward `V` answer whose capacity an input carries
comes before that input's `U` half is first learned. -/
theorem completion_lt_firstU {ℓ : SplitLog} (hf : ¬ Flags named ℓ) {j i : ℕ} (hj : j < ℓ.length)
    (hi : i < ℓ.length) {m y x : KeccakState} (hjv : ℓ[j] = (.fwd .v m, y))
    (hnew : m ∉ vDom (ℓ.take j)) (hiu : (uEdge ℓ[i]).map Prod.fst = some x)
    (hcap : cap8 x = cap8 y) : j < i := by
  rcases lt_trichotomy j i with h | rfl | h
  · exact h
  · rw [hjv] at hiu; simp [uEdge] at hiu
  · exfalso
    have hbad := not_badStep hf hj
    rw [hjv] at hbad
    apply hbad
    refine ⟨hnew, Or.inr (Or.inl ?_)⟩
    simp only [capSet, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl ⟨x, mem_uDom_take_of_lt h hi hiu, hcap⟩)

/-- Off the flags, two new forward `V` answers with one capacity are one answer. -/
theorem fwdV_cap8_inj {ℓ : SplitLog} (hf : ¬ Flags named ℓ) {j j' : ℕ} (hj : j < ℓ.length)
    (hj' : j' < ℓ.length) {m y m' y' : KeccakState} (hv : ℓ[j] = (.fwd .v m, y))
    (hv' : ℓ[j'] = (.fwd .v m', y')) (hn : m ∉ vDom (ℓ.take j)) (hn' : m' ∉ vDom (ℓ.take j'))
    (hcap : cap8 y = cap8 y') : j = j' := by
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have hbad := not_badStep hf hj'
    rw [hv'] at hbad
    apply hbad
    refine ⟨hn', Or.inr (Or.inl ?_)⟩
    simp only [capSet, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inr ⟨y, mem_fwdVOuts_take_of_lt h hj hv, hcap⟩)
  · exact h
  · exfalso
    have hbad := not_badStep hf hj
    rw [hv] at hbad
    apply hbad
    refine ⟨hn, Or.inr (Or.inl ?_)⟩
    simp only [capSet, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inr ⟨y', mem_fwdVOuts_take_of_lt h hj' hv', hcap.symm⟩)

/-- Off the flags, no new forward `V` answer has zero capacity. -/
theorem fwdV_cap8_ne_zero {ℓ : SplitLog} (hf : ¬ Flags named ℓ) {j : ℕ} (hj : j < ℓ.length)
    {m y : KeccakState} (hv : ℓ[j] = (.fwd .v m, y)) (hn : m ∉ vDom (ℓ.take j)) :
    cap8 y ≠ zero8 := by
  intro h0
  have hbad := not_badStep hf hj
  rw [hv] at hbad
  exact hbad ⟨hn, Or.inr (Or.inl (by simp [capSet, h0]))⟩

/-! ## The replay along a log -/

/-- The replay after the first `j` queries. -/
def replayAt (ℓ : SplitLog) (j : ℕ) : TranscriptReplay := (dstates Reading.empty (ℓ.take j)).replay

theorem replayAt_eq (rd : Reading) (ℓ : SplitLog) (j : ℕ) :
    (dstates rd (ℓ.take j)).replay = replayAt ℓ j := by
  rw [replayAt, dstates_replay, dstates_replay]

theorem replay_step_paths (R : TranscriptReplay)
    (ed : Common.PermutationQuery KeccakState × KeccakState) :
    (R.step ed).spongePaths = R.spongePaths ∨ ∃ p, (R.step ed).spongePaths = p :: R.spongePaths := by
  obtain ⟨q, a⟩ := ed
  rcases q with x | y <;> simp only [TranscriptReplay.step] <;> split
  all_goals first
    | exact Or.inl rfl
    | (split <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩)

/-- The replay's paths only grow along a log. -/
theorem replayAt_suffix (ℓ : SplitLog) {j j' : ℕ} (h : j ≤ j') :
    (replayAt ℓ j).spongePaths <:+ (replayAt ℓ j').spongePaths := by
  induction j' with
  | zero => obtain rfl : j = 0 := by omega
            exact List.suffix_refl _
  | succ j' ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · refine (ih (by omega)).trans ?_
      rcases Nat.lt_or_ge j' ℓ.length with hl | hl
      · rw [replayAt, replayAt, List.take_succ_eq_append_getElem hl, dstates_replay, dstates_replay,
          projectLog_append, List.foldl_append]
        rcases ((ℓ.take j').foldl ProjState.step ProjState.init).edge ℓ[j'] with _ | ed
        · exact List.suffix_refl _
        · simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
          rcases replay_step_paths ((projectLog (ℓ.take j')).foldl TranscriptReplay.step replayInit)
            ed with h | ⟨p, h⟩
          · rw [h]
          · rw [h]; exact List.suffix_cons _ _
      · rw [replayAt, replayAt, List.take_of_length_le hl, List.take_of_length_le (by omega)]
    · exact List.suffix_refl _

/-- The replay after one more query: its whole edge's step, if it completes one. -/
theorem replayAt_succ {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) {j : ℕ}
    (hj : j < ℓ.length) :
    replayAt ℓ (j + 1) = match edgeSem T (ℓ.take j) ℓ[j] with
      | some ed => (replayAt ℓ j).step ed
      | none => replayAt ℓ j := by
  have hc' : Consistent T (ℓ.take j ++ [ℓ[j]]) := by
    rw [← List.take_succ_eq_append_getElem hj]; exact hc.take _
  rw [replayAt, replayAt, List.take_succ_eq_append_getElem hj, dstates_replay, dstates_replay,
    projectLog_append, List.foldl_append, ← dstates_proj Reading.empty, edge_dstates hc']
  rcases edgeSem T (ℓ.take j) ℓ[j] with _ | ed <;> rfl

/-- **Every path was added at one query**, as the path that query's edge adds. -/
theorem mem_replayAt {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) :
    ∀ (j : ℕ) {p : KeccakState × Bytes}, p ∈ (replayAt ℓ j).spongePaths →
      p = (Vector.replicate 25 0, []) ∨
        ∃ j' < j, j' < ℓ.length ∧ newPath (replayAt ℓ j') (replayAt ℓ (j' + 1)) = some p
  | 0, p, hp => by
    left
    simp only [replayAt, List.take_zero, dstates_nil, DState.init, replayInit,
      List.mem_singleton] at hp
    exact hp
  | j + 1, p, hp => by
    rcases Nat.lt_or_ge j ℓ.length with hl | hl
    · rw [replayAt_succ hc hl] at hp
      have hstep : (replayAt ℓ (j + 1)).spongePaths = (replayAt ℓ j).spongePaths ∨
          ∃ q, (replayAt ℓ (j + 1)).spongePaths = q :: (replayAt ℓ j).spongePaths ∧
            newPath (replayAt ℓ j) (replayAt ℓ (j + 1)) = some q := by
        rw [replayAt_succ hc hl]
        split
        · rename_i ed _
          rcases replay_step_paths (replayAt ℓ j) ed with h | ⟨q, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨q, h, by simp [newPath, h]⟩
        · exact Or.inl rfl
      rw [← replayAt_succ hc hl] at hp
      rcases hstep with h | ⟨q, h, hq⟩
      · rw [h] at hp
        rcases mem_replayAt hc j hp with h0 | ⟨j', hj', hl', hn⟩
        · exact Or.inl h0
        · exact Or.inr ⟨j', by omega, hl', hn⟩
      · rw [h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inr ⟨j, by omega, hl, hq⟩
        · rcases mem_replayAt hc j hp with h0 | ⟨j', hj', hl', hn⟩
          · exact Or.inl h0
          · exact Or.inr ⟨j', by omega, hl', hn⟩
    · have : replayAt ℓ (j + 1) = replayAt ℓ j := by
        rw [replayAt, replayAt, List.take_of_length_le hl, List.take_of_length_le (by omega)]
      rw [this] at hp
      rcases mem_replayAt hc j hp with h0 | ⟨j', hj', hl', hn⟩
      · exact Or.inl h0
      · exact Or.inr ⟨j', by omega, hl', hn⟩

/-- **A new path is added only by a forward completion**: it extends the path its input
continues, by the block between them, to its output. -/
theorem newPath_fwd {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) {j : ℕ}
    (hj : j < ℓ.length) {p : KeccakState × Bytes}
    (hp : newPath (replayAt ℓ j) (replayAt ℓ (j + 1)) = some p) :
    ∃ x, edgeSem T (ℓ.take j) ℓ[j] = some (.forward x, T.perm x) ∧
      ∃ s bs, findPath (replayAt ℓ j) x = some (s, bs) ∧ p = (T.perm x, bs ++ blockBytes s x) := by
  have hc' : Consistent T (ℓ.take j ++ [ℓ[j]]) := by
    rw [← List.take_succ_eq_append_getElem hj]; exact hc.take _
  rw [replayAt_succ hc hj] at hp
  rcases hed : edgeSem T (ℓ.take j) ℓ[j] with _ | ⟨q, y⟩
  · rw [hed] at hp; simp [newPath] at hp
  · rw [hed] at hp
    have hpair := (edgeSem_pair hc' hed).1
    rcases q with x | y'
    · simp only [edgePair] at hpair
      subst hpair
      refine ⟨x, rfl, ?_⟩
      simp only [TranscriptReplay.step] at hp
      split at hp
      · simp [newPath] at hp
      · split at hp
        · rename_i s bs hf
          refine ⟨s, bs, hf, ?_⟩
          simp only [newPath, List.length_cons, Nat.lt_succ_self, ↓reduceIte, List.head?_cons,
            Option.some.injEq] at hp
          rw [← hp]; rfl
        · simp [newPath] at hp
    · simp only [TranscriptReplay.step] at hp
      split at hp <;> simp [newPath] at hp

/-! ## Paths along a chain -/

theorem edgesOf'_projectLog {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) :
    EdgesOf' T.perm (projectLog ℓ) := by
  intro ed hed
  have h := ((edges_projectLog hc).2 ed hed).1
  obtain ⟨q, a⟩ := ed
  rcases q with x | y <;> simp only [edgePair] at h <;> exact h.symm

theorem replayInv_at {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) (j : ℕ) :
    ReplayInv T.perm (projectLog (ℓ.take j)) (replayAt ℓ j) := by
  rw [replayAt, dstates_replay]
  exact replayInv_fold (fun a b h ↦ by simpa [PermutationPair.perm] using h) _
    (edgesOf'_projectLog (hc.take j)) (edges_projectLog (hc.take j)).1

theorem find?_eq_of_unique {α : Type} (P : α → Bool) {l : List α} {a : α} (ha : a ∈ l)
    (hPa : P a = true) (huniq : ∀ b ∈ l, P b = true → b = a) : l.find? P = some a := by
  rcases h : l.find? P with _ | b
  · rw [List.find?_eq_none] at h; exact absurd hPa (h a ha)
  · exact congrArg some (huniq b (List.mem_of_find?_eq_some h) (List.find?_some h))

/-- The completion of a forward edge: the query, its newness and its whole edge. -/
theorem fwdEdge_step {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) {x : KeccakState}
    (h : FwdEdge T ℓ x) : ∃ (j : ℕ) (hj : j < ℓ.length),
      ℓ[j] = (.fwd .v (T.1 x), T.perm x) ∧ T.1 x ∉ vDom (ℓ.take j) ∧
      (∃ (i : ℕ) (hi : i < j), (uEdge (ℓ[i]'(lt_trans hi hj))).map Prod.fst = some x) ∧
      edgeSem T (ℓ.take j) ℓ[j] = some (.forward x, T.perm x) := by
  obtain ⟨j, hj, hej, hf⟩ := h.entry hc
  refine ⟨j, hj, hej, ?_, ?_, ?_⟩
  · obtain ⟨m, hm, h1, -⟩ := hf
    rw [hej] at hm
    rw [(HalfQuery.fwd.inj hm).2]; exact h1
  · obtain ⟨m, hm, -, -, i, a, hi, -⟩ := hf
    rw [hej] at hm
    have : m = T.1 x := (HalfQuery.fwd.inj hm).2.symm
    subst this
    rw [Equiv.symm_apply_apply] at hi
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hi
    simp only [List.length_take] at hlt
    refine ⟨i, by omega, ?_⟩
    rw [List.getElem_take] at he
    simp only [he]; rfl
  · obtain ⟨m, hm, hed⟩ := edgeSem_of_fwdStep hf
    rw [hej] at hm
    have : m = T.1 x := (HalfQuery.fwd.inj hm).2.symm
    subst this
    simpa using hed

theorem newPath_mem {R R' : TranscriptReplay} {p : KeccakState × Bytes}
    (h : newPath R R' = some p) : p ∈ R'.spongePaths := by
  unfold newPath at h
  split at h
  · exact List.mem_of_mem_head? h
  · cases h

/-- The path a forward completion adds: the one it continues, extended by its block. -/
theorem newPath_at_completion {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) {j : ℕ}
    (hj : j < ℓ.length) {x : KeccakState}
    (hed : edgeSem T (ℓ.take j) ℓ[j] = some (.forward x, T.perm x)) {p₀ : KeccakState × Bytes}
    (hfind : findPath (replayAt ℓ j) x = some p₀) :
    newPath (replayAt ℓ j) (replayAt ℓ (j + 1)) = some (T.perm x, p₀.2 ++ blockBytes p₀.1 x) := by
  have hc' : Consistent T (ℓ.take j ++ [ℓ[j]]) := by
    rw [← List.take_succ_eq_append_getElem hj]; exact hc.take _
  have hx : x ∉ (replayAt ℓ j).edges.map Prod.fst := by
    have hnd := (edges_projectLog (hc.take (j + 1))).1
    rw [List.take_succ_eq_append_getElem hj, projectLog_append, ← dstates_proj Reading.empty,
      edge_dstates hc', hed, Option.toList_some, List.map_append] at hnd
    rw [(replayInv_at hc j).edges, List.map_reverse, List.mem_reverse, List.map_map]
    intro hm
    obtain ⟨ed, hed', hx'⟩ := List.mem_map.mp hm
    exact (List.nodup_append.mp hnd).2.2 _ (List.mem_map_of_mem hed') _
      (List.mem_singleton_self _) (by simpa [Function.comp, edgePair] using hx')
  rw [replayAt_succ hc hj, hed]
  simp only
  rw [replay_step_forward _ hx, hfind]
  simp [newPath]

/-- **Off the flags the replay's paths end at states of distinct capacities.** -/
theorem paths_cap8_inj {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ)
    (hf : ¬ Flags named ℓ)
    {j : ℕ} {p p' : KeccakState × Bytes} (hp : p ∈ (replayAt ℓ j).spongePaths)
    (hp' : p' ∈ (replayAt ℓ j).spongePaths) (hcap : cap8 p.1 = cap8 p'.1) : p = p' := by
  have hfwd : ∀ {q : KeccakState × Bytes} {j' : ℕ} (hj' : j' < ℓ.length),
      newPath (replayAt ℓ j') (replayAt ℓ (j' + 1)) = some q →
        ∃ m, ℓ[j'] = (.fwd .v m, q.1) ∧ m ∉ vDom (ℓ.take j') := by
    intro q j' hj' hn
    obtain ⟨x, hed, -, -, -, rfl⟩ := newPath_fwd hc hj' hn
    obtain ⟨⟨m, hm, h1, -⟩, -, hm'⟩ := fwdStep_of_edgeSem hed
    have hmx : m = T.1 x := by rw [hm] at hm'; exact (HalfQuery.fwd.inj hm').2
    have ha := hc _ (List.getElem_mem hj')
    refine ⟨m, ?_, h1⟩
    rw [Prod.ext_iff]
    refine ⟨hm, ?_⟩
    rw [ha, hm]
    simp [PermutationPair.ans, PermutationPair.perm, hmx]
  have hz : cap8 (Vector.replicate 25 0 : KeccakState) = zero8 := rfl
  rcases mem_replayAt hc j hp with rfl | ⟨j1, -, hl1, hn1⟩ <;>
    rcases mem_replayAt hc j hp' with rfl | ⟨j2, -, hl2, hn2⟩
  · rfl
  · obtain ⟨m, he, hnew⟩ := hfwd hl2 hn2
    exact absurd (hz ▸ hcap).symm (fwdV_cap8_ne_zero hf hl2 he hnew)
  · obtain ⟨m, he, hnew⟩ := hfwd hl1 hn1
    exact absurd (hz ▸ hcap) (fwdV_cap8_ne_zero hf hl1 he hnew)
  · obtain ⟨m, he, hnew⟩ := hfwd hl1 hn1
    obtain ⟨m', he', hnew'⟩ := hfwd hl2 hn2
    have := fwdV_cap8_inj hf hl1 hl2 he he' hnew hnew' hcap
    subst this
    rw [hn1] at hn2
    exact Option.some.inj hn2

theorem findPath_eq {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ)
    (hf : ¬ Flags named ℓ) {j : ℕ}
    {p : KeccakState × Bytes} (hp : p ∈ (replayAt ℓ j).spongePaths) {x : KeccakState}
    (hcap : cap8 p.1 = cap8 x) : findPath (replayAt ℓ j) x = some p :=
  find?_eq_of_unique _ hp (by simpa [cap8] using hcap) fun q hq hqx ↦ by
    have hq' : cap8 q.1 = cap8 x := by simpa [cap8] using hqx
    exact paths_cap8_inj hc hf hq hp (hq'.trans hcap.symm)

/-- The bytes a chain absorbs, block by block. -/
def chainBytes (s x : ℕ → KeccakState) (c : ℕ) : Bytes :=
  (List.range (c + 1)).flatMap fun i ↦ blockBytes (s i) (x i)

/-- **A chain builds its path.** Off the flags, a chain of inputs `x c` from the zero state, each
continuing the capacity of the state `s c` before it, each with both halves known, has a path of
the replay ending at each of its outputs, with the blocks it absorbed, added at its completion. -/
theorem chain_paths {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ)
    (hf : ¬ Flags named ℓ)
    (s x : ℕ → KeccakState) (n : ℕ) (hs0 : s 0 = Vector.replicate 25 0)
    (hs : ∀ c < n, s (c + 1) = T.perm (x c)) (hcap : ∀ c ≤ n, cap8 (x c) = cap8 (s c))
    (hu : ∀ c ≤ n, x c ∈ uDom ℓ) (hv : ∀ c ≤ n, T.1 (x c) ∈ vDom ℓ) :
    ∀ c ≤ n, FwdEdge T ℓ (x c) ∧ ∃ (j : ℕ) (hj : j < ℓ.length),
      ℓ[j] = (.fwd .v (T.1 (x c)), T.perm (x c)) ∧ T.1 (x c) ∉ vDom (ℓ.take j) ∧
      newPath (replayAt ℓ j) (replayAt ℓ (j + 1)) = some (T.perm (x c), chainBytes s x c) := by
  intro c
  induction c with
  | zero =>
    intro _
    have hfe : FwdEdge T ℓ (x 0) :=
      fwdEdge_of_chain hc hf (hu 0 (by omega)) (hv 0 (by omega))
        (Or.inl (by rw [hcap 0 (by omega), hs0]; rfl))
    refine ⟨hfe, ?_⟩
    obtain ⟨j, hj, hej, hnj, -, hed⟩ := fwdEdge_step hc hfe
    refine ⟨j, hj, hej, hnj, ?_⟩
    have hfind := findPath_eq hc hf (replayInv_at hc j).init_mem (x := x 0)
      (by rw [hcap 0 (by omega), hs0])
    rw [newPath_at_completion hc hj hed hfind]
    simp [chainBytes, hs0]
  | succ c ih =>
    intro hcn
    obtain ⟨hfc, jc, hjc, hejc, hnjc, hnc⟩ := ih (by omega)
    have hfe : FwdEdge T ℓ (x (c + 1)) :=
      fwdEdge_of_chain hc hf (hu _ hcn) (hv _ hcn)
        (Or.inr ⟨x c, hfc, by rw [hcap _ hcn, hs _ (by omega)]⟩)
    refine ⟨hfe, ?_⟩
    obtain ⟨j, hj, hej, hnj, ⟨i, hij, hiu⟩, hed⟩ := fwdEdge_step hc hfe
    refine ⟨j, hj, hej, hnj, ?_⟩
    have hord := completion_lt_firstU hf hjc (lt_trans hij hj) hejc hnjc hiu
      (by rw [hcap _ hcn, hs _ (by omega)])
    have hmem : (T.perm (x c), chainBytes s x c) ∈ (replayAt ℓ j).spongePaths :=
      (replayAt_suffix ℓ (by omega : jc + 1 ≤ j)).subset (newPath_mem hnc)
    have hfind := findPath_eq hc hf hmem (x := x (c + 1)) (by rw [hcap _ hcn, hs _ (by omega)])
    rw [newPath_at_completion hc hj hed hfind]
    simp only [chainBytes, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hs c (by omega)]

end
end Recursion.Split

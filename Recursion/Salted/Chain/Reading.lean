/-
  Recursion.Salted.Chain.Reading

  The chain reading of a transcript: its monotonicity, the extractor's reading inside it, and the
  invariant of the replay under which the two readings agree.
-/

import RecursionStatement.Salted.Awareness
import Recursion.Salted.Ideal.Shadow
import Recursion.Split.Listing
import Recursion.Split.ProbCount
import LeanVM.Wire.ReadWrite

/-!
# The chain reading

* **Monotone** (`chainListMonotone`): a chain of a sublist of `T'` is a chain of `T'`.
* **The extractor's reading inside it** (`queriedListInChainList`): every sponge path of leanVM's
  replay (`TranscriptReplay.step`) is the end of a chain, a sublist of the transcript
  (`exists_chain_of_mem_paths`).
* **The replay's invariant** (`ChainInv`): the paths' states have distinct capacities, and every
  path extends along every edge whose input has its state's capacity. Under it, and when the
  transcript's forward queries are edges of the replay, every chain ends at a path
  (`chainEnd_mem_paths`), so the chains' evaluations are the extractor's
  (`mem_chainEvaluations_iff`).
* **Unique answers** (`chainEvaluations_unique`): when the transcript answers each forward query
  alike, the bytes of a chain determine its last answer, since a block and the state before it
  determine the query's input (`blockInput_blockBytes`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile.Rom
open Recursion.Split (cap8 zero8 blockInput blockBytes lane_blockInput_ge lane_eq_of_cap8_eq)
open LeanVM.Wire (lanes_flatMap_wordBytes)

/-! ## The keyed messages of a list of inputs -/

/-- The filter of the keyed messages under `seed`. -/
def keyedOf (seed : Digest) (y : Bytes) : Option Bytes :=
  if y.take 272 = digestBytes seed ++ List.replicate 240 0 then some (y.drop 272) else none

theorem mem_filterMap_keyedOf (seed : Digest) (I : List Bytes) (x : Bytes) :
    x ∈ I.filterMap (keyedOf seed) ↔ keyedInput seed x ∈ I := by
  have hl : (digestBytes seed ++ List.replicate 240 (0 : UInt8)).length = 272 := by
    rw [List.length_append, digestBytes_length, List.length_replicate]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨y, hy, h⟩
    unfold keyedOf at h
    split at h
    · rename_i hpre
      cases h
      have : y = keyedInput seed (y.drop 272) := by
        rw [keyedInput, ← hpre, List.take_append_drop]
      rw [← this]
      exact hy
    · cases h
  · intro h
    refine ⟨_, h, ?_⟩
    rw [keyedOf, keyedInput, List.take_left' hl, ite_eq_left rfl, List.drop_left' hl]

theorem mem_chainList (seed : Digest) (T : PermutationTranscript) (x : Bytes) :
    x ∈ chainList seed T ↔ keyedInput seed x ∈ (chainEvaluations T).map (·.1) :=
  mem_filterMap_keyedOf seed _ x

/-! ## Chains -/

theorem rateBytes_eq : rateBytes = blockBytes := rfl

theorem chainEnd_append (c : PermutationTranscript)
    (e : Common.PermutationQuery KeccakState × KeccakState) :
    chainEnd (c ++ [e]) = chainStep (chainEnd c) e := by
  rw [chainEnd, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem chainEnd_nil : chainEnd [] = some (Vector.replicate 25 0, []) := rfl

/-- One step of a chain, unfolded. -/
theorem chainStep_eq_some {acc : Option (KeccakState × Bytes)}
    {e : Common.PermutationQuery KeccakState × KeccakState} {p : KeccakState × Bytes}
    (h : chainStep acc e = some p) :
    ∃ q x, acc = some q ∧ e.1 = .forward x ∧ cap8 q.1 = cap8 x ∧
      p = (e.2, q.2 ++ blockBytes q.1 x) := by
  rcases acc with _ | q
  · simp [chainStep] at h
  · rcases e with ⟨x | y, u⟩
    · simp only [chainStep, Option.bind_some] at h
      split at h
      · rename_i hc
        cases h
        exact ⟨q, x, rfl, rfl, hc, rfl⟩
      · cases h
    · simp [chainStep] at h

theorem chainStep_forward {q : KeccakState × Bytes} {x y : KeccakState} (hc : cap8 q.1 = cap8 x) :
    chainStep (some q) (.forward x, y) = some (y, q.2 ++ blockBytes q.1 x) := by
  simp only [chainStep, Option.bind_some]
  simp only [cap8] at hc
  simp only [hc, ↓reduceIte]
  rfl

theorem chainEvaluations_mono {T T' : PermutationTranscript} (h : T.Sublist T')
    {p : Bytes × Digest} (hp : p ∈ chainEvaluations T) : p ∈ chainEvaluations T' := by
  simp only [chainEvaluations, List.mem_filterMap, List.mem_sublists] at hp ⊢
  obtain ⟨c, hc, hp⟩ := hp
  exact ⟨c, hc.trans h, hp⟩

/-- **Other queries hide no chain.** -/
theorem chainListMonotone : ChainListMonotone := by
  intro seed T T' h x hx
  rw [mem_chainList] at hx ⊢
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨p, chainEvaluations_mono h hp, hpx⟩

/-! ## The extractor's reading is inside the chain reading -/

/-- The replay of a transcript from no edge and the zero state. -/
abbrev replayOfT (T : PermutationTranscript) : TranscriptReplay :=
  T.foldl TranscriptReplay.step ⟨[], [(Vector.replicate 25 0, [])]⟩

theorem replayOfT_append (T : PermutationTranscript)
    (e : Common.PermutationQuery KeccakState × KeccakState) :
    replayOfT (T ++ [e]) = (replayOfT T).step e := by
  rw [replayOfT, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **Every path of the replay ends a chain of the transcript.** -/
theorem exists_chain_of_mem_paths :
    ∀ (T : PermutationTranscript) {p : KeccakState × Bytes}, p ∈ (replayOfT T).spongePaths →
      ∃ c, c.Sublist T ∧ chainEnd c = some p := by
  intro T
  induction T using List.reverseRecOn with
  | nil =>
    intro p hp
    simp only [replayOfT, List.foldl_nil, List.mem_singleton] at hp
    exact ⟨[], List.Sublist.slnil, by rw [hp]; rfl⟩
  | append_singleton T e ih =>
    intro p hp
    rw [replayOfT_append] at hp
    have hold : ∀ {p}, p ∈ (replayOfT T).spongePaths → ∃ c, c.Sublist (T ++ [e]) ∧ chainEnd c = some p :=
      fun hp ↦ by
        obtain ⟨c, hc, he⟩ := ih hp
        exact ⟨c, hc.trans (List.sublist_append_left _ _), he⟩
    rcases e with ⟨x | y, u⟩
    · simp only [TranscriptReplay.step] at hp
      split at hp
      · exact hold hp
      · split at hp
        · rename_i s bs hfind
          rcases List.mem_cons.mp hp with rfl | hp
          · obtain ⟨c, hc, he⟩ := ih (List.mem_of_find?_eq_some hfind)
            have hcap : cap8 s = cap8 x := by
              have := List.find?_some hfind
              simpa [cap8] using this
            refine ⟨c ++ [(.forward x, u)], hc.append (List.Sublist.refl _), ?_⟩
            rw [chainEnd_append, he, chainStep_forward hcap]
            rfl
          · exact hold hp
        · exact hold hp
    · simp only [TranscriptReplay.step] at hp
      split at hp <;> exact hold hp

theorem mem_chainEvaluations_of_mem {T : PermutationTranscript} {p : Bytes × Digest}
    (hp : p ∈ keccakEvaluationsOfTranscript T) : p ∈ chainEvaluations T := by
  simp only [keccakEvaluationsOfTranscript, List.mem_filterMap] at hp
  obtain ⟨q, hq, hp⟩ := hp
  obtain ⟨c, hc, he⟩ := exists_chain_of_mem_paths T hq
  simp only [chainEvaluations, List.mem_filterMap, List.mem_sublists]
  exact ⟨c, hc, by rw [he, Option.bind_some]; exact hp⟩

/-- **The chain reading holds the extractor's.** -/
theorem queriedListInChainList : QueriedListInChainList := by
  intro seed T x hx
  rw [mem_queriedList] at hx
  rw [mem_chainList]
  simp only [transcriptInputs, List.mem_map] at hx ⊢
  obtain ⟨p, hp, h⟩ := hx
  exact ⟨p, mem_chainEvaluations_of_mem hp, h⟩

/-! ## The replay's invariant -/

/-- **The replay's invariant**: the zero state's path is a path, the paths' states have distinct
capacities, and every path extends along every edge whose input has its state's capacity. -/
structure ChainInv (R : TranscriptReplay) : Prop where
  zero_mem : (Vector.replicate 25 0, ([] : Bytes)) ∈ R.spongePaths
  nodup : (R.spongePaths.map fun p ↦ cap8 p.1).Nodup
  closed : ∀ p ∈ R.spongePaths, ∀ e ∈ R.edges, cap8 p.1 = cap8 e.1 →
    (e.2, p.2 ++ blockBytes p.1 e.1) ∈ R.spongePaths

/-- **Under the invariant every chain along edges ends at a path.** -/
theorem chainEnd_mem_paths {R : TranscriptReplay} (hI : ChainInv R) :
    ∀ (c : PermutationTranscript), (∀ x y, (.forward x, y) ∈ c → (x, y) ∈ R.edges) →
      ∀ {p}, chainEnd c = some p → p ∈ R.spongePaths := by
  intro c
  induction c using List.reverseRecOn with
  | nil =>
    intro _ p hp
    rw [chainEnd_nil] at hp
    cases hp
    exact hI.zero_mem
  | append_singleton c e ih =>
    intro hc p hp
    rw [chainEnd_append] at hp
    obtain ⟨q, x, hq, he, hcap, rfl⟩ := chainStep_eq_some hp
    have hq' := ih (fun x y h ↦ hc x y (List.mem_append_left _ h)) hq
    rcases e with ⟨_, y⟩
    cases he
    exact hI.closed q hq' (x, y) (hc x y (List.mem_append_right _ (List.mem_singleton_self _))) hcap

/-- **Under the invariant the chains' evaluations are the extractor's.** -/
theorem mem_chainEvaluations_iff {T : PermutationTranscript} (hI : ChainInv (replayOfT T))
    (hc : ∀ x y, (.forward x, y) ∈ T → (x, y) ∈ (replayOfT T).edges) (p : Bytes × Digest) :
    p ∈ chainEvaluations T ↔ p ∈ keccakEvaluationsOfTranscript T := by
  refine ⟨fun hp ↦ ?_, mem_chainEvaluations_of_mem⟩
  simp only [chainEvaluations, List.mem_filterMap, List.mem_sublists] at hp
  obtain ⟨c, hcT, hp⟩ := hp
  rcases he : chainEnd c with _ | q
  · rw [he] at hp
    cases hp
  rw [he, Option.bind_some] at hp
  have hq := chainEnd_mem_paths hI c (fun x y h ↦ hc x y (hcT.subset h)) he
  simp only [keccakEvaluationsOfTranscript, List.mem_filterMap]
  exact ⟨q, hq, hp⟩

/-! ## Unique answers -/

theorem length_blockBytes (s x : KeccakState) : (blockBytes s x).length = 136 := by
  simp [blockBytes, List.length_flatMap, wordBytes]

theorem length_chainEnd :
    ∀ (c : PermutationTranscript) {p}, chainEnd c = some p → p.2.length = 136 * c.length := by
  intro c
  induction c using List.reverseRecOn with
  | nil =>
    intro p hp
    rw [chainEnd_nil] at hp
    cases hp
    rfl
  | append_singleton c e ih =>
    intro p hp
    rw [chainEnd_append] at hp
    obtain ⟨q, x, hq, -, -, rfl⟩ := chainStep_eq_some hp
    rw [List.length_append, ih hq, length_blockBytes, List.length_append, List.length_singleton]
    ring

/-- **The block and the state before it determine the query's input.** -/
theorem blockInput_blockBytes {s x : KeccakState} (hc : cap8 s = cap8 x) :
    blockInput s (blockBytes s x) = x := by
  apply Vector.ext
  intro i hi
  rw [← LeanVM.Rpm.lane_eq_getElem _ _ hi, ← LeanVM.Rpm.lane_eq_getElem _ _ hi]
  by_cases h17 : i < 17
  · rw [blockInput, lane_ofFn _ _ hi]
    simp only [h17, ↓reduceIte]
    have hw := lanes_flatMap_wordBytes [] ((List.range 17).map fun i ↦
      Keccak.lane s i ^^^ Keccak.lane x i)
    rw [List.append_nil, List.length_map, List.length_range, List.flatMap_map] at hw
    have hi' := congrArg (fun l : List UInt64 ↦ l[i]?) hw
    simp only [List.getElem?_map, List.getElem?_range h17, Option.map_some] at hi'
    have hl : littleEndianLane (blockBytes s x) i = Keccak.lane s i ^^^ Keccak.lane x i := by
      simpa [blockBytes] using hi'
    rw [hl, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
  · rw [lane_blockInput_ge (by omega) hi]
    exact lane_eq_of_cap8_eq hc i (by omega)

/-- **A transcript that answers each forward query alike.** -/
def FwdFunctional (T : PermutationTranscript) : Prop :=
  ∀ x y y', (.forward x, y) ∈ T → (.forward x, y') ∈ T → y = y'

/-- **The bytes of a chain determine its last answer**, for chains of a transcript that answers
each forward query alike. -/
theorem chainEnd_unique {T : PermutationTranscript} (hT : FwdFunctional T) :
    ∀ (c : PermutationTranscript), c.Sublist T → ∀ (c' : PermutationTranscript), c'.Sublist T →
      ∀ {p p'}, chainEnd c = some p → chainEnd c' = some p' → p.2 = p'.2 → p.1 = p'.1 := by
  intro c
  induction c using List.reverseRecOn with
  | nil =>
    intro _ c' hc' p p' hp hp' hb
    rw [chainEnd_nil] at hp
    cases hp
    have hl := length_chainEnd c' hp'
    have h0 : 136 * c'.length = 0 := by rw [← hl, ← hb]; rfl
    have : c' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [chainEnd_nil] at hp'
    cases hp'
    rfl
  | append_singleton c e ih =>
    intro hc c' hc' p p' hp hp' hb
    rw [chainEnd_append] at hp
    obtain ⟨q, x, hq, he, hcap, rfl⟩ := chainStep_eq_some hp
    have hlc := length_chainEnd c' hp'
    have hlen : c'.length = c.length + 1 := by
      have h1 := length_chainEnd (c ++ [e]) (by rw [chainEnd_append]; exact hp)
      rw [hb] at h1
      simp only [List.length_append, List.length_singleton] at h1
      omega
    obtain ⟨d', e', rfl⟩ : ∃ d' e', c' = d' ++ [e'] := by
      rcases List.eq_nil_or_concat c' with h | ⟨d', e', h⟩
      · subst h; simp at hlen
      · exact ⟨d', e', by rw [h, List.concat_eq_append]⟩
    rw [chainEnd_append] at hp'
    obtain ⟨q', x', hq', he', hcap', rfl⟩ := chainStep_eq_some hp'
    simp only at hb
    have hlq : q.2.length = q'.2.length := by
      rw [length_chainEnd c hq, length_chainEnd d' hq']
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    obtain ⟨hb₁, hb₂⟩ := List.append_inj hb hlq
    have hs := ih ((List.sublist_append_left _ _).trans hc) d'
      ((List.sublist_append_left _ _).trans hc') hq hq' hb₁
    have hx : x = x' := by
      rw [← blockInput_blockBytes hcap, ← blockInput_blockBytes hcap', ← hs, hb₂, hs]
    rcases e with ⟨_, y⟩
    rcases e' with ⟨_, y'⟩
    simp only at he he' ⊢
    subst he he' hx
    exact hT x y y' (hc.subset (List.mem_append_right _ (List.mem_singleton_self _)))
      (hc'.subset (List.mem_append_right _ (List.mem_singleton_self _)))

/-- **A message's chains have one answer.** -/
theorem chainEvaluations_unique {T : PermutationTranscript} (hT : FwdFunctional T) {m : Bytes}
    {d d' : Digest} (h : (m, d) ∈ chainEvaluations T) (h' : (m, d') ∈ chainEvaluations T) :
    d = d' := by
  simp only [chainEvaluations, List.mem_filterMap, List.mem_sublists] at h h'
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  rcases he : chainEnd c with _ | q
  · rw [he] at h; cases h
  rcases he' : chainEnd c' with _ | q'
  · rw [he'] at h'; cases h'
  rw [he, Option.bind_some, Option.map_eq_some_iff] at h
  rw [he', Option.bind_some, Option.map_eq_some_iff] at h'
  obtain ⟨m₁, hm₁, hm₁'⟩ := h
  obtain ⟨m₂, hm₂, hm₂'⟩ := h'
  simp only [Prod.mk.injEq] at hm₁' hm₂'
  have hb : q.2 = q'.2 := by
    rw [← padded_of_unpadded hm₁, ← padded_of_unpadded hm₂, hm₁'.1, hm₂'.1]
  have hs := chainEnd_unique hT c hc c' hc' he he' hb
  rw [← hm₁'.2, ← hm₂'.2, hs]

/-- Two lists with the same members, whose keys have one value, have the same lookups. -/
theorem lookupEvaluation_eq_of_mem_iff {A B : List (Bytes × Digest)} (hAB : ∀ p, p ∈ A ↔ p ∈ B)
    (hu : ∀ m d d', (m, d) ∈ A → (m, d') ∈ A → d = d') :
    lookupEvaluation A = lookupEvaluation B := by
  funext m
  simp only [lookupEvaluation]
  rcases hA : A.find? (·.1 = m) with _ | ⟨m₁, d⟩
  · rcases hB : B.find? (·.1 = m) with _ | ⟨m₂, d'⟩
    · rw [hA, hB]
    · have hm := List.find?_some hB
      simp only [decide_eq_true_eq] at hm
      subst hm
      have := List.find?_eq_none.mp hA _ ((hAB _).mpr (List.mem_of_find?_eq_some hB))
      simp at this
  · have hm := List.find?_some hA
    simp only [decide_eq_true_eq] at hm
    subst hm
    have hmem := (hAB _).mp (List.mem_of_find?_eq_some hA)
    obtain ⟨⟨m₂, d'⟩, hB⟩ : ∃ p, B.find? (·.1 = m₁) = some p :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, hmem, by simp⟩)
    have hm := List.find?_some hB
    simp only [decide_eq_true_eq] at hm
    subst hm
    rw [hA, hB]
    simp only [Option.map_some]
    exact congrArg some (hu _ _ _ (List.mem_of_find?_eq_some hA)
      ((hAB _).mpr (List.mem_of_find?_eq_some hB)))

/-- **Under the invariant the two readings agree**: the same members under every seed and the same
answers. -/
theorem readings_agree {T : PermutationTranscript} (hI : ChainInv (replayOfT T))
    (hc : ∀ x y, (.forward x, y) ∈ T → (x, y) ∈ (replayOfT T).edges) (hT : FwdFunctional T) :
    (∀ seed x, x ∈ chainList seed T ↔ x ∈ queriedList seed T) ∧
      lookupEvaluation (chainEvaluations T) = lookupEvaluation (keccakEvaluationsOfTranscript T) := by
  have hiff := mem_chainEvaluations_iff hI hc
  refine ⟨fun seed x ↦ ?_, lookupEvaluation_eq_of_mem_iff hiff
    fun m d d' h h' ↦ chainEvaluations_unique hT h h'⟩
  rw [mem_chainList, mem_queriedList]
  simp only [transcriptInputs, List.mem_map]
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, (hiff p).mp hp, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨p, (hiff p).mpr hp, h⟩⟩

end Recursion.Salted

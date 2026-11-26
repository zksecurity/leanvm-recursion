/-
  Recursion.Split.NoFail

  Off the flags, the derived log has no failure of leanVM's random-oracle theorem.
-/

import Recursion.Split.Listing

/-!
# The derived log does not fail

leanVM's failure (`Fail`) of a log is an answer that repeats or predicts a value the log refers to.
The derived log of a split log (`derivedLog`) has its entries at the completions of forward edges,
whose answers are new forward `V` answers. A failing permutation entry has a capacity that the flags
compare (`not_badF`). A failing hash entry is a digest that the flags compare: an earlier digest,
or a pointer stored at the issue of a forward `U` query (`not_badH`). The pointer is the same as
the one the failure reads: the replay's path that a block continues is the one at its issue
(`findPath_issue`), and so is the permutation before a straddled root (`predIn_issue`). Hence
`noFail_derivedLog`.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm LeanVM.Protocol.EndToEnd.Sound

attribute [local irreducible] instFintypeDigest instFintypeKState

variable {named : Bytes → Bytes}

/-! ## Basic facts -/

theorem flags_take {ℓ : SplitLog} (hf : ¬ Flags named ℓ) (n : ℕ) : ¬ Flags named (ℓ.take n) := by
  rintro ⟨j, hj, hb⟩
  simp only [List.length_take] at hj
  apply hf
  refine ⟨j, by omega, ?_⟩
  rwa [List.take_take, min_eq_left (by omega), List.getElem_take] at hb

open Classical in
theorem chunkDigest_eq {u : Digest} {b : Bytes} (h : digestBytes u = b) : chunkDigest b = some u := by
  have hex : ∃ u', digestBytes u' = b := ⟨u, h⟩
  simp only [chunkDigest, hex, ↓reduceDIte, Option.some.injEq]
  exact digestBytes_injective (hex.choose_spec.trans h.symm)

theorem cap8_of_capOf {a b : KeccakState} (h : capOf a = capOf b) : cap8 a = cap8 b := by
  simp only [cap8]
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_drop, Vector.getElem_toList]
  have hn : n < 8 := by simp at h1; omega
  have := congrFun h ⟨n + 1, by omega⟩
  simp only [capOf] at this
  rw [← lane_eq_getElem _ _ (by omega), ← lane_eq_getElem _ _ (by omega)]
  rw [show 17 + n = 16 + (n + 1) by omega]
  exact this

theorem cap8_of_capOf_zero {a : KeccakState} (h : capOf a = 0) : cap8 a = zero8 := by
  have : cap8 a = cap8 (Vector.replicate 25 0) :=
    cap8_of_capOf (by rw [h]; funext i; simp [capOf, Keccak.lane, Array.getD])
  rw [this]; rfl

theorem rightOf_derivedLog_indep {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ)
    (rd rd' : Reading) : rightOf (derivedLog rd ℓ) = rightOf (derivedLog rd' ℓ) := by
  induction ℓ using List.reverseRecOn with
  | nil => rfl
  | append_singleton ℓ e ih =>
    rw [rightOf_derivedLog_append hc, rightOf_derivedLog_append hc, ih hc.of_append_left]

/-! ## The issue of a forward edge -/

/-- **The issue of a forward edge**: its first `U` learning is a forward query before its
completion. -/
theorem fwdEdge_issue {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) {x : KeccakState}
    (h : FwdEdge T ℓ x) : ∃ (i k : ℕ) (hik : i < k) (hk : k < ℓ.length),
      ℓ[i] = (.fwd .u x, T.1 x) ∧ x ∉ uDom (ℓ.take i) ∧
      ℓ[k] = (.fwd .v (T.1 x), T.perm x) ∧ T.1 x ∉ vDom (ℓ.take k) := by
  obtain ⟨k, hk, hek, hf⟩ := h.entry hc
  obtain ⟨m, hm, h1, -, i, a, hi, hni⟩ := hf
  rw [hek] at hm
  have hmx : m = T.1 x := (HalfQuery.fwd.inj hm).2.symm
  subst hmx
  rw [Equiv.symm_apply_apply] at hi hni
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hi
  simp only [List.length_take] at hlt
  have hik : i < k := by omega
  rw [List.getElem_take] at he
  rw [List.take_take, min_eq_left hik.le] at hni
  have ha := hc _ (List.getElem_mem (lt_trans hik hk))
  rw [he] at ha
  simp only [PermutationPair.ans] at ha
  refine ⟨i, k, hik, hk, by rw [he, ha], hni, hek, h1⟩

theorem ptrs_sub_allPtrs {ℓ : SplitLog} {i n : ℕ} (hin : i < n) (hn : n ≤ ℓ.length)
    {x a : KeccakState} (he : ℓ[i]'(by omega) = (.fwd .u x, a)) :
    ∀ p ∈ ptrs named (ℓ.take i) x, p ∈ allPtrs named (ℓ.take n) := by
  intro p hp
  simp only [allPtrs, List.mem_flatMap, List.mem_range, List.length_take]
  refine ⟨i, by omega, ?_⟩
  simp only [ptrsAt]
  rw [List.getElem?_take_of_lt hin, List.getElem?_eq_getElem (by omega), he]
  simpa [List.take_take, min_eq_left hin.le] using hp

theorem allPtrs_mono {ℓ : SplitLog} {n n' : ℕ} (h : n ≤ n') (hn' : n' ≤ ℓ.length) :
    ∀ p ∈ allPtrs named (ℓ.take n), p ∈ allPtrs named (ℓ.take n') := by
  intro p hp
  simp only [allPtrs, List.mem_flatMap, List.mem_range, List.length_take] at hp ⊢
  obtain ⟨i, hi, hp⟩ := hp
  refine ⟨i, by omega, ?_⟩
  simp only [ptrsAt] at hp ⊢
  rw [List.getElem?_take_of_lt (by omega)] at hp ⊢
  simp only [List.take_take, min_eq_left (show i ≤ n by omega),
    min_eq_left (show i ≤ n' by omega)] at hp ⊢
  exact hp

/-! ## Pointers at the issue -/

/-- The query whose step adds a new path: a new forward `V` query answered by the path's end. -/
theorem newPath_query {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) {j : ℕ}
    (hj : j < ℓ.length) {q : KeccakState × Bytes}
    (hn : newPath (replayAt ℓ j) (replayAt ℓ (j + 1)) = some q) :
    ∃ m, ℓ[j] = (.fwd .v m, q.1) ∧ m ∉ vDom (ℓ.take j) := by
  obtain ⟨x, hed, -, -, -, rfl⟩ := newPath_fwd hc hj hn
  obtain ⟨⟨m, hm, h1, -⟩, -, hm'⟩ := fwdStep_of_edgeSem hed
  have hmx : m = T.1 x := by rw [hm] at hm'; exact (HalfQuery.fwd.inj hm').2
  have ha := hc _ (List.getElem_mem hj)
  refine ⟨m, ?_, h1⟩
  rw [Prod.ext_iff]
  refine ⟨hm, ?_⟩
  rw [ha, hm]
  simp [PermutationPair.ans, PermutationPair.perm, hmx]

/-- **The path a block continues is the one at its issue.** -/
theorem findPath_issue {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ)
    (hf : ¬ Flags named ℓ)
    {i k : ℕ} (hik : i < k) (hk : k < ℓ.length) {x : KeccakState}
    (hiu : (uEdge (ℓ[i]'(by omega))).map Prod.fst = some x) {p₀ : KeccakState × Bytes}
    (hfind : findPath (replayAt ℓ k) x = some p₀) : findPath (replayAt ℓ i) x = some p₀ := by
  have hmem := List.mem_of_find?_eq_some hfind
  have hcap : cap8 p₀.1 = cap8 x := by simpa [cap8] using List.find?_some hfind
  rcases mem_replayAt hc k hmem with h0 | ⟨k0, hk0, hl0, hn0⟩
  · rw [h0] at hcap ⊢
    exact findPath_eq hc hf (replayInv_at hc i).init_mem hcap
  · obtain ⟨m, he, hnew⟩ := newPath_query hc hl0 hn0
    have hord := completion_lt_firstU hf hl0 (by omega) he hnew hiu hcap.symm
    exact findPath_eq hc hf ((replayAt_suffix ℓ (by omega : k0 + 1 ≤ i)).subset (newPath_mem hn0))
      hcap

/-- **The chunks of the input a message names are pointers at the issue of its last block.** -/
theorem chunkPtrs_issue {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ)
    (hf : ¬ Flags named ℓ)
    {i k : ℕ} (hik : i < k) (hk : k < ℓ.length) {x : KeccakState}
    (hiu : (uEdge (ℓ[i]'(by omega))).map Prod.fst = some x)
    (hed : edgeSem T (ℓ.take k) ℓ[k] = some (.forward x, T.perm x)) {s' : KeccakState}
    {bs' m : Bytes} (hn : newPath (replayAt ℓ k) (replayAt ℓ (k + 1)) = some (s', bs'))
    (hm : keccakUnpadded bs' = some m) :
    chunkPtrs named (replayAt ℓ i) x =
      [chunkAt 0 (named m), chunkAt 32 (named m)].filterMap chunkDigest := by
  obtain ⟨x', hed', s, bs, hfind, hp⟩ := newPath_fwd hc hk hn
  rw [hed] at hed'
  have hxx := Option.some.inj hed'
  simp only [Prod.mk.injEq, Common.PermutationQuery.forward.injEq] at hxx
  obtain ⟨rfl, -⟩ := hxx
  simp only [Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  have hfi := findPath_issue hc hf hik hk hiu hfind
  unfold chunkPtrs
  rw [show (replayAt ℓ i).spongePaths.find? (fun p ↦ p.1.toList.drop 17 = x.toList.drop 17) =
    findPath (replayAt ℓ i) x from rfl, hfi]
  simp only [hm]

theorem find?_append_of_mem_left {α : Type} (p : α → Bool) (A C : List α)
    (h : ∀ e ∈ A ++ C, p e = true → e ∈ A) : (A ++ C).find? p = A.find? p := by
  rw [List.find?_append]
  rcases hA : A.find? p with _ | a
  · rcases hC : C.find? p with _ | c
    · rfl
    · exfalso
      have hcA := h c (List.mem_append_right _ (List.mem_of_find?_eq_some hC)) (List.find?_some hC)
      rw [List.find?_eq_none] at hA
      exact hA c hcA (List.find?_some hC)
  · rfl

/-- **The permutation before an input is the one at its issue**: off the flags no forward edge
completed after the issue of `t` has an output with the capacity of `t`. -/
theorem predIn_issue {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ)
    (hf : ¬ Flags named ℓ)
    {i n : ℕ} (hin : i < n) (hn : n ≤ ℓ.length) {t : KeccakState}
    (hiu : (uEdge (ℓ[i]'(by omega))).map Prod.fst = some t) {L : Log}
    (hA : rightOf (derivedLog Reading.empty (ℓ.take i)) <+: rightOf L)
    (hB : rightOf L <+: rightOf (derivedLog Reading.empty (ℓ.take n))) :
    predIn L t = predIn (dstates Reading.empty (ℓ.take i)).log t := by
  unfold predIn
  obtain ⟨C, hC⟩ := hA
  rw [← hC]
  congr 1
  refine find?_append_of_mem_left _ _ _ fun e he hq ↦ ?_
  have heB : e ∈ rightOf (derivedLog Reading.empty (ℓ.take n)) := hB.subset (hC ▸ he)
  obtain ⟨t', v'⟩ := e
  obtain ⟨hfe, rfl⟩ := (mem_rightOf_derivedLog (hc.take n) Reading.empty).mp heB
  simp only [decide_eq_true_eq] at hq
  obtain ⟨i', k', hik', hk', hei', hni', hek', hnk'⟩ := fwdEdge_issue (hc.take n) hfe
  simp only [List.length_take] at hk'
  rw [List.getElem_take] at hek'
  rw [List.take_take, min_eq_left (by omega)] at hnk'
  have hlt : k' < i := completion_lt_firstU hf (by omega) (by omega) hek' hnk' hiu
    (cap8_of_capOf hq).symm
  have hei'' : ℓ[i'] = (.fwd .u t', T.1 t') := by rw [List.getElem_take] at hei'; exact hei'
  rw [List.take_take, min_eq_left (by omega)] at hni'
  have hU : UFwd (ℓ.take k') t' := ⟨i', T.1 t', by
    rw [List.getElem?_take_of_lt hik', List.getElem?_eq_getElem (by omega), hei''],
    by rw [List.take_take, min_eq_left hik'.le]; exact hni'⟩
  refine (mem_rightOf_derivedLog (hc.take i) Reading.empty).mpr
    ⟨⟨k', by simp; omega, ?_, ?_⟩, rfl⟩
  · rw [List.take_take, min_eq_left hlt.le, List.getElem_take, hek']
    exact ⟨T.1 t', rfl, hnk', by rw [Equiv.symm_apply_apply]; exact uDom_mem_of_ufwd hU,
      by rw [Equiv.symm_apply_apply]; exact hU⟩
  · rw [List.getElem_take, hek']

/-! ## No failing entry -/

theorem mem_fwdVOuts_of_mem {ℓ : SplitLog} {m y : KeccakState} (h : (.fwd .v m, y) ∈ ℓ) :
    y ∈ fwdVOuts ℓ := by
  simp only [fwdVOuts, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

/-- The facts at a forward completion: its query, its issue, and the flag that does not fire. -/
structure AtCompletion (named : Bytes → Bytes) (T : PermutationPair) (L : SplitLog) (k : ℕ)
    (x : KeccakState) : Prop where
  hk : k < L.length
  query : L[k] = (.fwd .v (T.1 x), T.perm x)
  new : T.1 x ∉ vDom (L.take k)
  issue : ∃ (i : ℕ) (hik : i < k), L[i]'(by omega) = (.fwd .u x, T.1 x)
  noflag : ¬ (cap8 (T.perm x) ∈ capSet (L.take k) (.fwd .v (T.1 x)) ∨
    laneDigest (T.perm x) ∈ digSet named (L.take k) (.fwd .v (T.1 x)))

theorem atCompletion {T : PermutationPair} {L : SplitLog} (hc : Consistent T L)
    (hf : ¬ Flags named L)
    {k : ℕ} (hk : k < L.length) {x : KeccakState}
    (hed : edgeSem T (L.take k) L[k] = some (.forward x, T.perm x)) :
    AtCompletion named T L k x := by
  obtain ⟨⟨m, hm, hnew, -, hU⟩, -, hm'⟩ := fwdStep_of_edgeSem hed
  rw [hm] at hm'
  have hmx : m = T.1 x := (HalfQuery.fwd.inj hm').2
  subst hmx
  have ha := hc _ (List.getElem_mem hk)
  have hq : L[k] = (.fwd .v (T.1 x), T.perm x) := by
    rw [Prod.ext_iff]; refine ⟨hm, ?_⟩; rw [ha, hm]
    simp [PermutationPair.ans, PermutationPair.perm]
  rw [Equiv.symm_apply_apply] at hU
  obtain ⟨i, a, hi, -⟩ := hU
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hi
  simp only [List.length_take] at hlt
  rw [List.getElem_take] at he
  have hai := hc _ (List.getElem_mem (show i < L.length by omega))
  rw [he] at hai
  simp only [PermutationPair.ans] at hai
  refine ⟨hk, hq, hnew, ⟨i, by omega, by rw [he, hai]⟩, fun h ↦ ?_⟩
  have hb := not_badStep hf hk
  rw [hq] at hb
  exact hb ⟨hnew, Or.inr h⟩

theorem issue_of_fwdEdge_take {T : PermutationPair} {L : SplitLog} (hc : Consistent T L) {k : ℕ}
    (hk : k ≤ L.length) {t : KeccakState} (h : FwdEdge T (L.take k) t) :
    ∃ (i : ℕ) (hik : i < k), L[i]'(by omega) = (.fwd .u t, T.1 t) := by
  obtain ⟨i, k', hik', hk', hei, -, -, -⟩ := fwdEdge_issue (hc.take k) h
  simp only [List.length_take] at hk'
  rw [List.getElem_take] at hei
  exact ⟨i, by omega, hei⟩

/-- **No failing permutation entry.** -/
theorem not_badF {T : PermutationPair} {L : SplitLog} (hc : Consistent T L) {k : ℕ}
    {x : KeccakState}
    (hA : AtCompletion named T L k x) (rd : Reading) :
    ¬ BadF (derivedLog rd (L.take k)) x (T.perm x) := by
  intro hbad
  apply hA.noflag
  left
  simp only [capSet, List.mem_cons, List.mem_append, List.mem_map]
  rcases hbad with ⟨v, hv, hcv⟩ | ⟨y', hy', hcy⟩ | h0
  · simp only [fOuts, List.mem_map] at hv
    obtain ⟨⟨t', v'⟩, hmem, rfl⟩ := hv
    obtain ⟨hfe, rfl⟩ := (mem_rightOf_derivedLog (hc.take k) rd).mp hmem
    obtain ⟨j, hj, hej, -⟩ := hfe.entry (hc.take k)
    exact Or.inr (Or.inr ⟨_, mem_fwdVOuts_of_mem (hej ▸ List.getElem_mem hj),
      cap8_of_capOf hcv⟩)
  · right; left
    rcases List.mem_cons.mp hy' with rfl | hy'
    · obtain ⟨i, hik, hei⟩ := hA.issue
      exact ⟨y', mem_uDom_take_of_lt hik (lt_trans hik hA.hk) (by rw [hei]; rfl),
        cap8_of_capOf hcy⟩
    · simp only [fIns, List.mem_map] at hy'
      obtain ⟨⟨t', v'⟩, hmem, rfl⟩ := hy'
      obtain ⟨hfe, -⟩ := (mem_rightOf_derivedLog (hc.take k) rd).mp hmem
      obtain ⟨i, hik, hei⟩ := issue_of_fwdEdge_take hc hA.hk.le hfe
      exact ⟨t', mem_uDom_take_of_lt hik (lt_trans hik hA.hk) (by rw [hei]; rfl),
        cap8_of_capOf hcy⟩
  · exact Or.inl (cap8_of_capOf_zero h0)

theorem replayAt_take {ℓ : SplitLog} {k j : ℕ} (h : j ≤ k) : replayAt (ℓ.take k) j = replayAt ℓ j := by
  rw [replayAt, replayAt, List.take_take, min_eq_left h]

theorem rightOf_prefix {ℓ ℓ' : Log} (h : ℓ <+: ℓ') : rightOf ℓ <+: rightOf ℓ' := by
  obtain ⟨t, rfl⟩ := h
  rw [rightOf_append]; exact List.prefix_append _ _

/-- A hash entry of the derived log before a completion: its path's message and the issue of its
last block, whose pointers hold the chunks of the input it is recorded at. -/
theorem hEntry_chunks {T : PermutationPair} {L : SplitLog} {rd : Reading} (hc : Consistent T L)
    (hf : ¬ Flags rd.named L) {k : ℕ} (hk : k ≤ L.length) {x : Bytes} {u : Digest}
    (h : (x, u) ∈ leftOf (derivedLog rd (L.take k))) :
    (∃ y ∈ fwdVOuts (L.take k), u = laneDigest y) ∧
      ∀ c w, chunkDigest c = some w → c = chunkAt 0 x ∨ c = chunkAt 32 x →
        w ∈ allPtrs rd.named (L.take k) := by
  obtain ⟨j, hj, s'', bs'', hn, m, hu, hrd, hus⟩ := (mem_leftOf_derivedLog (hc.take k) rd).mp h
  simp only [List.length_take] at hj
  refine ⟨?_, ?_⟩
  · obtain ⟨m', he, -⟩ := newPath_query (hc.take k) (by simp; omega) hn
    exact ⟨s'', mem_fwdVOuts_of_mem (he ▸ List.getElem_mem (by simp; omega)), hus⟩
  · intro c w hcd hcm
    rw [replayAt_take (by omega), replayAt_take (by omega)] at hn
    obtain ⟨x'', hed'', -⟩ := newPath_fwd hc (by omega) hn
    have hA'' := atCompletion hc hf (by omega) hed''
    obtain ⟨i'', hi'', hei''⟩ := hA''.issue
    have hcp := chunkPtrs_issue hc hf hi'' (by omega) (by rw [hei'']; rfl) hed'' hn hu
    rw [rd.named_of_read _ _ _ hrd] at hcp
    have : w ∈ ptrs rd.named (L.take i'') x'' := by
      apply List.mem_append_left
      show w ∈ chunkPtrs rd.named (replayAt L i'') x''
      rw [hcp]
      simp only [List.mem_filterMap, List.mem_cons, List.mem_nil_iff, or_false]
      exact ⟨c, hcm, hcd⟩
    exact allPtrs_mono (by omega : j ≤ k) hk _ (ptrs_sub_allPtrs hi'' (by omega) hei'' _ this)

/-- **No failing hash entry.** -/
theorem not_badH {X : Type} (σ : Seeds X) (hoffs : σ.offs = []) {T : PermutationPair} {L : SplitLog}
    {rd : Reading} (hc : Consistent T L) (hf : ¬ Flags rd.named L) {k : ℕ}
    {x : KeccakState} (hA : AtCompletion rd.named T L k x)
    (hed : edgeSem T (L.take k) (L[k]'hA.hk) = some (.forward x, T.perm x))
    {s' : KeccakState} {bs' m' : Bytes} {x' : Bytes}
    (hn : newPath (replayAt L k) (replayAt L (k + 1)) = some (s', bs'))
    (hm : keccakUnpadded bs' = some m') (hrd : rd.read k m' = some x') :
    ¬ BadH σ (derivedLog rd (L.take k) ++ [.inr (x, T.perm x)]) x' (laneDigest s') := by
  obtain ⟨x₁, hed₁, s₀, bs₀, _, hp⟩ := newPath_fwd hc hA.hk hn
  rw [hed] at hed₁
  have hx₁ := Option.some.inj hed₁
  simp only [Prod.mk.injEq, Common.PermutationQuery.forward.injEq] at hx₁
  obtain ⟨rfl, -⟩ := hx₁
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, -⟩ := hp
  obtain ⟨i, hik, hei⟩ := hA.issue
  have hptr : ∀ {t : KeccakState} {it : ℕ} (hit : it < k), L[it]'(by have := hA.hk; omega) =
      (.fwd .u t, T.1 t) → ∀ p ∈ ptrs rd.named (L.take it) t, p ∈ allPtrs rd.named (L.take k) :=
    fun hit he ↦ ptrs_sub_allPtrs hit hA.hk.le he
  have hnm := rd.named_of_read _ _ _ hrd
  intro hbad
  apply hA.noflag
  right
  simp only [digSet, List.mem_cons, List.mem_append, List.mem_map]
  right
  rcases hbad with hout | ⟨y, hy, o, ho, hch⟩ | ⟨t, ht, hroot⟩
  · -- an earlier digest
    simp only [hOuts, leftOf_append, List.map_append, List.mem_append, List.mem_map] at hout
    rcases hout with ⟨⟨m'', u''⟩, hmem, hu''⟩ | ⟨e, he, -⟩
    · simp only at hu''
      subst hu''
      obtain ⟨⟨y'', hy'', hu'⟩, -⟩ := hEntry_chunks hc hf hA.hk.le hmem
      exact Or.inr ⟨y'', hy'', hu'.symm⟩
    · simp [leftOf] at he
  · -- a chunk of the message or of an earlier one
    left
    rw [hoffs] at ho
    have hcd : chunkDigest (chunkAt o y) = some (laneDigest (T.perm x)) := chunkDigest_eq hch.symm
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases List.mem_cons.mp hy with rfl | hy
    · have hcp := chunkPtrs_issue hc hf hik hA.hk (by rw [hei]; rfl) hed hn hm
      rw [hnm] at hcp
      refine hptr hik hei _ (List.mem_append_left _ ?_)
      show _ ∈ chunkPtrs rd.named (replayAt L i) x
      rw [hcp]
      simp only [List.mem_filterMap, List.mem_cons, List.mem_nil_iff, or_false]
      exact ⟨chunkAt o y, by rcases ho with rfl | rfl <;> simp, hcd⟩
    · simp only [hIns, leftOf_append, List.map_append, List.mem_append, List.mem_map] at hy
      rcases hy with ⟨⟨m'', u''⟩, hmem, rfl⟩ | ⟨e, he, -⟩
      · exact (hEntry_chunks hc hf hA.hk.le hmem).2 _ _ hcd (by rcases ho with rfl | rfl <;> simp)
      · simp [leftOf] at he
  · -- a root or the IV an input carries
    left
    have hiss : ∃ (it : ℕ) (hit : it < k), L[it]'(by have := hA.hk; omega) = (.fwd .u t, T.1 t) := by
      simp only [fIns, rightOf_append, List.map_append, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨⟨t', v'⟩, hmem, rfl⟩ | ⟨e, he, rfl⟩
      · obtain ⟨hfe, -⟩ := (mem_rightOf_derivedLog (hc.take k) rd).mp hmem
        exact issue_of_fwdEdge_take hc hA.hk.le hfe
      · simp [rightOf] at he
        subst he
        exact ⟨i, hik, hei⟩
    obtain ⟨it, hit, heit⟩ := hiss
    refine hptr hit heit _ (List.mem_append_right _ ?_)
    rcases hroot with ⟨⟨i', hi', hpr⟩ | hst⟩ | hld
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filterMap.mpr
        ⟨i', List.mem_range.mpr hi', hpr⟩))
    · refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      have hpi := predIn_issue hc hf (i := it) (n := k + 1) (by omega) (by have := hA.hk; omega)
        (t := t) (by rw [heit]; rfl) (L := derivedLog rd (L.take k) ++ [.inr (x, T.perm x)])
        ?_ ?_
      · unfold straddleRoot at hst ⊢
        rw [hpi] at hst
        simp only [Option.mem_toList]
        exact hst
      · rw [rightOf_append, rightOf_derivedLog_indep (hc.take k) rd Reading.empty]
        exact (rightOf_prefix (derivedLog_prefix Reading.empty
          (List.take_prefix_take_left (by omega)))).trans (List.prefix_append _ _)
      · have hc' : Consistent T (L.take k ++ [L[k]'hA.hk]) := by
          rw [← List.take_succ_eq_append_getElem hA.hk]; exact hc.take _
        rw [List.take_succ_eq_append_getElem hA.hk, rightOf_derivedLog_append hc', rightOf_append,
          rightOf_derivedLog_indep (hc.take k) rd Reading.empty, hed]
        simp only [rightOf, fwdOf, List.filterMap_cons, List.filterMap_nil]
        exact List.prefix_refl _
    · rw [hld]; exact List.mem_cons_self

/-- **Off the flags the derived log has no failure** of leanVM's random-oracle theorem, for seeds
whose hash steps carry no earlier answers. -/
theorem noFail_derivedLog {X : Type} (σ : Seeds X) (hoffs : σ.offs = []) {T : PermutationPair}
    {L : SplitLog} (rd : Reading) (hc : Consistent T L) (hf : ¬ Flags rd.named L) :
    ¬ Fail σ (derivedLog rd L) := by
  suffices h : ∀ n ≤ L.length, ¬ Fail σ (derivedLog rd (L.take n)) by
    have := h L.length le_rfl
    rwa [List.take_length] at this
  intro n
  induction n with
  | zero => intro _; simpa [derivedLog, DState.init] using not_fail_nil σ
  | succ n ih =>
    intro hn
    have hnl : n < L.length := by omega
    have hc' : Consistent T (L.take n ++ [L[n]]) := by
      rw [← List.take_succ_eq_append_getElem hnl]; exact hc.take _
    rw [List.take_succ_eq_append_getElem hnl, derivedLog_append, edge_dstates hc',
      replayAt_eq rd L n, List.length_take, min_eq_left hnl.le]
    have ih' := ih (by omega)
    rcases hed : edgeSem T (L.take n) L[n] with _ | ⟨q, y⟩
    · simpa using ih'
    · rcases q with x | y'
      · have hy : y = T.perm x := by
          have := (edgeSem_pair hc' hed).1
          simpa [edgePair] using this
        subst hy
        have hA := atCompletion hc hf hnl hed
        have hR' : (replayAt L n).step (.forward x, T.perm x) = replayAt L (n + 1) := by
          rw [replayAt_succ hc hnl, hed]
        simp only
        rw [hR', edgeEntries, ← List.singleton_append, ← List.append_assoc]
        have hF : ¬ Fail σ (derivedLog rd (L.take n) ++ [.inr (x, T.perm x)]) := by
          rw [fail_append]
          rintro (h | h)
          · exact ih' h
          · exact not_badF hc hA rd h
        rcases hnp : newPath (replayAt L n) (replayAt L (n + 1)) with _ | ⟨s', bs'⟩
        · simpa using hF
        · simp only
          rcases hun : keccakUnpadded bs' with _ | m'
          · simpa using hF
          · simp only
            rcases hrd : rd.read n m' with _ | x'
            · simpa using hF
            · simp only
              rw [fail_append]
              rintro (h | h)
              · exact hF h
              · exact not_badH σ hoffs hc hf hA hed hnp hun hrd h
      · simpa [edgeEntries] using ih'

end Recursion.Split

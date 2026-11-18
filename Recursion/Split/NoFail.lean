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

/-! ## Basic facts -/

theorem flags_take {ℓ : SplitLog} (hf : ¬ Flags ℓ) (n : ℕ) : ¬ Flags (ℓ.take n) := by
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

theorem rightOf_derivedLog_indep {T : Tables} {ℓ : SplitLog} (hc : Consistent T ℓ)
    (cut cut' : ℕ) (iv iv' : Bytes) :
    rightOf (derivedLog cut iv ℓ) = rightOf (derivedLog cut' iv' ℓ) := by
  induction ℓ using List.reverseRecOn with
  | nil => rfl
  | append_singleton ℓ e ih =>
    rw [rightOf_derivedLog_append hc, rightOf_derivedLog_append hc, ih hc.of_append_left]

/-! ## The issue of a forward edge -/

/-- **The issue of a forward edge**: its first `U` learning is a forward query before its
completion. -/
theorem fwdEdge_issue {T : Tables} {ℓ : SplitLog} (hc : Consistent T ℓ) {x : KeccakState}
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
  simp only [Tables.ans] at ha
  refine ⟨i, k, hik, hk, by rw [he, ha], hni, hek, h1⟩

theorem ptrs_sub_allPtrs {ℓ : SplitLog} {i n : ℕ} (hin : i < n) (hn : n ≤ ℓ.length) {x a : KeccakState}
    (he : ℓ[i]'(by omega) = (.fwd .u x, a)) : ∀ p ∈ ptrs (ℓ.take i) x, p ∈ allPtrs (ℓ.take n) := by
  intro p hp
  simp only [allPtrs, List.mem_flatMap, List.mem_range, List.length_take]
  refine ⟨i, by omega, ?_⟩
  simp only [ptrsAt]
  rw [List.getElem?_take_of_lt hin, List.getElem?_eq_getElem (by omega), he]
  simpa [List.take_take, min_eq_left hin.le] using hp

theorem allPtrs_mono {ℓ : SplitLog} {n n' : ℕ} (h : n ≤ n') (hn' : n' ≤ ℓ.length) :
    ∀ p ∈ allPtrs (ℓ.take n), p ∈ allPtrs (ℓ.take n') := by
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
theorem newPath_query {T : Tables} {ℓ : SplitLog} (hc : Consistent T ℓ) {j : ℕ}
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
  simp [Tables.ans, Tables.perm, hmx]

/-- **The path a block continues is the one at its issue.** -/
theorem findPath_issue {T : Tables} {ℓ : SplitLog} (hc : Consistent T ℓ) (hf : ¬ Flags ℓ)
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

/-- **A message's chunks are pointers at the issue of its last block.** -/
theorem chunkPtrs_issue {T : Tables} {ℓ : SplitLog} (hc : Consistent T ℓ) (hf : ¬ Flags ℓ)
    {i k : ℕ} (hik : i < k) (hk : k < ℓ.length) {x : KeccakState}
    (hiu : (uEdge (ℓ[i]'(by omega))).map Prod.fst = some x)
    (hed : edgeSem T (ℓ.take k) ℓ[k] = some (.forward x, T.perm x)) {s' : KeccakState}
    {bs' m : Bytes} (hn : newPath (replayAt ℓ k) (replayAt ℓ (k + 1)) = some (s', bs'))
    (hm : keccakUnpadded bs' = some m) :
    chunkPtrs (replayAt ℓ i) x = [chunkAt 0 m, chunkAt 32 m].filterMap chunkDigest := by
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
theorem predIn_issue {T : Tables} {ℓ : SplitLog} (hc : Consistent T ℓ) (hf : ¬ Flags ℓ)
    {i n : ℕ} (hin : i < n) (hn : n ≤ ℓ.length) {t : KeccakState}
    (hiu : (uEdge (ℓ[i]'(by omega))).map Prod.fst = some t) {L : Log}
    (hA : rightOf (derivedLog 0 [] (ℓ.take i)) <+: rightOf L)
    (hB : rightOf L <+: rightOf (derivedLog 0 [] (ℓ.take n))) :
    predIn L t = predIn (dstates 0 [] (ℓ.take i)).log t := by
  unfold predIn
  obtain ⟨C, hC⟩ := hA
  rw [← hC]
  congr 1
  refine find?_append_of_mem_left _ _ _ fun e he hq ↦ ?_
  have heB : e ∈ rightOf (derivedLog 0 [] (ℓ.take n)) := hB.subset (hC ▸ he)
  obtain ⟨t', v'⟩ := e
  obtain ⟨hfe, rfl⟩ := (mem_rightOf_derivedLog (hc.take n) 0 []).mp heB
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
  refine (mem_rightOf_derivedLog (hc.take i) 0 []).mpr ⟨⟨k', by simp; omega, ?_, ?_⟩, rfl⟩
  · rw [List.take_take, min_eq_left hlt.le, List.getElem_take, hek']
    exact ⟨T.1 t', rfl, hnk', by rw [Equiv.symm_apply_apply]; exact uDom_mem_of_ufwd hU,
      by rw [Equiv.symm_apply_apply]; exact hU⟩
  · rw [List.getElem_take, hek']

end Recursion.Split

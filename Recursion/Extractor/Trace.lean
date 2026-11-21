/-
  Recursion.Extractor.Trace

  An accepted history cut at the points of its WHIR opening: positions, query nodes, prover moves,
  and the certificate's doom there on every history alike up to the committed words.
-/

module

public import Recursion.Extractor.LevelsTrace
public import Recursion.Extractor.FrontDoom
public import RecursionStatement.Erasure

/-!
# The trace of an accepted run

Let the verifier accept along `H`. Then (`trace_of_accepts`) there is a **trace** of `H`
(`Trace`): the values of its WHIR opening (`openingRun`), the position `a0` after the stack's
root, the position `fr` after the batching challenge, and for every level `k` the positions `b k`
(the end of its fold rounds), `m k` and `oz k` (after the next commitment and after the
out-of-domain point, for a level with a next commitment), `g k` (after the proof of work) and
`e k` (the end of the query group), such that:

* `a0 ≤ fr < b 0` and `b k < m k ≤ oz k < g k < e k < b (k + 1)`, and `e k` is inside `H`;
* the history ends with a prover move at `a0`, `m k` and `g k`, and the program is at a prover move
  at `b k`, `oz k` and `e k`;
* every query node of the program along `H` lies strictly between `g k` and `e k` for a level `k`,
  and opens commitment `k` at that level's query positions; so no column is opened before level
  `0`'s query group;
* at `a0`, the root's postcondition gives doom on every history alike to `H` (leanVM's
  `leanVmSpec_D_commit`);
* for every history `pf'` alike to the front `H.take fr` there is a proposition `Fz` such that on
  every history `H'` alike to `H` with that front, the doom at the level's points is `Fz` and the
  level's conjunction: `AfterFold` at `b k` (one direction), `MidC`, `OodC`, the answer's sum with
  `OodC`, `GlueC` at `m k`, `oz k`, `g k`, `e k`, and at the last level the residual's length with
  `AfterFold` at `g`, `GlueFinC` at `e` (`TraceDoom`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Density
open VerifierProgram

@[expose] public section

/-! ## The ladders' folds -/

theorem ladder_fold_pos_table : ∀ μ < 31, ∀ R < 5,
    ((Whir.ladder μ R).getD []).all (fun lv ↦ decide (1 ≤ lv.fold)) = true := by
  decide +kernel

/-- **Every level of a ladder folds a variable.** -/
theorem one_le_fold {μ R : ℕ} {levels : List Whir.Level} (h : Whir.ladder μ R = some levels) :
    ∀ lv ∈ levels, 1 ≤ lv.fold := by
  have hadm : Whir.Admissible μ R := by
    by_contra hn
    simp [Whir.ladder, hn] at h
  have := ladder_fold_pos_table μ (by have := hadm.2.1; unfold Whir.maxLogStack at this; omega) R
    (by have := hadm.2.2.2; omega)
  rw [h] at this
  simpa using this

/-- The arithmetic of a ladder's first level. -/
theorem ladderArith_head {μ : ℕ} {codes : ℕ → LevelCode} {i pre : ℕ} {level : Whir.Level}
    {rest : List Whir.Level} (h : LadderArith μ codes i pre (level :: rest)) :
    (codes i).κ + pre + level.fold = μ ∧ (codes i).R = level.logInvRate := by
  cases rest with
  | nil => exact ⟨h.1, h.2.1⟩
  | cons _ _ => exact ⟨h.1, h.2.1⟩

/-! ## Histories -/

theorem retSplit_none_of_lt {α : Type} {p : VerifierProgram α} {L y : List Ev} {a : α}
    (hL : p.after L = some (.ret a)) (hy : y <+: L) (hlt : y.length < L.length) :
    p.retSplit y = none := by
  rcases hs : p.retSplit y with _ | ⟨b, A, B⟩
  · rfl
  · obtain ⟨rfl, hA⟩ := retSplit_eq_some_iff.1 hs
    obtain ⟨t, ht⟩ := hy
    obtain ⟨rfl, -⟩ := ret_unique hA hL (t₁ := B ++ t) (t₂ := []) (by simpa using ht)
    simp at hlt

theorem boundary_take {H : List Ev} {n : ℕ} (hn : 0 < n) {e : Ev} (he : H[n - 1]? = some e)
    (hm : (∃ x, e = .read x) ∨ (∃ b, e = .grind b) ∨ ∃ ht wd W, e = .commit ht wd W) :
    Boundary (H.take n) := by
  have hlast : (H.take n).getLast? = some e := by
    rw [List.getLast?_eq_getElem?, List.getElem?_take]
    have hlen : n ≤ H.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at he
      cases he
    rw [List.length_take, min_eq_left hlen]
    simp only [show n - 1 < n by omega, ↓reduceIte]
    exact he
  have hne : H.take n ≠ [] := fun h ↦ by simp [h] at hlast
  unfold Boundary
  split
  · trivial
  · rw [hlast]
    rcases hm with ⟨x, rfl⟩ | ⟨b, rfl⟩ | ⟨ht, wd, W, rfl⟩ <;> trivial

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **The certificate's doom.** -/
abbrev Dm : List Ev → Prop := (leanVmCert prog input).D

/-- At the prefix of length `n` of `H`, the program is at a prover move or the verdict. -/
def MoveAt (H : List Ev) (n : ℕ) : Prop :=
  ∃ p, (programOf prog input).after (H.take n) = some p ∧ Move p

/-- **The doom at the points of the opening's levels** on `H'`, at the positions `T`, with the
front's condition `Fz`. -/
structure TraceDoom (o : OpeningRun) (T : LevelPos) (Fz : Prop) (H' : List Ev) : Prop where
  b : ∀ k ≤ o.mids.length, ∀ lv, o.levels[k]? = some lv → Dm prog input (H'.take (T.b k)) →
    AfterFold o.layout.stackLog laneBits (Doom.batchedW o.claims o.batching) k (o.code k) lv.fold
      (T.pre k) (levelR o.mids o.last k) (commits (H'.take (T.b k)))
  m : ∀ k (hk : k < o.mids.length) lv nx, o.levels[k]? = some lv → o.levels[k + 1]? = some nx →
    (Dm prog input (H'.take (T.m k)) ↔ Fz ∧ MidC o.layout.stackLog laneBits
      (Doom.batchedW o.claims o.batching) k (o.code k) (o.code (k + 1)) lv.fold nx.fold (T.pre k)
      o.mids[k].1 (commits (H'.take (T.m k))))
  oz : ∀ k (hk : k < o.mids.length) lv nx, o.levels[k]? = some lv → o.levels[k + 1]? = some nx →
    (Dm prog input (H'.take (T.oz k)) ↔ Fz ∧ OodC o.layout.stackLog laneBits
      (Doom.batchedW o.claims o.batching) k (o.code k) (o.code (k + 1)) lv.fold nx.fold (T.pre k)
      o.mids[k].1 o.mids[k].2.z (commits (H'.take (T.oz k))))
  g : ∀ k (hk : k < o.mids.length) lv nx, o.levels[k]? = some lv → o.levels[k + 1]? = some nx →
    (Dm prog input (H'.take (T.g k)) ↔ Fz ∧ QuadOK o.mids[k].2.hy o.mids[k].2.y ∧
      OodC o.layout.stackLog laneBits (Doom.batchedW o.claims o.batching) k (o.code k)
        (o.code (k + 1)) lv.fold nx.fold (T.pre k) o.mids[k].1 o.mids[k].2.z
        (commits (H'.take (T.g k))))
  e : ∀ k (hk : k < o.mids.length) lv nx, o.levels[k]? = some lv → o.levels[k + 1]? = some nx →
    (Dm prog input (H'.take (T.e k)) ↔ Fz ∧ GlueC o.layout.stackLog laneBits
      (Doom.batchedW o.claims o.batching) k (o.code k) (o.code (k + 1)) lv.fold nx.fold (T.pre k)
      o.mids[k].1 o.mids[k].2.z o.mids[k].2.y o.mids[k].2.hy
      (o.mids[k].2.qs, o.mids[k].2.lam, o.mids[k].2.rows) (commits (H'.take (T.e k))))
  finG : ∀ lv, o.levels[o.mids.length]? = some lv →
    (Dm prog input (H'.take (T.g o.mids.length)) ↔ Fz ∧
      o.last.2.residual.length = 2 ^ (o.layout.stackLog - o.last.1.1.folds.length) ∧
      AfterFold o.layout.stackLog laneBits (Doom.batchedW o.claims o.batching) o.mids.length
        (o.code o.mids.length) lv.fold (T.pre o.mids.length) o.last.1
        (commits (H'.take (T.g o.mids.length))))
  finE : ∀ lv, o.levels[o.mids.length]? = some lv →
    (Dm prog input (H'.take (T.e o.mids.length)) ↔ Fz ∧
      GlueFinC o.layout.stackLog laneBits (Doom.batchedW o.claims o.batching) o.mids.length
        (o.code o.mids.length) lv.fold (T.pre o.mids.length) o.last.1 o.last.2.residual
        (o.last.2.qs, o.last.2.lam, o.last.2.rows) (commits (H'.take (T.e o.mids.length))))

/-- **The trace of an accepted history** at the points of its WHIR opening. -/
structure Trace (H : List Ev) where
  /-- The values of the opening. -/
  o : OpeningRun
  ho : openingRun (seededLeanVm prog input) H = some o
  hlen : o.mids.length + 1 = o.levels.length
  hlad : Whir.ladder o.layout.stackLog o.rate = some o.levels
  good : ∃ s, Good prog (o.layout, o.rate) s
  /-- After the stack's root. -/
  a0 : ℕ
  /-- After the batching challenge. -/
  fr : ℕ
  /-- The levels' points. -/
  T : LevelPos
  ordA : 0 < a0 ∧ a0 ≤ fr ∧ fr < T.b 0
  ordB : ∀ k ≤ o.mids.length, T.b k < T.g k ∧ T.g k < T.e k ∧ T.e k < H.length
  ordM : ∀ k < o.mids.length, T.b k < T.m k ∧ T.m k ≤ T.oz k ∧ T.oz k < T.g k
  ordE : ∀ k < o.mids.length, T.e k < T.b (k + 1)
  bndA : Boundary (H.take a0)
  bndM : ∀ k < o.mids.length, Boundary (H.take (T.m k))
  bndG : ∀ k ≤ o.mids.length, Boundary (H.take (T.g k))
  moveB : ∀ k ≤ o.mids.length, MoveAt prog input H (T.b k)
  moveOz : ∀ k < o.mids.length, MoveAt prog input H (T.oz k)
  moveE : ∀ k ≤ o.mids.length, MoveAt prog input H (T.e k)
  query : ∀ n j ps (kk : List (List K) → VerifierProgram Bool),
    (programOf prog input).after (H.take n) = some (.query j ps kk) →
      ∃ k ≤ o.mids.length, j = k ∧ T.g k < n ∧ n < T.e k ∧ ps = levelQs o.mids o.last k
  doomA : ∀ H', SameH H' H → CommitPost prog input (o.layout, o.rate) () (H'.take a0) →
    Dm prog input (H'.take a0)
  doom : ∀ pf', SameH pf' (H.take fr) → ∃ Fz : Prop, ∀ H', SameH H' H → H'.take fr = pf' →
    TraceDoom prog input o T Fz H'
  qsLen : ∀ k ≤ o.mids.length, ∀ lv, o.levels[k]? = some lv →
    (levelQs o.mids o.last k).length ≤ lv.queries
  commitsGE : ∀ k ≤ o.mids.length, commits (H.take (T.e k)) = commits (H.take (T.g k))
  shape0 : ∃ W₀, commits (H.take a0) = [((o.code 0).κ + (o.code 0).R, 2 ^ laneBits, W₀)]

/-! ## Every accepted history has a trace -/

theorem moveAt_of_levels {pf lquad : List Ev} {x : (Layout × ℕ) × List StackClaim × E}
    (hpf : (openingFront (bytecodeWords prog) (publicInputPhase · (publicInputDigest input))).after pf =
      some (.ret x))
    {level : Whir.Level} {rest : List Whir.Level}
    (hc : Whir.ladder x.1.1.stackLog x.1.2 = some (level :: rest)) {quad : List E}
    (hq : (sumcheckRoundPoly 3 (Doom.batchedT x.2.1 x.2.2) none).after lquad = some (.ret quad))
    {y : List Ev} {q : VerifierProgram Unit}
    (hy : (whirLevelsT x.1.1.stackLog level.fold (Doom.batchedW x.2.1 x.2.2) 0 (level :: rest)
      ⟨Doom.batchedT x.2.1 x.2.2, quad, [], []⟩).after y = some q) :
    (programOf prog input).after (pf ++ (lquad ++ y)) = some (q.bind fun _ ↦ .ret true) := by
  rw [programOf, leanVmProgram_eq]
  refine after_bind_of_after _ _ _ ?_
  rw [verifyExecutionClaims_eq_front, after_bind_append _ hpf]
  rw [verifyWhir_eq hc, after_bind_append _ hq]
  exact hy

/-- **An accepted history has a trace.** -/
theorem trace_of_accepts {H : List Ev}
    (hacc : (programOf prog input).after H = some (.ret true)) :
    Nonempty (Trace prog input H) := by
  have hacc' := hacc
  rw [programOf, leanVmProgram_eq] at hacc'
  obtain ⟨_, lv, n, rfl, hv, hn⟩ := after_bind_eq_ret _ _ _ hacc'
  obtain ⟨rfl, -⟩ := ret_after_ret hn
  rw [List.append_nil] at hacc
  rw [List.append_nil]
  have hv' := hv
  rw [verifyExecutionClaims_eq_front] at hv
  obtain ⟨x, pf, lw, rfl, hpf, hw⟩ := after_bind_eq_ret _ _ _ hv
  -- The front: the announced sizes and the stack's root.
  have hx' := hpf
  simp only [openingFront, bind_eq, pure_eq] at hx'
  obtain ⟨a, la, n1, hpf1, hla, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨_, lc, n2, hpf2, hlc, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨_, lb, n3, rfl, -, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨_, lt, n4, rfl, -, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨_, lp, n5, rfl, -, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨_, lk, n6, rfl, -, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨_, lr, n7, rfl, -, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨_, ls, n8, rfl, -, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨-, hxa⟩ := ret_after_ret hx'
  have hax : x.1 = a := by rw [← hxa]
  obtain ⟨s, hg⟩ := good_of_readSizes prog hla
  rw [← hax] at hg hlc hla
  obtain ⟨level₀, rest₀, W₀, hc₀, rfl⟩ := commitStack_after_ret hlc
  -- The opening.
  obtain ⟨-, level, rest, hc, hℓ, hμ, hκ0, hR0, hwm, hA, hε, -⟩ := cert_D_opening prog input hpf
  have hw0 := hw
  rw [verifyWhir_eq hc] at hw
  obtain ⟨quad, lquad, l, rfl, hq, hl⟩ := after_bind_eq_ret _ _ _ hw
  have hl0 := hl
  rw [hℓ] at hl
  obtain ⟨ms, f, Tl, hT⟩ := levelsTrace hwm hμ (Params.deployedCodes x.1.1.stackLog x.1.2) εLean
    (level :: rest) 0 _ l (one_le_fold hc) hl
  set o : OpeningRun := ⟨x.1.1, x.1.2, x.2.1, x.2.2, quad, level :: rest, ms, f⟩ with ho_def
  have ho : openingRun (seededLeanVm prog input) (pf ++ (lquad ++ l)) = some o := by
    simp only [openingRun]
    rw [retSplit_of_after _ _ _ hpf]
    simp only [hc, retSplit_of_after _ _ _ hq, hT.walk, Option.map_some]
    rfl
  set off := pf.length + lquad.length with hoff
  have htake : ∀ y, (pf ++ (lquad ++ l)).take (off + y) = pf ++ (lquad ++ l.take y) := by
    intro y
    rw [hoff, ← List.append_assoc, show pf.length + lquad.length = (pf ++ lquad).length by simp,
      take_append_add, List.append_assoc]
  have hmove : ∀ y q, (whirLevelsT x.1.1.stackLog laneBits (Doom.batchedW x.2.1 x.2.2) 0
      (level :: rest) ⟨Doom.batchedT x.2.1 x.2.2, quad, [], []⟩).after (l.take y) = some q →
      MoveNode q → MoveAt prog input (pf ++ (lquad ++ l)) (off + y) := by
    intro y q hy hqm
    rw [← hℓ] at hy
    exact ⟨_, by rw [htake]; exact moveAt_of_levels prog input hpf hc hq hy, (hqm.bind _).move⟩
  have hlt : ∀ k ≤ ms.length, Tl.e k < l.length := by
    intro k hk
    have h1 := (hT.ordB k hk).2.2.2
    obtain ⟨q, hq', hqm⟩ := hT.moveE k hk
    rcases Nat.lt_or_ge (Tl.e k) l.length with h | h
    · exact h
    · rw [List.take_of_length_le h, hl] at hq'
      cases hq'
      exact absurd hqm id
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, pf = la ++ [Ev.commit (levelShape x.1.1.stackLog level₀
      (2 ^ level₀.fold)).1 (levelShape x.1.1.stackLog level₀ (2 ^ level₀.fold)).2 W₀] ++ t₀ :=
    ⟨lb ++ (lt ++ (lp ++ (lk ++ (lr ++ (ls ++ n8))))), by rw [hpf1, hpf2]; simp⟩
  have hpf_len : (la ++ [Ev.commit (levelShape x.1.1.stackLog level₀ (2 ^ level₀.fold)).1
      (levelShape x.1.1.stackLog level₀ (2 ^ level₀.fold)).2 W₀]).length ≤ pf.length := by
    rw [ht₀]; simp
  have hH : pf ++ (lquad ++ l) = (la ++ [Ev.commit (levelShape x.1.1.stackLog level₀
      (2 ^ level₀.fold)).1 (levelShape x.1.1.stackLog level₀ (2 ^ level₀.fold)).2 W₀]) ++
      (t₀ ++ (lquad ++ l)) := by
    rw [ht₀]; simp
  have hlev : ∀ y, 1 ≤ y → (pf ++ (lquad ++ l))[off + y - 1]? = l[y - 1]? := by
    intro y hy
    rw [show pf ++ (lquad ++ l) = (pf ++ lquad) ++ l by simp,
      show off + y = (pf ++ lquad).length + y by simp [hoff], getElem?_append_add hy]
  have hord := fun k hk ↦ hT.ordB k hk
  refine ⟨{
    o := o
    ho := ho
    hlen := hT.len
    hlad := hc
    good := ⟨s, hg⟩
    a0 := (la ++ [Ev.commit (levelShape x.1.1.stackLog level₀ (2 ^ level₀.fold)).1
      (levelShape x.1.1.stackLog level₀ (2 ^ level₀.fold)).2 W₀]).length
    fr := pf.length
    T := ⟨fun k ↦ off + Tl.b k, fun k ↦ off + Tl.m k, fun k ↦ off + Tl.oz k,
      fun k ↦ off + Tl.g k, fun k ↦ off + Tl.e k, Tl.pre⟩
    ordA := by
      have := (hord 0 (Nat.zero_le _)).1
      exact ⟨by simp, hpf_len, by dsimp only; omega⟩
    ordB := fun k hk ↦ by
      have := hord k hk
      have := hlt k hk
      dsimp only
      simp only [List.length_append]
      omega
    ordM := fun k hk ↦ by have := hT.ordM k hk; dsimp only; omega
    ordE := fun k hk ↦ by have := hT.ordE k hk; dsimp only; omega
    bndA := boundary_take (by simp) (getElem?_of_eq_append hH) (.inr (.inr ⟨_, _, _, rfl⟩))
    bndM := fun k hk ↦ by
      obtain ⟨ht, wd, W, hW⟩ := hT.lastM k hk
      have hm := hT.ordM k hk
      have hb := hord k hk.le
      exact boundary_take (e := .commit ht wd W) (by dsimp only; omega)
        ((hlev _ (by omega)).trans hW) (.inr (.inr ⟨_, _, _, rfl⟩))
    bndG := fun k hk ↦ by
      have hb := hord k hk
      exact boundary_take (e := .grind Whir.queryGrindingBits) (by dsimp only; omega)
        ((hlev _ (by omega)).trans (hT.lastG k hk)) (.inr (.inl ⟨_, rfl⟩))
    moveB := fun k hk ↦ by
      obtain ⟨q, hq', hqm⟩ := hT.moveB k hk
      exact hmove _ q hq' hqm
    moveOz := fun k hk ↦ by
      obtain ⟨q, hq', hqm⟩ := hT.moveOz k hk
      exact hmove _ q hq' hqm
    moveE := fun k hk ↦ by
      obtain ⟨q, hq', hqm⟩ := hT.moveE k hk
      exact hmove _ q hq' hqm
    query := ?query
    doomA := ?doomA
    doom := ?doom
    qsLen := hT.qsLen
    commitsGE := fun k hk ↦ by
      dsimp only
      rw [htake, htake]
      simp only [Compile.commits_append, hT.commitsGE k hk]
    shape0 := ?shape0 }⟩
  case shape0 =>
    rw [hc₀] at hc
    obtain ⟨rfl, rfl⟩ := List.cons.inj (Option.some.inj hc)
    obtain ⟨s', -, -, -, hreads⟩ := readSizes_ret_sizes prog hla
    refine ⟨W₀, ?_⟩
    rw [take_of_eq_append hH rfl, hreads, commits_reads_commit]
    obtain ⟨h1, h2⟩ := ladderArith_head hA
    simp only [levelShape, hℓ] at h1 h2 ⊢
    simp only [OpeningRun.code]
    rw [show o.layout = x.1.1 from rfl, show o.rate = x.1.2 from rfl, hκ0, hR0]
    have : level₀.logInvRate = x.1.2 := by rw [← h2, hR0]
    rw [this]
  case query =>
    intro n j ps kk hn
    have hn' := hn
    rw [programOf, leanVmProgram_eq] at hn'
    rcases query_split hn' with ⟨k', hk'⟩ | ⟨_, y₁, y₂, -, -, hy⟩
    swap
    · rcases y₂ with _ | ⟨e, es⟩
      · simp [VerifierProgram.after] at hy
      · cases e <;> simp [VerifierProgram.after] at hy
    rw [verifyExecutionClaims_eq_front] at hk'
    obtain ⟨x', y₁, y₂, hy12, h1, h2⟩ := query_split_noQuery (noQuery_openingFront _ fun _ ↦ noQuery_publicInputPhase _ _) hk'
    obtain ⟨e1, e2⟩ := ret_unique h1 hpf (t₁ := y₂ ++ (pf ++ (lquad ++ l)).drop n)
      (t₂ := lquad ++ l) (by rw [← List.append_assoc, ← hy12, List.take_append_drop])
    subst y₁ x'
    rw [verifyWhir_eq hc] at h2
    obtain ⟨quad', y₃, y₄, rfl, h3, h4⟩ :=
      query_split_noQuery (noQuery_sumcheckRoundPoly _ _ _) h2
    have hy12' : (pf ++ (lquad ++ l)).take n = pf ++ (y₃ ++ y₄) := hy12
    have hcat : y₃ ++ (y₄ ++ (pf ++ (lquad ++ l)).drop n) = lquad ++ l := by
      have := List.take_append_drop n (pf ++ (lquad ++ l))
      rw [hy12'] at this
      simp only [List.append_assoc] at this
      exact List.append_cancel_left this
    obtain ⟨e3, e4⟩ := ret_unique h3 hq (t₁ := y₄ ++ (pf ++ (lquad ++ l)).drop n) (t₂ := l)
      hcat
    subst y₃ quad'
    rw [hℓ] at h4
    rw [show pf ++ (lquad ++ l) = (pf ++ lquad) ++ l by simp,
      show pf ++ (lquad ++ y₄) = (pf ++ lquad) ++ y₄ by simp] at hy12'
    obtain ⟨rfl, hle⟩ := take_eq_append_inv hy12'
    obtain ⟨k, hk, rfl, h1, h2, rfl⟩ := hT.query _ j ps _ h4
    have hoff' : (pf ++ lquad).length = off := by simp [hoff]
    rw [hoff'] at hle h1 h2
    exact ⟨k, hk, by simp, by dsimp only; omega, by dsimp only; omega, rfl⟩
  case doomA =>
    intro H' hH' hpost
    have hs := hH'.symm.take (la ++ [Ev.commit (levelShape x.1.1.stackLog level₀
      (2 ^ level₀.fold)).1 (levelShape x.1.1.stackLog level₀ (2 ^ level₀.fold)).2 W₀]).length
    rw [take_of_eq_append hH rfl] at hs
    obtain ⟨la', ec', hsplit, hla', hec'⟩ := sameH_append_iff.1 hs
    obtain ⟨e', rfl, he'⟩ := sameH_single hec'
    rw [hsplit] at hpost ⊢
    have hla'' : (readAnnouncedSizes (bytecodeWords prog)).after la' = some (.ret x.1) := by
      rw [← after_sameH hla']; exact hla
    have hce : (commitStack x.1.1.stackLog x.1.2).after [e'] = some (.ret ()) := by
      rw [← after_single_sameEv he']; exact hlc
    show (leanVmCert prog input).D (la' ++ [e'])
    rw [show (leanVmCert prog input).D = (leanVmSpec prog input).D [] from
      Spec.toCert_D (leanVmSpec prog input)]
    exact leanVmSpec_D_commit prog input hla'' hg hce hpost
  case doom =>
    intro pf' hpf'
    rw [take_of_eq_append (b := lquad ++ l) rfl rfl] at hpf'
    have hx2 : (openingFront (bytecodeWords prog) (publicInputPhase · (publicInputDigest input))).after pf' =
        some (.ret x) := by
      rw [after_sameH hpf']; exact hpf
    obtain ⟨Fz, level', rest', hc', hℓ', hμ', hκ₀', hR₀', hw', hA', hε', hD⟩ :=
      cert_D_opening prog input hx2
    have hlr : level' :: rest' = level :: rest := by
      rw [hc] at hc'; exact (Option.some.inj hc').symm
    obtain ⟨e1, e2⟩ := List.cons.inj hlr
    subst level' rest'
    refine ⟨Fz, fun H' hH' hfr ↦ ?_⟩
    have hdrop := hH'.drop pf.length
    rw [List.drop_left' rfl] at hdrop
    obtain ⟨lquad', l', hsplit, hlq', hl'⟩ := sameH_append_iff.1 hdrop.symm
    have hlen1 : pf'.length = pf.length := hpf'.length_eq
    have hH'eq : H' = pf' ++ (lquad' ++ l') := by
      rw [← hsplit, ← hfr, List.take_append_drop]
    subst hH'eq
    have hq' : (sumcheckRoundPoly 3 (Doom.batchedT x.2.1 x.2.2) none).after lquad' =
        some (.ret quad) := by
      rw [← after_sameH hlq']; exact hq
    have hfull : (verifyWhirT x.1.1.stackLog x.1.2 (Doom.batchedT x.2.1 x.2.2)
        (Doom.batchedW x.2.1 x.2.2)).after (lquad' ++ l') = some (.ret ()) := by
      rw [← after_sameH (hlq'.append hl')]; exact hw0
    have hlen2 : lquad'.length = lquad.length := hlq'.length_eq.symm
    have hlen3 : l'.length = l.length := hl'.length_eq.symm
    have htake' : ∀ y, (pf' ++ (lquad' ++ l')).take (off + y) = pf' ++ (lquad' ++ l'.take y) := by
      intro y
      rw [← List.append_assoc, show off + y = (pf' ++ lquad').length + y by
        simp [hoff, hlen1, hlen2], take_append_add, List.append_assoc]
    have hTd := hT.doom 0 hA hε rfl (pf' ++ lquad') l' hl'.symm
    have key : ∀ y, 0 < y → y < l.length →
        (Dm prog input ((pf' ++ (lquad' ++ l')).take (off + y)) ↔ Fz ∧
          (levelsSpec hwm hμ (level :: rest) 0 0 hA (by exact hε)
            ⟨Doom.batchedT x.2.1 x.2.2, quad, [], []⟩).D (pf' ++ lquad') (l'.take y)) := by
      intro y hy hyl
      have hne : l'.take y ≠ [] := take_ne_nil hy (by omega)
      rw [htake']
      exact (hD _ (by simp [hne]) (retSplit_none_of_lt hfull
        ((List.prefix_append_right_inj lquad').2 (List.take_prefix y l')) (by simp; omega))).trans
        (and_congr_right fun _ ↦ whirSpec_D_past hc' hℓ' hμ' hκ₀' hR₀' hw' hA' hε' hq' hne)
    have hpos : ∀ k ≤ ms.length, 0 < Tl.b k ∧ Tl.e k < l.length :=
      fun k hk ↦ ⟨(hord k hk).1, hlt k hk⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk lv hlv hDm
      have := hord k hk
      have := hlt k hk
      dsimp only at hDm ⊢
      rw [key _ (by omega) (by omega)] at hDm
      have h' := hTd.b k hk lv hlv hDm.2
      rw [htake']
      simp only [Nat.zero_add, List.append_assoc] at h'
      exact h'
    · intro k hk lv nx hlv hnx
      have := hord k hk.le
      have := hT.ordM k hk
      have := hlt k hk.le
      dsimp only
      rw [key _ (by omega) (by omega), hTd.m k hk lv nx hlv hnx,
        htake']
      simp only [Nat.zero_add, List.append_assoc]
      exact Iff.rfl
    · intro k hk lv nx hlv hnx
      have := hord k hk.le
      have := hT.ordM k hk
      have := hlt k hk.le
      dsimp only
      rw [key _ (by omega) (by omega), hTd.oz k hk lv nx hlv hnx,
        htake']
      simp only [Nat.zero_add, List.append_assoc]
      exact Iff.rfl
    · intro k hk lv nx hlv hnx
      have := hord k hk.le
      have := hlt k hk.le
      dsimp only
      rw [key _ (by omega) (by omega), hTd.g k hk lv nx hlv hnx,
        htake']
      simp only [Nat.zero_add, List.append_assoc]
      exact Iff.rfl
    · intro k hk lv nx hlv hnx
      have := hord k hk.le
      have := hlt k hk.le
      dsimp only
      rw [key _ (by omega) (by omega), hTd.e k hk lv nx hlv hnx,
        htake']
      simp only [Nat.zero_add, List.append_assoc]
      exact Iff.rfl
    · intro lv hlv
      have := hord ms.length le_rfl
      have := hlt ms.length le_rfl
      dsimp only
      rw [key (Tl.g ms.length) (by omega) (by omega), hTd.finG lv hlv, htake']
      simp only [Nat.zero_add, List.append_assoc]
      exact Iff.rfl
    · intro lv hlv
      have := hord ms.length le_rfl
      have := hlt ms.length le_rfl
      dsimp only
      rw [key (Tl.e ms.length) (by omega) (by omega), hTd.finE lv hlv, htake']
      simp only [Nat.zero_add, List.append_assoc]
      exact Iff.rfl

end
end Recursion

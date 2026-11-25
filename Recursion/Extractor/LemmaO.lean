/-
  Recursion.Extractor.LemmaO

  Lemma O: the reading of the opened columns stays doomed from the stack's root to the last
  level's proof of work, or a group without an opening is bad.
-/

module

public import Recursion.Extractor.ReadingFacts

/-!
# Lemma O

Let the verifier accept along a reachable history `H` with a trace `t` (`Trace`), and let the
thresholds separate (`ThresholdsSeparate`). The **reading of the opened columns** `ρ°`
(`readKeep (keepOpened t) H`) keeps of every committed word `W_j` the columns of its level's query
positions; it is reachable (lemma A, `reachable_keepOpened`) and lists at most `t_j < A_j` columns
of `W_j` (`card_listed_lt`). So:

* at the stack's root it is doomed (`doomA_keep`): leanVM's root postcondition holds, since no
  stack agrees with the read word on `A_0` listed columns;
* at a query group of a level with a next commitment, doom passes from its proof of work to its
  end (`doom_e_of_g`): the list of `W_{j+1}` on the read columns is empty, so every member
  violates the glued claim;
* between these points there is no opening, so (lemma P) doom passes or a group is bad.

**Lemma O** (`lemmaO`): if no group of `H` has bad challenges, `ρ°` is doomed at every level's
proof of work, and at every level with a next commitment after its commitment and at the end of
its query group.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Front
open Recursion.Density
open VerifierProgram

@[expose] public section

/-! ## Committed words of a reachable history -/

theorem partShaped_of_reachable {α : Type} {P : VerifierProgram α} {h : List Ev}
    (hr : P.Reachable h) : ∀ c ∈ commits h, PartShaped c.2.1 c.2.2 := by
  induction hr with
  | nil => simp [commits]
  | read x _ _ ih => intro c hc; rw [Compile.commits_append] at hc; simp [commits] at hc; exact ih c hc
  | sample c' _ _ ih => intro c hc; rw [Compile.commits_append] at hc; simp [commits] at hc; exact ih c hc
  | grind _ _ ih => intro c hc; rw [Compile.commits_append] at hc; simp [commits] at hc; exact ih c hc
  | query _ _ _ ih => intro c hc; rw [Compile.commits_append] at hc; simp [commits] at hc; exact ih c hc
  | commit word _ _ hw ih =>
    intro c hc
    rw [Compile.commits_append] at hc
    simp only [commits, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | rfl
    · exact ih c hc
    · exact hw

/-! ## Lists on few columns -/

theorem viol_of_card_lt {P : LevelCode} {m : ℕ} {Λ : Finset (Fin P.n)}
    (hΛ : Λ.card < P.thr) (O : (Fin m → Bool) → Fin P.n → E) (Φ : List E → E) (σ : E) :
    Viol P Λ O Φ σ := by
  intro V hV
  rw [mem_iListOn] at hV
  obtain ⟨-, T, hT, hcard, -⟩ := hV
  have := Finset.card_le_card hT
  omega

theorem oodSep_of_card_lt {P : LevelCode} {m : ℕ} {Λ : Finset (Fin P.n)}
    (hΛ : Λ.card < P.thr) (O : (Fin m → Bool) → Fin P.n → E) (z : List E) : OodSep P Λ O z := by
  intro V hV
  rw [mem_iListOn] at hV
  obtain ⟨-, T, hT, hcard, -⟩ := hV
  have := Finset.card_le_card hT
  omega

variable (V : SeededVerifier) [V.Facts]

/-! ## The reading of the opened columns -/

/-- The height of commitment `j` of `H`. -/
def heightAt (H : List Ev) (j : ℕ) : ℕ := ((commits H)[j]?.map (·.1)).getD 0

theorem heightAt_of {H : List Ev} {j ht wd : ℕ} {W : Word} (h : (commits H)[j]? = some (ht, wd, W)) :
    heightAt H j = ht := by
  simp [heightAt, h]

/-- **The opened columns**: of commitment `j`, the columns of its level's query positions. -/
def keepOpened {H : List Ev} (t : Trace V H) : ℕ → ℕ → Prop :=
  fun j v ↦ ∃ p ∈ levelQs t.o.mids t.o.last j, p % 2 ^ heightAt H j = v

variable {V} {H : List Ev} (t : Trace V H)

/-- **Lemma A for readings that keep the opened columns at the openings of a prefix.** -/
theorem reachable_keep (hr : V.program.Reachable H) (N : ℕ) (keep : ℕ → ℕ → Prop)
    (hkeep : ∀ n < N, ∀ j ps (k : List (List K) → VerifierProgram Bool),
      V.program.after (H.take n) = some (.query j ps k) → keep j = keepOpened V t j) :
    V.program.Reachable (readKeep keep (H.take N)) := by
  refine reachable_readKeep keep (reachable_of_prefix hr (List.take_prefix _ _)) ?_
  intro n i ps k hn hnode c hc p hp
  have hnN : n < N := by simp at hn; omega
  rw [List.take_take, min_eq_left hnN.le] at hnode hc
  rw [hkeep n hnN i ps k hnode]
  obtain ⟨kk, -, rfl, -, -, rfl⟩ := t.query n i ps k hnode
  refine ⟨p, hp, ?_⟩
  obtain ⟨ht, wd, W⟩ := c
  rw [heightAt_of (commits_take_getElem? hc)]

theorem reachable_keepOpened (hr : V.program.Reachable H) (N : ℕ) :
    V.program.Reachable (readKeep (keepOpened V t) (H.take N)) :=
  reachable_keep t hr N _ fun _ _ _ _ _ _ ↦ rfl

/-- **A word read at its opened columns lists fewer columns than its level's threshold.** -/
theorem card_listed_lt (hsep : ThresholdsSeparate) {h : List Ev} (hpre : h <+: H) {i wd : ℕ}
    {W : Word} (hi : i ≤ t.o.mids.length)
    (hc : (commits h)[i]? = some ((t.o.code i).κ + (t.o.code i).R, wd, W)) (hwd : 0 < wd) :
    (listedO i (commits (readKeep (keepOpened V t) h)) (t.o.code i).n).card <
      (t.o.code i).thr := by
  obtain ⟨lv, hlv⟩ : ∃ lv, t.o.levels[i]? = some lv :=
    ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
  have hH : (commits H)[i]? = some ((t.o.code i).κ + (t.o.code i).R, wd, W) := by
    obtain ⟨u, rfl⟩ := hpre
    exact commits_take_getElem? (n := h.length) (by simpa using hc)
  have hcard := card_le_of_residues (levelQs t.o.mids t.o.last i)
    (listedO i (commits (readKeep (keepOpened V t) h)) (t.o.code i).n) fun v hv ↦ by
      obtain ⟨p, hp, hpv⟩ := kept_of_mem_listedO hc hwd hv
      refine ⟨p, hp, ?_⟩
      rw [heightAt_of hH] at hpv
      rw [hpv, Nat.mod_eq_of_lt v.isLt]
  have hq := t.qsLen i hi lv hlv
  have hs := (hsep _ _ _ t.hlad i lv hlv).2
  exact lt_of_le_of_lt (hcard.trans hq) hs

/-! ## Readings extended by the history -/

theorem sameH_ext (keep : ℕ → ℕ → Prop) (N : ℕ) : SameH (readKeep keep (H.take N) ++ H.drop N) H := by
  have h1 := sameH_of_readsFewer (readsFewer_readKeep keep (H.take N))
  have := h1.append (sameH_refl (H.drop N))
  rwa [List.take_append_drop] at this

theorem take_ext (keep : ℕ → ℕ → Prop) {N n : ℕ} (hn : n ≤ N) (hnH : n ≤ H.length) :
    (readKeep keep (H.take N) ++ H.drop N).take n = readKeep keep (H.take n) := by
  rw [List.take_append_of_le_length (by rw [length_readKeep]; simp; omega), readKeep_take,
    List.take_take, min_eq_left hn]

/-! ## The stack's root -/

/-- The deployed shape of level `0` of the trace. -/
theorem code0_eq : (t.o.code 0).κ = t.o.layout.stackLog - laneBits ∧ (t.o.code 0).R = t.o.rate := by
  obtain ⟨s, -, -, hadm, -⟩ := t.good
  obtain ⟨level, rest, hc⟩ : ∃ level rest, t.o.levels = level :: rest := by
    rcases h : t.o.levels with _ | ⟨level, rest⟩
    · have := t.hlen; rw [h] at this; simp at this
    · exact ⟨level, rest, rfl⟩
  have hl := t.hlad
  rw [hc] at hl
  obtain ⟨-, -, hκ, hR, -⟩ := Whir.Params.deployed_spec_hyps hadm hl
  exact ⟨hκ, hR⟩

include t in
/-- **Every reading of the history up to the stack's root has the root's shape.** -/
theorem stackShape_keep (hr : V.program.Reachable H) (keep : ℕ → ℕ → Prop) :
    StackShape t.o.layout.stackLog t.o.rate (readKeep keep (H.take t.a0)) := by
  obtain ⟨W₀, hW₀⟩ := t.shape0
  set ht := (t.o.code 0).κ + (t.o.code 0).R with hht
  have hc : commits (readKeep keep (H.take t.a0)) =
      [(ht, 2 ^ laneBits, keepWord ht (keep 0) W₀)] := by
    apply List.ext_getElem?
    intro i
    rw [commits_readKeep, hW₀]
    rcases i with _ | i <;> simp
  have hpart : PartShaped (2 ^ laneBits) W₀ :=
    partShaped_of_reachable (reachable_of_prefix hr (List.take_prefix t.a0 H)) (ht, 2 ^ laneBits, W₀)
      (by rw [hW₀]; simp)
  refine ⟨by simp [hc], keepWord ht (keep 0) W₀, ?_, partShaped_keepWord hpart⟩
  rw [hc]
  simp only [List.getElem?_cons_zero, wdOf, ↓reduceIte]
  rfl

include t in
/-- **A reading keeping the opened columns of `W_0` has no candidate** for the stack's word at
the announced sizes. -/
theorem no_candidates_keep (hsep : ThresholdsSeparate)
    (keep : ℕ → ℕ → Prop) (hk0 : keep 0 = keepOpened V t 0) {s : LeanIsa.Sizes}
    (hlay : t.o.layout = verifierLayout V.prog s) {W₀ : Word}
    (hW₀ : commits (H.take t.a0) = [((t.o.code 0).κ + (t.o.code 0).R, 2 ^ laneBits, W₀)])
    (q : Column (LeanIsa.leanIsaμ V.prog s)) :
    q ∉ Candidates (LeanIsa.leanIsaμ V.prog s) t.o.rate
      (thrOf (LeanIsa.leanIsaμ V.prog s) t.o.rate)
      (keepWord ((t.o.code 0).κ + (t.o.code 0).R) (keep 0) W₀) := by
  have hlen0 : t.a0 ≤ H.length := by
    have h1 := t.ordA
    have h2 := t.ordB 0 (Nat.zero_le _)
    omega
  set ht := (t.o.code 0).κ + (t.o.code 0).R with hht
  have hH0 : (commits H)[0]? = some (ht, 2 ^ laneBits, W₀) :=
    commits_take_getElem? (n := t.a0) (by rw [hW₀]; rfl)
  obtain ⟨hκ0, hR0⟩ := code0_eq t
  have hμs : LeanIsa.leanIsaμ V.prog s = t.o.layout.stackLog := by
    rw [← stackLog_verifierLayout, ← hlay]
  intro hq
  obtain ⟨S, hA, hlisted, -⟩ := hq
  obtain ⟨lv, hlv⟩ : ∃ lv, t.o.levels[0]? = some lv :=
    ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
  have hcard := card_le_of_residues (levelQs t.o.mids t.o.last 0) S fun v hv ↦ by
    have hl := hlisted v hv
    unfold Listed at hl
    have hk : keep 0 (v.val % 2 ^ ht) := by
      by_contra hn
      rw [keepWord_of_not hn] at hl
      simp at hl
    rw [hk0] at hk
    obtain ⟨p, hp, hpv⟩ := hk
    refine ⟨p, hp, ?_⟩
    rw [heightAt_of hH0] at hpv
    have hv : v.val < 2 ^ ht := by
      obtain ⟨x, hx⟩ := v
      simp only
      rw [hμs] at hx
      rw [hht, hκ0, hR0]
      exact hx
    rw [hpv, Nat.mod_eq_of_lt hv]
  have hq := t.qsLen 0 (Nat.zero_le _) lv hlv
  have hs := (hsep _ _ _ t.hlad 0 lv hlv).2
  have hA' : thrOf (LeanIsa.leanIsaμ V.prog s) t.o.rate = (t.o.code 0).thr := by
    rw [hμs]; rfl
  rw [hA'] at hA
  exact absurd (hA.trans (hcard.trans hq)) (Nat.not_le.2 hs)

include t in
/-- **The reading keeping the opened columns of `W_0` satisfies the root's postcondition.** -/
theorem commitPost_keep (hr : V.program.Reachable H) (hsep : ThresholdsSeparate)
    (keep : ℕ → ℕ → Prop) (hk0 : keep 0 = keepOpened V t 0) :
    RootPost V.prog V.rel (t.o.layout, t.o.rate) (readKeep keep (H.take t.a0)) := by
  obtain ⟨W₀, hW₀⟩ := t.shape0
  obtain ⟨s, hlay, -, -, -⟩ := t.good
  set ht := (t.o.code 0).κ + (t.o.code 0).R with hht
  have hc : commits (readKeep keep (H.take t.a0)) =
      [(ht, 2 ^ laneBits, keepWord ht (keep 0) W₀)] := by
    apply List.ext_getElem?
    intro i
    rw [commits_readKeep, hW₀]
    rcases i with _ | i <;> simp
  have hpart : PartShaped (2 ^ laneBits) W₀ :=
    partShaped_of_reachable (reachable_of_prefix hr (List.take_prefix t.a0 H)) (ht, 2 ^ laneBits, W₀)
      (by rw [hW₀]; simp)
  refine ⟨⟨s, keepWord ht (keep 0) W₀, hlay, by simp [firstWord, hc], fun q hq _ ↦
    no_candidates_keep t hsep keep hk0 hlay hW₀ q hq⟩, ?_⟩
  refine ⟨by simp [hc], keepWord ht (keep 0) W₀, ?_, ?_⟩
  · rw [hc]
    simp only [List.getElem?_cons_zero, wdOf, ↓reduceIte]
    rfl
  · exact partShaped_keepWord hpart

include t in
/-- **The reading keeping the opened columns of `W_0` is doomed after the stack's root.** -/
theorem doomA_keep (hr : V.program.Reachable H) (hsep : ThresholdsSeparate)
    (keep : ℕ → ℕ → Prop) (hk0 : keep 0 = keepOpened V t 0) {N : ℕ} (haN : t.a0 ≤ N) :
    Dm V (readKeep keep (H.take t.a0)) := by
  have hlen0 : t.a0 ≤ H.length := by
    have h1 := t.ordA
    have h2 := t.ordB 0 (Nat.zero_le _)
    omega
  have := t.doomA _ (sameH_ext keep N)
  rw [take_ext keep haN hlen0] at this
  exact this (commitPost_keep t hr hsep keep hk0)

/-! ## Doom passes on -/

variable (V) in
/-- **No group of `H` has bad challenges.** -/
def NoBad (H : List Ev) : Prop :=
  ¬ ∃ h₁ h₂, h₂ <+: H ∧ Boundary h₁ ∧ GroupEnd V.program h₁ h₂ ∧
    BadChallenges V h₁ h₂

variable (V) in
/-- **No group of `H` has bad challenges witnessed by the reading `ρ`.** -/
def NoBadIn (ρ H : List Ev) : Prop :=
  ¬ ∃ h₁ h₂, h₂ <+: H ∧ Boundary h₁ ∧ GroupEnd V.program h₁ h₂ ∧
    BadChallengesIn V ρ h₁ h₂

variable (V) in
/-- **No group of `H` has bad challenges witnessed by a reading of a prefix that keeps the opened
columns of the stack's word**, the opened columns of the trace `t`. -/
def NoBadOpened (t : Trace V H) : Prop :=
  ∀ (keep : ℕ → ℕ → Prop) (N : ℕ), keep 0 = keepOpened V t 0 →
    NoBadIn V (readKeep keep (H.take N)) H

omit [V.Facts] in
theorem noBadIn_of_noBad {ρ : List Ev} (h : NoBad V H) : NoBadIn V ρ H :=
  fun ⟨h₁, h₂, h1, h2, h3, h4⟩ ↦ h ⟨h₁, h₂, h1, h2, h3, h4.bad⟩

theorem noBadOpened_of_noBad (t : Trace V H) (h : NoBad V H) : NoBadOpened V t :=
  fun _ _ _ ↦ noBadIn_of_noBad h

/-- **Lemma P, as doom passing on a reading of a prefix.** -/
theorem doom_forward (hacc : V.program.after H = some (.ret true))
    (keep : ℕ → ℕ → Prop) {N : ℕ} (hnoR : NoBadIn V (readKeep keep (H.take N)) H)
    (hN : N ≤ H.length)
    (hr : V.program.Reachable (readKeep keep (H.take N))) {a b : ℕ} (hab : a ≤ b)
    (hbN : b ≤ N) (ha : Stop V H a) (hb : Stop V H b)
    (hfree : QueryFree V H a b) (hD : Dm V (readKeep keep (H.take a))) :
    Dm V (readKeep keep (H.take b)) := by
  have hρ := readsFewer_readKeep keep (H.take N)
  have htake : ∀ n ≤ N, (readKeep keep (H.take N)).take n = readKeep keep (H.take n) :=
    fun n hn ↦ by rw [readKeep_take, List.take_take, min_eq_left hn]
  by_contra hDb
  rw [← htake b hbN] at hDb
  rw [← htake a (hab.trans hbN)] at hD
  exact hnoR (badGroup_of_reading hacc hρ hr hN hbN hb hDb a hab ha hfree hD)

theorem stop_a0 : Stop V H t.a0 := .inl t.bndA
theorem stop_b {k : ℕ} (hk : k ≤ t.o.mids.length) : Stop V H (t.T.b k) := .inr (t.moveB k hk)
theorem stop_m {k : ℕ} (hk : k < t.o.mids.length) : Stop V H (t.T.m k) := .inl (t.bndM k hk)
theorem stop_oz {k : ℕ} (hk : k < t.o.mids.length) : Stop V H (t.T.oz k) :=
  .inr (t.moveOz k hk)
theorem stop_g {k : ℕ} (hk : k ≤ t.o.mids.length) : Stop V H (t.T.g k) := .inl (t.bndG k hk)
theorem stop_e {k : ℕ} (hk : k ≤ t.o.mids.length) : Stop V H (t.T.e k) := .inr (t.moveE k hk)
omit [V.Facts] in
theorem stop_end (hacc : V.program.after H = some (.ret true)) :
    Stop V H H.length := .inr ⟨_, by rw [List.take_length]; exact hacc, trivial⟩

/-! ## The query group of a level on few columns -/

theorem midC_get {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {ℓ ℓ' pre : ℕ}
    {r : WhirStateT × List E} {cs : List (ℕ × ℕ × Word)}
    (h : MidC μ ℓ₀ w i P P' ℓ ℓ' pre r cs) :
    ∃ cs₀ W', cs = cs₀ ++ [(P'.κ + P'.R, 3 * 2 ^ ℓ', W')] ∧ cs₀.length = i + 1 ∧
      cs[i + 1]? = some (P'.κ + P'.R, 3 * 2 ^ ℓ', W') ∧ PartShaped (3 * 2 ^ ℓ') W' ∧
      AfterFold μ ℓ₀ w i P ℓ pre r cs₀ := by
  obtain ⟨cs₀, W', rfl, hW', hA⟩ := h
  have hlen : cs₀.length = i + 1 := hA.1.2.1
  refine ⟨cs₀, W', rfl, hlen, ?_, hW', hA⟩
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

/-- The commitment of a reading's prefix at an index is the history's, read. -/
theorem commits_readKeep_some {keep : ℕ → ℕ → Prop} {h : List Ev} {i ht wd : ℕ} {W' : Word}
    (hc : (commits (readKeep keep h))[i]? = some (ht, wd, W')) :
    ∃ W, (commits h)[i]? = some (ht, wd, W) ∧ W' = keepWord ht (keep i) W := by
  rw [commits_readKeep] at hc
  rcases hh : (commits h)[i]? with _ | ⟨ht', wd', W⟩
  · rw [hh] at hc; cases hc
  · rw [hh] at hc
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact ⟨W, rfl, rfl⟩

/-- **At a query group, the reading of the opened columns passes doom to the group's end.** -/
theorem doom_e_of_g (hsep : ThresholdsSeparate) {j : ℕ} (hj : j < t.o.mids.length)
    (hD : Dm V (readKeep (keepOpened V t) (H.take (t.T.g j)))) :
    Dm V (readKeep (keepOpened V t) (H.take (t.T.e j))) := by
  have hlenH := t.ordB j hj.le
  obtain ⟨Fz, hFz⟩ := t.doom ((readKeep (keepOpened V t) H).take t.fr)
    (sameH_of_readsFewer ((readsFewer_readKeep _ H).take t.fr))
  have TD := hFz _ (sameH_of_readsFewer (readsFewer_readKeep _ H)) rfl
  obtain ⟨lv, hlv⟩ : ∃ lv, t.o.levels[j]? = some lv :=
    ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
  obtain ⟨nx, hnx⟩ : ∃ nx, t.o.levels[j + 1]? = some nx :=
    ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
  have hg := TD.g j hj lv nx hlv hnx
  have he := TD.e j hj lv nx hlv hnx
  rw [readKeep_take] at hg he
  rw [hg] at hD
  rw [he]
  obtain ⟨hFzh, hquad, hood⟩ := hD
  have hcs : commits (readKeep (keepOpened V t) (H.take (t.T.e j))) =
      commits (readKeep (keepOpened V t) (H.take (t.T.g j))) :=
    commits_readKeep_congr _ (t.commitsGE j hj.le)
  rw [hcs]
  refine ⟨hFzh, ⟨hquad, hood⟩, viol_of_card_lt ?_ _ _ _⟩
  obtain ⟨cs₀, W', -, -, hget, -, -⟩ := midC_get hood.1
  obtain ⟨W, hW, -⟩ := commits_readKeep_some hget
  exact card_listed_lt t hsep (List.take_prefix _ _) hj hW (by positivity)

/-! ## Lemma O -/

/-- **Lemma O.** Without a bad group witnessed by a reading that keeps the opened columns of the
stack's word, the reading of the opened columns is doomed at every level's proof of work, and at every level with a next commitment after its commitment and at the end of
its query group. -/
theorem lemmaO (hacc : V.program.after H = some (.ret true))
    (hr : V.program.Reachable H) (hsep : ThresholdsSeparate)
    (hnoR : NoBadOpened V t) :
    (∀ j ≤ t.o.mids.length, Dm V (readKeep (keepOpened V t) (H.take (t.T.g j)))) ∧
    ∀ j < t.o.mids.length,
      Dm V (readKeep (keepOpened V t) (H.take (t.T.m j))) ∧
      Dm V (readKeep (keepOpened V t) (H.take (t.T.e j))) := by
  have hreach : V.program.Reachable
      (readKeep (keepOpened V t) (H.take H.length)) := reachable_keepOpened t hr _
  have fwd := fun {a b : ℕ} (hab : a ≤ b) (hb : b ≤ H.length) ↦
    doom_forward hacc (keepOpened V t) (hnoR _ _ rfl) le_rfl hreach hab hb
  have hA0 : Dm V (readKeep (keepOpened V t) (H.take t.a0)) :=
    doomA_keep t hr hsep _ rfl (N := H.length) (by
      have h1 := t.ordA
      have h2 := t.ordB 0 (Nat.zero_le _)
      omega)
  have hlast := t.ordB t.o.mids.length le_rfl
  have hgle : ∀ j ≤ t.o.mids.length, t.T.g j < H.length := fun j hj ↦ by
    have := t.ordB j hj; omega
  have hge : ∀ j ≤ t.o.mids.length,
      Dm V (readKeep (keepOpened V t) (H.take (t.T.g j))) ∧
        ∀ i < j, Dm V (readKeep (keepOpened V t) (H.take (t.T.e i))) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := t.a0_lt_b (Nat.zero_le t.o.mids.length)
      have h2 := t.ordB 0 hj
      refine ⟨fwd (a := t.a0) (b := t.T.g 0) (by omega) (hgle 0 hj).le (stop_a0 t) (stop_g t hj)
        (t.queryFree fun k hk ↦ .inl (by have := t.g_le_g (Nat.zero_le k) hk; omega)) hA0,
        fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨hgj, hei⟩ := ih (by omega)
      have hej := doom_e_of_g t hsep (by omega) hgj
      refine ⟨?_, fun i hi ↦ ?_⟩
      · have h1 := t.ordB j (by omega)
        have h2 := t.e_lt_b (j := j) (k := j + 1) (by omega) hj
        have h3 := t.ordB (j + 1) hj
        refine fwd (a := t.T.e j) (b := t.T.g (j + 1)) (by omega) (hgle _ hj).le
          (stop_e t (by omega)) (stop_g t hj) (t.queryFree ?_) hej
        intro k hk
        rcases Nat.lt_or_ge k (j + 1) with hkj | hkj
        · exact .inr (t.e_le_e (by omega) (by omega))
        · exact .inl (by have := t.g_le_g hkj hk; omega)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hei i hi
        · exact hej
  refine ⟨fun j hj ↦ (hge j hj).1, fun j hj ↦ ⟨?_, (hge (j + 1) (by omega)).2 j (by omega)⟩⟩
  have hm := t.ordM j hj
  have hgj := t.ordB j hj.le
  rcases j with _ | j
  · have h1 := t.a0_lt_b (Nat.zero_le t.o.mids.length)
    exact fwd (a := t.a0) (b := t.T.m 0) (by omega) (by omega) (stop_a0 t) (stop_m t hj)
      (t.queryFree fun k hk ↦ .inl (by have := t.g_le_g (Nat.zero_le k) hk; omega)) hA0
  · have h1 := t.e_lt_b (j := j) (k := j + 1) (by omega) hj.le
    have hej := (hge (j + 1) hj.le).2 j (by omega)
    refine fwd (a := t.T.e j) (b := t.T.m (j + 1)) (by omega) (by omega) (stop_e t (by omega))
      (stop_m t hj) (t.queryFree fun k hk ↦ ?_) hej
    rcases Nat.lt_or_ge k (j + 1) with hkj | hkj
    · exact .inr (t.e_le_e (by omega) (by omega))
    · exact .inl (by have := t.g_le_g hkj hk; omega)

end
end Recursion

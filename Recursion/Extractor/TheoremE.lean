/-
  Recursion.Extractor.TheoremE

  Theorem E: the statement about one proof for the erasure-decoding extractor.
-/

module

public import Recursion.Extractor.Identify
public import Recursion.Extractor.Reduce
public import Recursion.Extractor.Thresholds

/-!
# Theorem E

Let the verifier accept, with no unlisted input, no collision, no group with bad challenges (R)
and no unsupported member or residual passing a query group (Q). Then the listed history `H` is a
reachable accepting history (`replayHistory_eq`, `reachable_listedHistory`) with a trace
(`trace_of_accepts`), and the extractor is the backward pass on it (`extractE_eq_backward`).

**The levels backwards** (`backward_claim`). At the last level the residual satisfies the glued
claim (`residual_glued`), so without Q it is supported (`SupportedAt`). If a message `G` of level
`k = j + 1` is supported, lemma L gives a codeword `V` of the level's code that equals `W_k` on
the agreeing columns `S_k` and satisfies the glued claim at the end of level `j`'s query group;
the backward pass decodes the lanes of `V` there (`levelLanes_of_V`); `V` is a member of the list
of `W_k`, which is separated at the out-of-domain point (lemma S); so without Q, `V` is supported,
and its joined message, which is the backward pass's join of the lanes (`joinLanes_bitsToNat`), is
supported at level `j` (`step_mid`).

**The stack** (`step_zero`). At level `0`, lemma L gives a stack `q` satisfying the leanISA
relation at the announced sizes whose encoding equals `W_0` on `S_0`; the backward pass's lanes are
its blocks, their stack is `q`, and leanVM's `candidateExecution_of_extracted` runs it to a valid
execution.

**`erasureCore`**: the statement `ErasureCore` holds, with the deployed thresholds' facts proved
(`thresholdsSeparate`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open VerifierProgram

@[expose] public section

/-! ## The ladder's arithmetic at every level -/

theorem ladderArith_get {μ : ℕ} {codes : ℕ → LevelCode} :
    ∀ (levels : List Whir.Level) (i pre : ℕ), LadderArith μ codes i pre levels →
      ∀ k lv, levels[k]? = some lv →
        (codes (i + k)).κ + (pre + ((levels.take k).map (·.fold)).sum) + lv.fold = μ ∧
          (codes (i + k)).R = lv.logInvRate
  | [], _, _, _, _, _, hk => by simp at hk
  | [l], i, pre, h, k, lv, hk => by
    rcases k with _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simpa using ⟨h.1, h.2.1⟩
    · simp at hk
  | l :: l' :: rest, i, pre, h, k, lv, hk => by
    rcases k with _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simpa using ⟨h.1, h.2.1⟩
    · have := ladderArith_get (l' :: rest) (i + 1) (pre + l.fold) h.2.2.2.2 k lv (by simpa using hk)
      rw [show i + 1 + k = i + (k + 1) by omega] at this
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      refine ⟨?_, this.2⟩
      have := this.1
      omega

section Levels

variable {V : SeededVerifier} [V.Facts] {H : List Ev} (t : Trace V H)

/-- **A message supported at level `k`**: it satisfies the running claim at the end of the
level's fold rounds, and its encoding agrees with the folded word on `A_k` listed columns. -/
def SupportedAt (k : ℕ) (G : (Fin (t.o.code k).κ → Bool) → E) : Prop :=
  Supported (t.o.code k) (listedO k (commits H) (t.o.code k).n)
    (foldedWord k (commits H) (t.o.code k) (levelR t.o.mids t.o.last k).2)
    (t.o.weight (levelR t.o.mids t.o.last k).1) (levelR t.o.mids t.o.last k).1.target G

/-- The fold challenges of the levels, in order. -/
def levelFolds : List (List E) := t.o.mids.map (·.1.2) ++ [t.o.last.1.2]

/-- The fold variables before level `k`. -/
def preFolds (k : ℕ) : ℕ := ((t.o.levels.take k).map (·.fold)).sum

theorem levelFolds_get {k : ℕ} (hk : k ≤ t.o.mids.length) :
    (levelFolds t)[k]? = some (levelR t.o.mids t.o.last k).2 := by
  rcases Nat.lt_or_ge k t.o.mids.length with h | h
  · rw [levelFolds, List.getElem?_append_left (by simpa using h)]
    simp [levelR, h]
  · obtain rfl : k = t.o.mids.length := by omega
    rw [levelFolds, List.getElem?_append_right (by simp)]
    simp [levelR]

theorem length_levelFolds : (levelFolds t).length = t.o.levels.length := by
  simp [levelFolds, ← t.hlen]

/-- The arithmetic of level `k` of the trace. -/
theorem level_arith {k : ℕ} {lv : Whir.Level} (hlv : t.o.levels[k]? = some lv) :
    t.o.layout.stackLog - (preFolds t k + lv.fold) = (t.o.code k).κ ∧
      lv.logInvRate = (t.o.code k).R := by
  obtain ⟨s, -, -, hadm, -⟩ := t.good
  obtain ⟨level, rest, hc⟩ : ∃ level rest, t.o.levels = level :: rest := by
    rcases h : t.o.levels with _ | ⟨level, rest⟩
    · rw [h] at hlv; simp at hlv
    · exact ⟨level, rest, rfl⟩
  have hl := t.hlad
  rw [hc] at hl
  obtain ⟨-, -, -, -, -, hA, -⟩ := Whir.Params.deployed_spec_hyps hadm hl
  have := ladderArith_get _ 0 0 hA k lv (by rw [← hc]; exact hlv)
  simp only [Nat.zero_add] at this
  rw [← hc] at this
  refine ⟨?_, this.2.symm⟩
  unfold preFolds
  have h1 := this.1
  show t.o.layout.stackLog - _ = (Params.deployedCodes t.o.layout.stackLog t.o.rate k).κ
  omega

/-- The block length of every level of an admissible shape's ladder is below `2^64`: the rate
exponents are at most `33` (kernel evaluation over the ladders) and `κ ≤ μ ≤ 30`. -/
theorem ladder_logInvRate_le : ∀ μ < 31, ∀ r < 5, Whir.Admissible μ r →
    ∀ levels, Whir.ladder μ r = some levels → levels.all (·.logInvRate ≤ 33) = true := by
  decide +kernel

/-- **The code of every level has `κ + R < 64`.** -/
theorem code_lt_64 {k : ℕ} {lv : Whir.Level} (hlv : t.o.levels[k]? = some lv) :
    (t.o.code k).κ + (t.o.code k).R < 64 := by
  have hlad := t.hlad
  have hadm : Whir.Admissible t.o.layout.stackLog t.o.rate := by
    by_contra hn
    simp [Whir.ladder, hn] at hlad
  have hμ : t.o.layout.stackLog < 31 := by
    have := hadm.2.1; unfold Whir.maxLogStack at this; omega
  have hall := ladder_logInvRate_le _ hμ _ (by have := hadm.2.2.2; omega) hadm _ hlad
  rw [List.all_eq_true] at hall
  have hlv' := hall lv (List.mem_of_getElem? hlv)
  simp only [decide_eq_true_eq] at hlv'
  obtain ⟨hκ, hR⟩ := level_arith t hlv
  omega

/-- **The backward pass at the last level.** -/
theorem backward_last (res : List E) {lv : Whir.Level}
    (hlv : t.o.levels[t.o.mids.length]? = some lv) :
    backward t.o.layout.stackLog (commits H) t.o.mids.length (preFolds t t.o.mids.length)
      (t.o.levels.drop t.o.mids.length) ((levelFolds t).drop t.o.mids.length) res =
    levelLanes t.o.mids.length (t.o.code t.o.mids.length).κ (t.o.code t.o.mids.length).R
      (commits H) (levelR t.o.mids t.o.last t.o.mids.length).2 fun j ↦ res.getD j 0 := by
  have hlen := t.hlen
  have hd : t.o.levels.drop t.o.mids.length = [lv] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    simp only [List.cons.injEq, and_true]
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hlv)
  have hf : (levelFolds t).drop t.o.mids.length = [(levelR t.o.mids t.o.last t.o.mids.length).2] := by
    have hl := length_levelFolds t
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    simp only [List.cons.injEq, and_true]
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (levelFolds_get t le_rfl))
  obtain ⟨hκ, hR⟩ := level_arith t hlv
  rw [hd, hf, backward, hκ, hR]

/-- **The backward pass at a level with a next commitment.** -/
theorem backward_mid (res : List E) {k : ℕ} (hk : k < t.o.mids.length) {lv nx : Whir.Level}
    (hlv : t.o.levels[k]? = some lv) (hnx : t.o.levels[k + 1]? = some nx) :
    backward t.o.layout.stackLog (commits H) k (preFolds t k) (t.o.levels.drop k)
      ((levelFolds t).drop k) res =
    (backward t.o.layout.stackLog (commits H) (k + 1) (preFolds t (k + 1))
      (t.o.levels.drop (k + 1)) ((levelFolds t).drop (k + 1)) res).bind fun g ↦
      levelLanes k (t.o.code k).κ (t.o.code k).R (commits H) (levelR t.o.mids t.o.last k).2
        (joinLanes nx.fold g) := by
  have hlen := t.hlen
  have hl := length_levelFolds t
  have hd : t.o.levels.drop k = lv :: nx :: t.o.levels.drop (k + 2) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    congr 1
    · exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hlv)
    · congr 1
      exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hnx)
  have hd' : t.o.levels.drop (k + 1) = nx :: t.o.levels.drop (k + 2) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    congr 1
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hnx)
  have hf : (levelFolds t).drop k =
      (levelR t.o.mids t.o.last k).2 :: (levelFolds t).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    congr 1
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (levelFolds_get t hk.le))
  have hpre : preFolds t (k + 1) = preFolds t k + lv.fold := by
    unfold preFolds
    rw [List.take_add_one, List.map_append, List.sum_append, hlv]
    simp
  have hf' : (levelFolds t).drop (k + 1) =
      (levelR t.o.mids t.o.last (k + 1)).2 :: (levelFolds t).drop (k + 2) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    congr 1
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (levelFolds_get t (by omega)))
  obtain ⟨hκ, hR⟩ := level_arith t hlv
  rw [hd, hf, hd', hf', backward, hpre, hκ, hR]

end Levels

/-! ## The steps -/

section Steps

variable {V : SeededVerifier} [V.Facts] {H : List Ev} (t : Trace V H)
  (hacc : V.program.after H = some (.ret true))
  (hr : V.program.Reachable H) (hsep : ThresholdsSeparate)
  (hnoR : NoBad V H)

theorem levelR_of_lt {k : ℕ} (hk : k < t.o.mids.length) :
    levelR t.o.mids t.o.last k = t.o.mids[k].1 := by
  simp [levelR, hk]

theorem levelR_last : levelR t.o.mids t.o.last t.o.mids.length = t.o.last.1 := by
  simp [levelR]

include hacc hr hsep hnoR in
/-- **The residual is supported**, without Q at the last level. -/
theorem step_last (hnoQ : ¬ QueryPassLast t.o (commits H)) :
    SupportedAt t t.o.mids.length (fun x ↦ (fun j ↦ t.o.last.2.residual.getD j 0) (bitsToNat x)) := by
  by_contra hns
  refine hnoQ ⟨?_, residual_glued t hacc hr hsep (noBadOpened_of_noBad t hnoR)⟩
  intro hsup
  apply hns
  unfold SupportedAt
  rw [levelR_last]
  exact hsup

include hacc hr hsep hnoR in
/-- **A level backwards**: from a supported message of level `j + 1`, the backward pass decodes
lanes whose join is supported at level `j`, without Q at level `j`. -/
theorem step_mid {j : ℕ} (hj : j < t.o.mids.length) (hnoQ : ¬ QueryPassMid t.o (commits H) j)
    {nx : Whir.Level} (hnx : t.o.levels[j + 1]? = some nx) {G : ℕ → E}
    (hsup : SupportedAt t (j + 1) (fun x ↦ G (bitsToNat x))) :
    ∃ g, levelLanes (j + 1) (t.o.code (j + 1)).κ (t.o.code (j + 1)).R (commits H)
        (levelR t.o.mids t.o.last (j + 1)).2 G = some g ∧
      SupportedAt t j (fun y ↦ joinLanes nx.fold g (bitsToNat y)) := by
  obtain ⟨V, hc, hagree, hclaim⟩ := lemmaL_mid t hacc hr hsep hnoR hj hnx hsup
  have hthr : 2 ^ (t.o.code (j + 1)).κ + 1 ≤ (t.o.code (j + 1)).thr :=
    (hsep _ _ _ t.hlad (j + 1) nx hnx).1
  have hS : 2 ^ (t.o.code (j + 1)).κ ≤
      (agreeFin (j + 1) (t.o.code (j + 1)) (commits H) (levelR t.o.mids t.o.last (j + 1)).2 G).card := by
    have := hsup.2
    exact le_trans (by omega) this
  obtain ⟨g, hg, hgV⟩ := levelLanes_of_V (code_lt_64 t hnx) V hc hagree hS
  refine ⟨g, hg, ?_⟩
  have hmem : V ∈ iListOn (t.o.code (j + 1)).code (t.o.code (j + 1)).thr
      (listedO (j + 1) (commits H) (t.o.code (j + 1)).n)
      (rowsOf nx.fold (laneO (j + 1) (commits H) (t.o.code (j + 1)).n)) := by
    rw [mem_iListOn]
    exact ⟨hc, agreeSet t (j + 1) _, Finset.filter_subset _ _, hsup.2,
      fun u v hv ↦ (hagree v hv u).symm⟩
  have hsm : SupportedMember (t.o.code j) (t.o.code (j + 1)) nx.fold
      (listedO j (commits H) (t.o.code j).n)
      (foldedWord j (commits H) (t.o.code j) t.o.mids[j].1.2) (t.o.weight t.o.mids[j].1.1)
      t.o.mids[j].1.1.target V := by
    by_contra hns
    exact hnoQ ⟨t.o.mids[j].1, t.o.mids[j].2, nx, by simp [hj], hnx,
      lemmaS t hacc hr hsep (noBadOpened_of_noBad t hnoR) hj hnx, V, hmem, hns, hclaim⟩
  obtain ⟨hκ, hsupj⟩ := hsm
  have hjoin : (fun y ↦ joinLanes nx.fold g (bitsToNat y)) = joinMsg hκ (decode (t.o.code (j + 1)) V) :=
    funext (joinLanes_bitsToNat hκ g _ hgV)
  rw [hjoin]
  unfold SupportedAt
  rw [levelR_of_lt t hj]
  exact hsupj

include hacc hr hsep hnoR in
/-- **The stack**: from a supported message of level `0`, the backward pass decodes the blocks of a
stack satisfying the leanISA relation at the announced sizes. -/
theorem step_zero {lv : Whir.Level} (hlv : t.o.levels[0]? = some lv) {G : ℕ → E}
    (hsup : SupportedAt t 0 (fun x ↦ G (bitsToNat x))) :
    ∃ lanes, levelLanes 0 (t.o.code 0).κ (t.o.code 0).R (commits H)
        (levelR t.o.mids t.o.last 0).2 G = some lanes ∧
      ∃ (s : LeanIsa.Sizes) (q : Column (LeanIsa.leanIsaμ V.prog s)),
        t.o.layout = Front.verifierLayout V.prog s ∧ s.Admissible V.prog ∧
        V.rel s q ∧
        ∀ p < 2 ^ laneBits * 2 ^ (t.o.code 0).κ,
          lanes (p / 2 ^ (t.o.code 0).κ) (p % 2 ^ (t.o.code 0).κ) = ofK (q.values.getD p 0) := by
  obtain ⟨s, q, hlay, hadm, hM, hagree⟩ := lemmaL_zero t hacc hr hsep hnoR hlv hsup
  have hμs : LeanIsa.leanIsaμ V.prog s = t.o.layout.stackLog := by
    rw [← Front.stackLog_verifierLayout, ← hlay]
  obtain ⟨hκ0, hR0⟩ := code0_eq t
  have hthr : 2 ^ (t.o.code 0).κ + 1 ≤ (t.o.code 0).thr := (hsep _ _ _ t.hlad 0 lv hlv).1
  obtain ⟨lanes, hl, hlanes⟩ := levelLanes_of_stack (code_lt_64 t hlv)
    (μs := LeanIsa.leanIsaμ V.prog s)
    (by rw [hμs, hκ0]) hR0 q hagree (le_trans (by omega) hsup.2)
  exact ⟨lanes, hl, s, q, hlay, hadm, hM, hlanes⟩

include hacc hr hsep hnoR in
/-- **The levels backwards**: at every level `k`, the backward pass from `k` is the level's decoding
of a message supported at `k`. -/
theorem backward_claim (hnoQmid : ∀ j < t.o.mids.length, ¬ QueryPassMid t.o (commits H) j)
    (hnoQlast : ¬ QueryPassLast t.o (commits H)) :
    ∀ d k, k + d = t.o.mids.length → ∃ G : ℕ → E, SupportedAt t k (fun x ↦ G (bitsToNat x)) ∧
      backward t.o.layout.stackLog (commits H) k (preFolds t k) (t.o.levels.drop k)
        ((levelFolds t).drop k) t.o.last.2.residual =
      levelLanes k (t.o.code k).κ (t.o.code k).R (commits H) (levelR t.o.mids t.o.last k).2 G := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk' : k = t.o.mids.length := by omega
    subst hk'
    obtain ⟨lv, hlv⟩ : ∃ lv, t.o.levels[t.o.mids.length]? = some lv :=
      ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
    exact ⟨fun j ↦ t.o.last.2.residual.getD j 0, step_last t hacc hr hsep hnoR hnoQlast,
      backward_last t _ hlv⟩
  | succ d ih =>
    intro k hk
    obtain ⟨G, hsup, hB⟩ := ih (k + 1) (by omega)
    obtain ⟨lv, hlv⟩ : ∃ lv, t.o.levels[k]? = some lv :=
      ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
    obtain ⟨nx, hnx⟩ : ∃ nx, t.o.levels[k + 1]? = some nx :=
      ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
    obtain ⟨g, hg, hsupk⟩ := step_mid t hacc hr hsep hnoR (j := k) (by omega)
      (hnoQmid k (by omega)) hnx hsup
    refine ⟨joinLanes nx.fold g, hsupk, ?_⟩
    rw [backward_mid t _ (by omega) hlv hnx, hB, hg, Option.bind_some]

end Steps

/-! ## The stack's run -/

theorem candidateExecutionIn_congr {prog : LeanIsaProgram} {input : PublicInput}
    (memIdx codeIdx : Std.HashMap UInt64 ℕ) (layout : Layout) {μ μ' : ℕ} (h : μ = μ')
    {v : Vector K (2 ^ μ)} {v' : Vector K (2 ^ μ')}
    (hv : ∀ p (hp : p < 2 ^ μ) (hp' : p < 2 ^ μ'), v[p] = v'[p]) :
    Extraction.candidateExecutionIn memIdx codeIdx prog input layout v =
      Extraction.candidateExecutionIn memIdx codeIdx prog input layout v' := by
  subst h
  have : v = v' := Vector.ext fun p hp ↦ hv p hp hp
  rw [this]

/-! ## Theorem E -/

variable (V : SeededVerifier) [V.Facts]

/-- **Theorem E.** -/
theorem erasureCore : ErasureCore V := by
  intro hash perm L π hacc hnot
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hU, hC, hR, hQ⟩ := hcon
  apply hnot
  have hl : Accepted V (listedTable V.prog hash L) perm π := by
    by_contra h
    exact hU ⟨hacc, h⟩
  have hinj := answersInj_of_not_collision hC
  have hafter : V.program.after (listedHistory V hash perm L π) =
      some (.ret true) := (after_extractedHistory _ _ hl).1
  have hr := reachable_listedHistory V (perm := perm) hinj π
  obtain ⟨t⟩ := trace_of_accepts V hafter
  have hsep := thresholdsSeparate
  have hnoR : NoBad V (listedHistory V hash perm L π) := fun h ↦ hR ⟨hacc, h⟩
  have hnoQmid : ∀ j < t.o.mids.length,
      ¬ QueryPassMid t.o (commits (listedHistory V hash perm L π)) j :=
    fun j hj h ↦ hQ ⟨j, hacc, t.o, t.ho, .inl ⟨hj, h⟩⟩
  have hnoQlast : ¬ QueryPassLast t.o (commits (listedHistory V hash perm L π)) :=
    fun h ↦ hQ ⟨t.o.mids.length, hacc, t.o, t.ho, .inr ⟨rfl, h⟩⟩
  obtain ⟨o, ho, -, -, hext⟩ := extractE_eq_backward V hacc hU hC
  have hoo : o = t.o := Option.some.inj (ho.symm.trans t.ho)
  subst hoo
  obtain ⟨G, hsup0, hB0⟩ := backward_claim t hafter hr hsep hnoR hnoQmid hnoQlast
    t.o.mids.length 0 (by omega)
  obtain ⟨lv, hlv⟩ : ∃ lv, t.o.levels[0]? = some lv :=
    ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
  obtain ⟨lanes, hl0, s, q, hlay, hadm, hM, hlanes⟩ := step_zero t hafter hr hsep hnoR hlv hsup0
  obtain ⟨ex, hex, hvalid⟩ := SeededVerifier.Facts.valid_of_rel hadm hM
  have hpre0 : preFolds t 0 = 0 := by simp [preFolds]
  rw [hpre0, List.drop_zero, List.drop_zero, hl0] at hB0
  have hhead : t.o.levels.head? = some lv := by
    rw [List.head?_eq_getElem?]; exact hlv
  obtain ⟨hκ, -⟩ := level_arith t hlv
  rw [hpre0, Nat.zero_add] at hκ
  have hval : extractE V hash (listIndex hash L) perm π =
      (Extraction.candidateExecutionIn (Extraction.powIndex t.o.layout.logMemory)
        (Extraction.powIndex V.prog.logSize) V.prog V.publicInput t.o.layout
        (stackOfLanes t.o.layout.stackLog (t.o.code 0).κ lanes)).filter V.holds := by
    rw [hext, hhead, Option.bind_some, show t.o.mids.map (·.1.2) ++ [t.o.last.1.2] = levelFolds t
      from rfl, hB0, Option.bind_some, hκ]
  refine ⟨ex, hval.trans ?_, hvalid⟩
  suffices hc : Extraction.candidateExecutionIn (Extraction.powIndex t.o.layout.logMemory)
      (Extraction.powIndex V.prog.logSize) V.prog V.publicInput t.o.layout
      (stackOfLanes t.o.layout.stackLog (t.o.code 0).κ lanes) = some ex by
    rw [hc, Option.filter_some, SeededVerifier.Facts.holds_of_valid hvalid]; rfl
  rw [← hex]
  have hμs : LeanIsa.leanIsaμ V.prog s = t.o.layout.stackLog := by
    rw [← Front.stackLog_verifierLayout, ← hlay]
  obtain ⟨hκ0, -⟩ := code0_eq t
  refine (candidateExecutionIn_congr (prog := V.prog) (input := V.publicInput) _ _ t.o.layout
    hμs.symm
    (v' := (q.values : Vector K (2 ^ LeanIsa.leanIsaμ V.prog s))) fun p hp hp' ↦ ?_).trans ?_
  · have hp2 : p < 2 ^ laneBits * 2 ^ (t.o.code 0).κ := by
      rw [← pow_add, hκ0, show laneBits + (t.o.layout.stackLog - laneBits) = t.o.layout.stackLog by
        have := (code0_eq t).1; have := (t.o.code 0).hκ; omega]
      exact hp
    rw [stackOfLanes, Vector.getElem_ofFn, hlanes p hp2, limb_ofK]
    simp [Vector.getD, hp']
  · unfold Extraction.candidateExecution
    rw [hlay]

end
end Recursion

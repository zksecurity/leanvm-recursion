/-
  Recursion.Salted.Proof.Win

  An event of a proof's challenge groups on a list without a collision is a group of the history
  read through the list whose end is bad, and the first such group starts where the doom holds.
-/

module

public import Recursion.Salted.Proof.Doom

/-!
# From an event to a group with a bad end

Let the verifier accept through a list `L'` with no collision. If a group without an opening has
challenges bad on its boundary (`BadGroup`), or an unsupported member or residual passes the query
group of a level (`QueryPassAt`), then a group of the history read on `L'` has a bad end
(`badEnd_of_event`). For `QueryPassAt` this group is the level's query group: the prefix up to the
level's proof of work is a start of a query group (`queryPoint_of_openingRun`) of the level's shape
(the ladder's arithmetic along the walk, `walkToQuery_folds`; at least the level's index of
commitments before it, `walkToQuery_commits`; and the commitment's shape, `commit_shape_wd`), and
the event's values are the history's.

`doom_escape_of_bad`: if a group of a history has a bad end, the first such end follows a boundary
at which the doom holds, and the doom does not hold at it.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open VerifierProgram

@[expose] public section

/- The lists and the query lemmas of the extractor's files enumerate `K` by `instFintypeK`. -/
attribute [local instance high] instFintypeK

/-! ## Groups without moves -/

/-- A run of a program without moves reads challenges and openings only. -/
theorem chal_of_noMoves {α : Type} {p q : VerifierProgram α} (hp : Whir.Sound.NoMoves p) :
    ∀ {l : List Ev}, p.after l = some q → ∀ e ∈ l, ChalEv e := by
  intro l
  induction l generalizing p with
  | nil => intro _ e he; simp at he
  | cons e l ih =>
    intro h e' he'
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | sample hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      rcases List.mem_cons.mp he' with rfl | he'
      · trivial
      · exact ih (hk _) h e' he'
    | query hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      rcases List.mem_cons.mp he' with rfl | he'
      · trivial
      · exact ih (hk _) h e' he'

/-! ## Counting along the walk -/

theorem commits_pos_of_commit {α : Type} {ht w : ℕ} {k : VerifierProgram α} {c : List Ev} {a : α}
    (h : (VerifierProgram.commit ht w k).after c = some (.ret a)) : 1 ≤ (commits c).length := by
  rcases c with _ | ⟨e, es⟩
  · simp [VerifierProgram.after] at h
  · cases e <;> simp [VerifierProgram.after, commits] at h ⊢

theorem commits_pos_preMid {μ : ℕ} {next : Whir.Level} {r : WhirStateT × List E} {c : List Ev}
    {v : List E × E × List E} (h : (preMid μ next r).after c = some (.ret v)) :
    1 ≤ (commits c).length := by
  simp only [preMid, readCommitment, VerifierProgram.bind] at h
  exact commits_pos_of_commit h

theorem commits_pos_midStep {μ i : ℕ} {level next : Whir.Level} {r : WhirStateT × List E}
    {c : List Ev} {m : MidValues} (h : (midStep μ i level next r).after c = some (.ret m)) :
    1 ≤ (commits c).length := by
  rw [midStep_pre] at h
  obtain ⟨_, l₁, n₁, rfl, h1, -⟩ := after_bind_eq_ret _ _ _ h
  have := commits_pos_preMid h1
  rw [Compile.commits_append, List.length_append]
  omega

theorem foldRoundsT_lf : ∀ (n : ℕ) (s : WhirStateT) (lf : List E) (l : List Ev)
    {r : WhirStateT × List E}, (foldRoundsT n s lf).after l = some (.ret r) →
      r.2.length = lf.length + n
  | 0, s, lf, l, r, h => by
    obtain ⟨-, rfl⟩ := ret_after_ret h
    simp
  | n + 1, s, lf, l, r, h => by
    simp only [foldRoundsT, bind_eq, sampleChallenge] at h
    obtain ⟨c, l₁, l₂, rfl, h1, h2⟩ := after_bind_eq_ret _ _ _ h
    obtain ⟨q, l₃, l₄, rfl, -, h4⟩ := after_bind_eq_ret _ _ _ h2
    rw [foldRoundsT_lf n _ _ l₄ h4]
    simp only [List.length_append, List.length_singleton]
    omega

section Walk

variable {μ : ℕ}

/-- The commitments a level contributes before the start of a query group. -/
def QueryPre.commitsBefore : QueryPre → ℕ
  | .mid .. => 1
  | .fin _ => 0

/-- **The walk reads a commitment for every level before the start of the query group**, and for
the level itself if it has a next commitment. -/
theorem walkToQuery_commits :
    ∀ (levels : List Whir.Level) (i : ℕ) (s : WhirStateT) (l : List Ev) (p : LevelPoint),
      walkToQuery μ i levels s l = some p →
      p.k - i + p.pre.commitsBefore ≤ (commits l).length
  | [], _, _, _, _, h => by simp [walkToQuery] at h
  | [level], i, s, l, p, h => by
    simp only [walkToQuery] at h
    rcases hf : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, c₁, l₂⟩
    · simp [hf] at h
    simp only [hf] at h
    rcases hp : (preFin μ r).retSplit l₂ with _ | ⟨res, c₂, rest⟩
    · simp [hp] at h
    simp only [hp] at h
    by_cases hr : rest = []
    · subst hr
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      simp [QueryPre.commitsBefore]
    · simp [hr] at h
  | level :: next :: more, i, s, l, p, h => by
    simp only [walkToQuery] at h
    rcases hf : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, c₁, l₂⟩
    · simp [hf] at h
    simp only [hf] at h
    rcases hp : (preMid μ next r).retSplit l₂ with _ | ⟨v, c₂, rest⟩
    · simp [hp] at h
    simp only [hp] at h
    obtain ⟨rfl, -⟩ := retSplit_eq_some_iff.1 hf
    by_cases hr : rest = []
    · subst hr
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨rfl, hp'⟩ := retSplit_eq_some_iff.1 hp
      have := commits_pos_preMid hp'
      simp only [QueryPre.commitsBefore, Nat.sub_self, zero_add, Compile.commits_append,
        List.length_append, List.append_nil]
      omega
    · simp only [hr, ↓reduceIte] at h
      rcases hm : (midStep μ i level next r).retSplit l₂ with _ | ⟨m, c₃, l₃⟩
      · simp [hm] at h
      simp only [hm] at h
      have ih := walkToQuery_commits (next :: more) (i + 1) _ l₃ p h
      obtain ⟨hk, -⟩ := walkToQuery_level _ _ _ _ _ h
      obtain ⟨he, hm'⟩ := retSplit_eq_some_iff.1 hm
      have := commits_pos_midStep hm'
      rw [he, Compile.commits_append, Compile.commits_append, List.length_append, List.length_append]
      omega

/-- **The walk's fold count**: the state after the level's fold rounds has the fold challenges of
the levels up to it, and the level's own fold challenges are one per folded variable. -/
theorem walkToQuery_folds :
    ∀ (levels : List Whir.Level) (i : ℕ) (s : WhirStateT) (l : List Ev) (p : LevelPoint),
      walkToQuery μ i levels s l = some p →
      p.r.1.folds.length = s.folds.length + ((levels.take (p.k - i + 1)).map (·.fold)).sum ∧
        p.r.2.length = p.level.fold
  | [], _, _, _, _, h => by simp [walkToQuery] at h
  | [level], i, s, l, p, h => by
    simp only [walkToQuery] at h
    rcases hf : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, c₁, l₂⟩
    · simp [hf] at h
    simp only [hf] at h
    rcases hp : (preFin μ r).retSplit l₂ with _ | ⟨res, c₂, rest⟩
    · simp [hp] at h
    simp only [hp] at h
    by_cases hr : rest = []
    · subst hr
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨-, hf'⟩ := retSplit_eq_some_iff.1 hf
      refine ⟨by simpa using folds_foldRoundsT _ _ _ _ hf', by simpa using foldRoundsT_lf _ _ _ _ hf'⟩
    · simp [hr] at h
  | level :: next :: more, i, s, l, p, h => by
    simp only [walkToQuery] at h
    rcases hf : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, c₁, l₂⟩
    · simp [hf] at h
    simp only [hf] at h
    rcases hp : (preMid μ next r).retSplit l₂ with _ | ⟨v, c₂, rest⟩
    · simp [hp] at h
    simp only [hp] at h
    obtain ⟨-, hf'⟩ := retSplit_eq_some_iff.1 hf
    have h1 := folds_foldRoundsT _ _ _ _ hf'
    by_cases hr : rest = []
    · subst hr
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨by simpa using h1, by simpa using foldRoundsT_lf _ _ _ _ hf'⟩
    · simp only [hr, ↓reduceIte] at h
      rcases hm : (midStep μ i level next r).retSplit l₂ with _ | ⟨m, c₃, l₃⟩
      · simp [hm] at h
      simp only [hm] at h
      obtain ⟨ih1, ih2⟩ := walkToQuery_folds (next :: more) (i + 1) _ l₃ p h
      obtain ⟨hk, -⟩ := walkToQuery_level _ _ _ _ _ h
      refine ⟨?_, ih2⟩
      have e : p.k - i + 1 = (p.k - (i + 1) + 1) + 1 := by omega
      have hsum : (((level :: next :: more).take (p.k - i + 1)).map (·.fold)).sum =
          level.fold + (((next :: more).take (p.k - (i + 1) + 1)).map (·.fold)).sum := by
        rw [e, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [ih1, glueMid_folds, h1, hsum]
      omega

end Walk

/-! ## The shape at a start of a query group -/

/-- **The opening's front reads the stack's commitment.** -/
theorem one_le_commits_front {bytecode : List K}
    {pd : Layout → VerifierProgram (List ColumnClaim)} {pf : List Ev}
    {x : (Layout × ℕ) × List StackClaim × E}
    (h : (openingFront bytecode pd).after pf = some (.ret x)) : 1 ≤ (commits pf).length := by
  simp only [openingFront, bind_eq, pure_eq] at h
  obtain ⟨_, la, n1, rfl, -, h⟩ := after_bind_eq_ret _ _ _ h
  obtain ⟨_, lc, n2, rfl, hlc, -⟩ := after_bind_eq_ret _ _ _ h
  obtain ⟨level, rest, W, -, rfl⟩ := commitStack_after_ret hlc
  rw [Compile.commits_append, Compile.commits_append, List.length_append, List.length_append]
  simp only [commits, List.length_cons, List.length_nil]
  omega

variable (V : SeededVerifier) [V.Facts]

omit [V.Facts] in
/-- **A start of a query group has the ladder's arithmetic**: the level's message variables and
rate exponent are its code's, its fold challenges are one per folded variable, and the history
holds a commitment for every level up to it and, at a level with a next commitment, the next. -/
theorem queryPoint_arith {h : List Ev} {q : QueryPoint} (hq : queryPoint V h = some q) :
    q.layout.stackLog - q.pt.r.1.folds.length = (q.code q.pt.k).κ ∧
      q.pt.level.logInvRate = (q.code q.pt.k).R ∧ q.pt.r.2.length = q.pt.level.fold ∧
      q.pt.k + 1 + q.pt.pre.commitsBefore ≤ (commits h).length := by
  obtain ⟨pf, lq, l, quad, rfl, hf, hlad, -, hw⟩ := queryPoint_split V hq
  obtain ⟨-, hlv, -, -⟩ := queryPoint_level V hq
  obtain ⟨hfo, hlf⟩ := walkToQuery_folds _ _ _ _ _ hw
  have hc := walkToQuery_commits _ _ _ _ _ hw
  have h1 := one_le_commits_front hf
  obtain ⟨l₀, rest, hlev⟩ : ∃ l₀ rest, q.levels = l₀ :: rest := by
    rcases h' : q.levels with _ | ⟨l₀, rest⟩
    · rw [h'] at hlv; simp at hlv
    · exact ⟨l₀, rest, rfl⟩
  rw [hlev] at hlad hlv hfo
  have hd := Whir.Params.deployed_spec_hyps (admissible_of_ladder hlad) hlad
  obtain ⟨ha1, ha2⟩ := ladderArith_get _ 0 0 hd.2.2.2.2.2.1 q.pt.k q.pt.level hlv
  simp only [zero_add, Nat.sub_zero] at ha1 ha2 hfo hc
  have hsum : (((l₀ :: rest).take (q.pt.k + 1)).map (·.fold)).sum =
      (((l₀ :: rest).take q.pt.k).map (·.fold)).sum + q.pt.level.fold := by
    rw [List.take_add_one, List.map_append, List.sum_append, hlv]
    simp
  refine ⟨?_, ha2.symm, hlf, ?_⟩
  · rw [hfo, hsum]
    show q.layout.stackLog - _ = (Params.deployedCodes q.layout.stackLog q.rate q.pt.k).κ
    simp only [List.length_nil, zero_add]
    omega
  · rw [Compile.commits_append, Compile.commits_append, List.length_append, List.length_append]
    omega

variable {V}

/-- **The shapes of the commitments, with the level's width**, without a bad group: commitment `k`
has the height of level `k`'s code and the width of its leaves. -/
theorem commit_shape_wd {H : List Ev} (t : Trace V H)
    (hacc : V.program.after H = some (.ret true))
    (hr : V.program.Reachable H) (hnoR : NoBadOpened V t) {k : ℕ}
    (hk : k ≤ t.o.mids.length) {lv : Whir.Level} (hlv : t.o.levels[k]? = some lv) :
    ∃ W, (commits H)[k]? = some ((t.o.code k).κ + (t.o.code k).R, wdOf k lv.fold, W) := by
  have hsep := thresholdsSeparate
  obtain ⟨Fz, TDo, -⟩ := traceDoom_common t (length_commits_front t hacc hr hsep hnoR)
  have hD := (lemmaO t hacc hr hsep hnoR).1 k hk
  rcases Nat.lt_or_ge k t.o.mids.length with hlt | hge
  · obtain ⟨nx, hnx⟩ : ∃ nx, t.o.levels[k + 1]? = some nx :=
      ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
    have hg := TDo.g k hlt lv nx hlv hnx
    rw [readKeep_take] at hg
    obtain ⟨-, -, hood⟩ := hg.1 hD
    obtain ⟨cs₀, W', hcs, hlen, -, -, hAF⟩ := midC_get hood.1
    obtain ⟨-, W, hW, -⟩ := hAF.1.2
    have hget : (commits (readKeep (keepOpened V t) (H.take (t.T.g k))))[k]? =
        some ((t.o.code k).κ + (t.o.code k).R, wdOf k lv.fold, W) := by
      rw [hcs, List.getElem?_append_left (by omega)]; exact hW
    obtain ⟨W₀, hW₀, -⟩ := commits_readKeep_some hget
    exact ⟨_, commits_take_getElem? hW₀⟩
  · obtain rfl : k = t.o.mids.length := by omega
    have hg := TDo.finG lv hlv
    rw [readKeep_take] at hg
    obtain ⟨-, -, hAF⟩ := hg.1 hD
    obtain ⟨-, W, hW, -⟩ := hAF.1.2
    obtain ⟨W₀, hW₀, -⟩ := commits_readKeep_some hW
    exact ⟨_, commits_take_getElem? hW₀⟩

/-! ## The event's group -/

theorem listedO_congr {i n : ℕ} {cs cs' : List (ℕ × ℕ × Word)} (h : cs[i]? = cs'[i]?) :
    listedO i cs n = listedO i cs' n := by
  unfold listedO wordOf
  rw [h]

theorem laneO_congr {i n : ℕ} {cs cs' : List (ℕ × ℕ × Word)} (h : cs[i]? = cs'[i]?) :
    laneO i cs n = laneO i cs' n := by
  unfold laneO wordOf
  rw [h]

theorem foldedWord_congr {i : ℕ} {cs cs' : List (ℕ × ℕ × Word)} (P : LevelCode) (lf : List E)
    (h : cs[i]? = cs'[i]?) : foldedWord i cs P lf = foldedWord i cs' P lf := by
  unfold foldedWord
  rw [laneO_congr h]

theorem commits_getElem?_of_prefix {h H : List Ev} (hp : h <+: H) {j : ℕ}
    (hj : j < (commits h).length) : (commits h)[j]? = (commits H)[j]? := by
  obtain ⟨t, rfl⟩ := hp
  rw [Compile.commits_append, List.getElem?_append_left hj]

variable (V)

/-- **An unsupported member or residual passing a query group on a list without a collision is a
group whose query event passes**: if the verifier accepts, through the list too, the list has no
collision, an unsupported member or residual passes the query group of a level, and no group has bad
challenges witnessed by a reading that keeps the opened columns of the stack's word, then a query
group of the history read through the list lets it pass (`QueryPassEnd`). -/
theorem queryPassEnd_of_queryPass {hash : Bytes → Option Digest}
    {perm : KeccakState → Option KeccakState} {L : List Bytes} {π : Proof}
    (hl : Accepted V (listedTable V.prog hash L) perm π) (hcol : ¬ Collision V.prog hash L) {i : ℕ}
    (hev : QueryPassAt V hash perm L π i)
    (hnoR : ∀ t : Trace V (listedHistory V hash perm L π), NoBadOpened V t) :
    ∃ h₁ h₂, h₂ <+: listedHistory V hash perm L π ∧ Boundary h₁ ∧
      GroupEnd V.program h₁ h₂ ∧ QueryPassEnd V h₁ h₂ := by
  obtain ⟨-, o, ho, hq⟩ := hev
  have hinj := answersInj_of_not_collision hcol
  have hafter : V.program.after (listedHistory V hash perm L π) =
      some (.ret true) := (after_extractedHistory _ _ hl).1
  have hr := reachable_listedHistory V (perm := perm) hinj π
  obtain ⟨t⟩ := trace_of_accepts V hafter
  have hoo : o = t.o := Option.some.inj (ho.symm.trans t.ho)
  subst hoo
  have hnoR := hnoR t
  have hi : i ≤ t.o.mids.length := by rcases hq with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  obtain ⟨pre, e, g, q, hqp, hpre, hfr, hlay, hrate, hcl, hbat, hlev, hk, hmid, hfin⟩ :=
    queryPoint_of_openingRun V t.ho hi
  obtain ⟨cont, hc, hm⟩ := queryPoint_after V hqp
  have hchal := chal_of_noMoves (Whir.Sound.noMoves_queryFrag _ _ _) hfr
  have hb : Boundary pre := by
    obtain ⟨c, rfl⟩ := queryPoint_grind V hqp
    exact boundary_append_grind _ _
  have hge : GroupEnd V.program pre (pre ++ e) := by
    refine ⟨List.prefix_append _ _, noBnd_of_chal hchal, cont g, ?_, (hm g).move⟩
    rw [VerifierProgram.after_append, hc, Option.bind_some, ← List.append_nil e,
      after_bind_append _ hfr, after_nil]
  obtain ⟨hκ0, hR0, hlf, hcnt⟩ := queryPoint_arith V hqp
  obtain ⟨-, hlv, hnext, -⟩ := queryPoint_level V hqp
  have hcode : q.code = t.o.code := by
    funext j
    simp only [QueryPoint.code, OpeningRun.code, hlay, hrate]
  have hlv' : t.o.levels[i]? = some q.pt.level := by rw [← hlev, ← hk]; exact hlv
  obtain ⟨W, hW⟩ := commit_shape_wd t hafter hr hnoR hi hlv'
  have hcsk : (commits pre)[i]? = (commits (listedHistory V hash perm L π))[i]? :=
    commits_getElem?_of_prefix ((List.prefix_append _ _).trans hpre) (by omega)
  refine ⟨pre, pre ++ e, hpre, hb, hge, ⟨q, hqp, ⟨hκ0, hR0, hlf, W, ?_⟩, e, g, rfl, hfr, ?_⟩⟩
  · rw [hk, hcsk, hW, hcode]
  · obtain ⟨qlay, qrate, qcl, qbat, qlev, qk, qlv, qr, qpre⟩ := q
    dsimp only at hlay hrate hcl hbat hlev hk hmid hfin hcnt hR0 hκ0 hlf hnext ⊢
    subst hlay hrate hcl hbat hlev
    subst qk
    rcases hq with ⟨hlt, hqm⟩ | ⟨rfl, hql⟩
    · obtain ⟨r, m, next, hrm, hn, hsep, W, hV, hns, heq⟩ := hqm
      obtain ⟨next', hpre', hr', hg'⟩ := hmid _ hrm
      dsimp only at hpre' hr' hg'
      subst hpre' hr' hg'
      have hnn : next' = next := by
        have := hnext next' _ _ _ rfl
        rw [hn] at this
        exact (Option.some.inj this).symm
      subst hnn
      simp only [QueryPre.commitsBefore] at hcnt
      have hcsk1 : (commits pre)[i + 1]? =
          (commits (listedHistory V hash perm L π))[i + 1]? :=
        commits_getElem?_of_prefix ((List.prefix_append _ _).trans hpre) (by omega)
      simp only [QueryPoint.Passes]
      rw [listedO_congr hcsk1, laneO_congr hcsk1, listedO_congr hcsk, foldedWord_congr _ _ hcsk]
      exact ⟨hsep, W, hV, hns, heq⟩
    · obtain ⟨hpre', hr', hg'⟩ := hfin rfl
      subst hpre' hr' hg'
      simp only [QueryPoint.Passes]
      rw [listedO_congr hcsk, foldedWord_congr _ _ hcsk]
      exact hql

/-- **An event of a proof's challenge groups on a list without a collision is a group with a bad
end**: if the verifier accepts, through the list too, the list has no collision, and a group
without an opening has bad challenges or an unsupported member or residual passes a query group,
then a group of the history read through the list has a bad end. -/
theorem badEnd_of_event {hash : Bytes → Option Digest} {perm : KeccakState → Option KeccakState}
    {L : List Bytes} {π : Proof} (hacc : Accepted V hash perm π)
    (hl : Accepted V (listedTable V.prog hash L) perm π) (hcol : ¬ Collision V.prog hash L)
    (hev : BadGroup V hash perm L π ∨ ∃ i, QueryPassAt V hash perm L π i) :
    ∃ h₁ h₂, h₂ <+: listedHistory V hash perm L π ∧ Boundary h₁ ∧
      GroupEnd V.program h₁ h₂ ∧ BadEnd V h₁ h₂ := by
  by_cases hR : BadGroup V hash perm L π
  · obtain ⟨-, h₁, h₂, hp, hb, hg, hbc⟩ := hR
    exact ⟨h₁, h₂, hp, hb, hg, Or.inl hbc⟩
  obtain ⟨i, hq⟩ := hev.resolve_left hR
  obtain ⟨h₁, h₂, h1, h2, h3, h4⟩ := queryPassEnd_of_queryPass V hl hcol hq fun t ↦
    noBadOpened_of_noBad t fun h ↦ hR ⟨hacc, h⟩
  exact ⟨h₁, h₂, h1, h2, h3, Or.inr h4⟩

/-! ## The first bad end -/

omit [V.Facts] in
/-- **No group ends where it starts with a bad end.** -/
theorem not_badEnd_self (h : List Ev) : ¬ BadEnd V h h := by
  rintro (⟨-, -, h₀, -, -, hD, hD'⟩ | ⟨q, -, -, l, g, he, hfr, -⟩)
  · simp at hD'
    exact hD' hD
  · have hl : l = [] := by simpa using he
    subst hl
    obtain ⟨rows, hrows⟩ := Density.mustOpen_queryFrag _ _ _ [] g hfr
    simp at hrows

omit [V.Facts] in
/-- **The first group with a bad end starts where the doom holds and ends where it does not.** -/
theorem doom_escape_of_bad {H : List Ev}
    (hex : ∃ h₁ h₂, h₂ <+: H ∧ Boundary h₁ ∧ GroupEnd V.program h₁ h₂ ∧
      BadEnd V h₁ h₂) :
    ∃ h₁ h₂, h₂ <+: H ∧ Boundary h₁ ∧ GroupEnd V.program h₁ h₂ ∧
      ProofDoom V h₁ ∧ ¬ ProofDoom V h₂ := by
  classical
  have hP : ∃ n, ∃ h₁ h₂, h₂ <+: H ∧ h₂.length = n ∧ Boundary h₁ ∧
      GroupEnd V.program h₁ h₂ ∧ BadEnd V h₁ h₂ := by
    obtain ⟨h₁, h₂, h1, h2, h3, h4⟩ := hex
    exact ⟨_, h₁, h₂, h1, rfl, h2, h3, h4⟩
  obtain ⟨h₁, h₂, hp, hlen, hb, hg, hbad⟩ := Nat.find_spec hP
  refine ⟨h₁, h₂, hp, hb, hg, ?_, fun hD ↦ hD ⟨h₁, h₂, List.prefix_refl _, hb, hg, hbad⟩⟩
  rintro ⟨a, c, hc, ha, hga, hbad'⟩
  have hc2 : c <+: h₂ := hc.trans hg.1
  have hle : c.length ≤ h₂.length := hc2.length_le
  rcases Nat.lt_or_ge c.length h₂.length with hlt | hge
  · exact absurd (Nat.find_min hP (hlen ▸ hlt)) (not_not.mpr ⟨a, c, hc2.trans hp, rfl, ha, hga, hbad'⟩)
  · have hc1 : c = h₂ := hc2.eq_of_length (by omega)
    subst hc1
    have h12 : h₁ = c := hg.1.eq_of_length (le_antisymm hg.1.length_le hc.length_le)
    subst h12
    exact not_badEnd_self V h₁ hbad

end
end Recursion

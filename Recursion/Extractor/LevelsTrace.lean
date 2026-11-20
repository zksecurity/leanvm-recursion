/-
  Recursion.Extractor.LevelsTrace

  A run of the WHIR levels to their end, cut at every level's points: where its query node is, where
  it is at a prover move, and its doom there on every history alike up to the committed words.
-/

module

public import Recursion.Extractor.LevelSpec

/-!
# The levels' run, level by level

Let the levels from level `i` run to their end along `l` (`whirLevelsT … .after l = ret ()`), every
level folding at least one variable. Then (`levelsTrace`) the walk of the levels finds their values
`ms` and `f` (`walkOpening`), and there are positions (`LevelPos`), for level `k` from the first:
`b k` the end of its fold rounds, and for a level with a next commitment `m k`, `oz k` after its
commitment and its out-of-domain point; `g k` after its proof of work and `e k` at the end of its
query group; with (`LevelsTrace`):

* the order `b k < m k ≤ oz k < g k < e k < b (k + 1)`;
* the only query nodes, those of the query groups, strictly between `g k` and `e k`, opening
  commitment `i + k` at the group's positions;
* prover moves at `b k`, `oz k` and `e k`, a commitment ending the history at `m k` and a proof of
  work at `g k`;
* the doom of the levels' specification at these points on every history alike to `l` up to the
  committed words (`LevelsDoom`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open Recursion.Density
open VerifierProgram

@[expose] public section

/-! ## Positions -/

/-- **Positions in a run of the levels**, for level `k` from the first: the end of its fold rounds
`b`, after its commitment `m`, after its out-of-domain point `oz`, after its proof of work `g`, the
end of its query group `e`, and the number `pre` of fold challenges before it. -/
structure LevelPos where
  /-- The end of the fold rounds. -/
  b : ℕ → ℕ
  /-- After the next commitment. -/
  m : ℕ → ℕ
  /-- After the out-of-domain point. -/
  oz : ℕ → ℕ
  /-- After the proof of work. -/
  g : ℕ → ℕ
  /-- The end of the query group. -/
  e : ℕ → ℕ
  /-- The fold challenges before the level. -/
  pre : ℕ → ℕ

/-- The positions of a first level, then those of the next levels after `d` events and `f` fold
challenges. -/
def LevelPos.cons (b m oz g e d f : ℕ) (T : LevelPos) : LevelPos where
  b k := match k with | 0 => b | k + 1 => d + T.b k
  m k := match k with | 0 => m | k + 1 => d + T.m k
  oz k := match k with | 0 => oz | k + 1 => d + T.oz k
  g k := match k with | 0 => g | k + 1 => d + T.g k
  e k := match k with | 0 => e | k + 1 => d + T.e k
  pre k := match k with | 0 => 0 | k + 1 => f + T.pre k

/-- The values of level `k`: those of a level with a next commitment, or the last level's. -/
def levelR (ms : List ((WhirStateT × List E) × MidValues))
    (f : (WhirStateT × List E) × FinValues) (k : ℕ) : WhirStateT × List E :=
  if h : k < ms.length then ms[k].1 else f.1

/-- The query positions of level `k`. -/
def levelQs (ms : List ((WhirStateT × List E) × MidValues))
    (f : (WhirStateT × List E) × FinValues) (k : ℕ) : List ℕ :=
  if h : k < ms.length then ms[k].2.qs else f.2.qs

/-! ## The facts -/

variable {μ ℓ₀ : ℕ} {w : List E → E} {codes : ℕ → LevelCode} {εmax : ENNReal}

/-- **The doom of the levels' specification `S`** from level `i` along `l'`, at the positions `T`,
with the values `ms` and `f`, the levels having `pre` fold challenges before them. -/
structure LevelsDoom (μ ℓ₀ : ℕ) (w : List E → E) (codes : ℕ → LevelCode) (i pre : ℕ)
    (levels : List Whir.Level) (ms : List ((WhirStateT × List E) × MidValues))
    (f : (WhirStateT × List E) × FinValues) (T : LevelPos) (D : List Ev → Prop) (h₀ l' : List Ev) :
    Prop where
  b : ∀ k ≤ ms.length, ∀ lv, levels[k]? = some lv → D (l'.take (T.b k)) →
    AfterFold μ ℓ₀ w (i + k) (codes (i + k)) lv.fold (pre + T.pre k) (levelR ms f k)
      (commits (h₀ ++ l'.take (T.b k)))
  m : ∀ k (hk : k < ms.length) lv nx, levels[k]? = some lv → levels[k + 1]? = some nx →
    (D (l'.take (T.m k)) ↔ MidC μ ℓ₀ w (i + k) (codes (i + k)) (codes (i + k + 1)) lv.fold
      nx.fold (pre + T.pre k) ms[k].1 (commits (h₀ ++ l'.take (T.m k))))
  oz : ∀ k (hk : k < ms.length) lv nx, levels[k]? = some lv → levels[k + 1]? = some nx →
    (D (l'.take (T.oz k)) ↔ OodC μ ℓ₀ w (i + k) (codes (i + k)) (codes (i + k + 1)) lv.fold
      nx.fold (pre + T.pre k) ms[k].1 ms[k].2.z (commits (h₀ ++ l'.take (T.oz k))))
  g : ∀ k (hk : k < ms.length) lv nx, levels[k]? = some lv → levels[k + 1]? = some nx →
    (D (l'.take (T.g k)) ↔ QuadOK ms[k].2.hy ms[k].2.y ∧ OodC μ ℓ₀ w (i + k) (codes (i + k))
      (codes (i + k + 1)) lv.fold nx.fold (pre + T.pre k) ms[k].1 ms[k].2.z
      (commits (h₀ ++ l'.take (T.g k))))
  e : ∀ k (hk : k < ms.length) lv nx, levels[k]? = some lv → levels[k + 1]? = some nx →
    (D (l'.take (T.e k)) ↔ GlueC μ ℓ₀ w (i + k) (codes (i + k)) (codes (i + k + 1)) lv.fold
      nx.fold (pre + T.pre k) ms[k].1 ms[k].2.z ms[k].2.y ms[k].2.hy
      (ms[k].2.qs, ms[k].2.lam, ms[k].2.rows) (commits (h₀ ++ l'.take (T.e k))))
  finG : ∀ lv, levels[ms.length]? = some lv →
    (D (l'.take (T.g ms.length)) ↔ f.2.residual.length = 2 ^ (μ - f.1.1.folds.length) ∧
      AfterFold μ ℓ₀ w (i + ms.length) (codes (i + ms.length)) lv.fold (pre + T.pre ms.length) f.1
        (commits (h₀ ++ l'.take (T.g ms.length))))
  finE : ∀ lv, levels[ms.length]? = some lv →
    (D (l'.take (T.e ms.length)) ↔ GlueFinC μ ℓ₀ w (i + ms.length) (codes (i + ms.length))
      lv.fold (pre + T.pre ms.length) f.1 f.2.residual (f.2.qs, f.2.lam, f.2.rows)
      (commits (h₀ ++ l'.take (T.e ms.length))))

/-- **A run of the levels, cut at its levels' points.** -/
structure LevelsTrace (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) (codes : ℕ → LevelCode)
    (εmax : ENNReal) (i : ℕ) (levels : List Whir.Level)
    (s : WhirStateT) (l : List Ev) (ms : List ((WhirStateT × List E) × MidValues))
    (f : (WhirStateT × List E) × FinValues) (T : LevelPos) : Prop where
  walk : walkOpening μ i levels s l = some (ms, f)
  len : ms.length + 1 = levels.length
  ordB : ∀ k ≤ ms.length, 0 < T.b k ∧ T.b k < T.g k ∧ T.g k < T.e k ∧ T.e k ≤ l.length
  ordM : ∀ k < ms.length, T.b k < T.m k ∧ T.m k ≤ T.oz k ∧ T.oz k < T.g k
  ordE : ∀ k < ms.length, T.e k < T.b (k + 1)
  query : ∀ n j ps (kk : List (List K) → VerifierProgram Unit),
    (whirLevelsT μ ℓ₀ w i levels s).after (l.take n) = some (.query j ps kk) →
      ∃ k ≤ ms.length, j = i + k ∧ T.g k < n ∧ n < T.e k ∧ ps = levelQs ms f k
  moveB : ∀ k ≤ ms.length, ∃ q, (whirLevelsT μ ℓ₀ w i levels s).after (l.take (T.b k)) =
    some q ∧ MoveNode q
  moveE : ∀ k ≤ ms.length, ∃ q, (whirLevelsT μ ℓ₀ w i levels s).after (l.take (T.e k)) =
    some q ∧ MoveNode q
  moveOz : ∀ k < ms.length, ∃ q, (whirLevelsT μ ℓ₀ w i levels s).after (l.take (T.oz k)) =
    some q ∧ MoveNode q
  lastM : ∀ k < ms.length, ∃ ht wd W, l[T.m k - 1]? = some (.commit ht wd W)
  lastG : ∀ k ≤ ms.length, l[T.g k - 1]? = some (.grind Whir.queryGrindingBits)
  doom : ∀ (pre : ℕ) (hA : LadderArith μ codes i pre levels) (hε : levelEps codes i levels ≤ εmax),
    s.folds.length = pre → ∀ h₀ l', SameH l' l →
      LevelsDoom μ ℓ₀ w codes i pre levels ms f T
        ((levelsSpec hw hℓ₀ levels i pre hA hε s).D h₀) h₀ l'
  qsLen : ∀ k ≤ ms.length, ∀ lv, levels[k]? = some lv → (levelQs ms f k).length ≤ lv.queries
  commitsGE : ∀ k ≤ ms.length, commits (l.take (T.e k)) = commits (l.take (T.g k))

/-! ## Lists -/

theorem take_of_eq_append {l a b : List Ev} {n : ℕ} (h : l = a ++ b) (hn : n = a.length) :
    l.take n = a := by
  subst h hn; exact List.take_left' rfl

theorem take_append_add (a b : List Ev) (n : ℕ) : (a ++ b).take (a.length + n) = a ++ b.take n := by
  simp [List.take_append]

theorem take_eq_append_inv {a b y : List Ev} {n : ℕ} (h : (a ++ b).take n = a ++ y) :
    y = b.take (n - a.length) ∧ a.length ≤ n := by
  rw [List.take_append] at h
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_take] at hl
  have hn : a.length ≤ n := by
    by_contra hc
    have : (b.take (n - a.length)).length = 0 := by simp; omega
    omega
  rw [List.take_of_length_le hn] at h
  exact ⟨(List.append_cancel_left h).symm, hn⟩

theorem getElem?_of_eq_append {l a b : List Ev} {x : Ev} (h : l = a ++ [x] ++ b) :
    l[(a ++ [x]).length - 1]? = some x := by
  subst h; simp

theorem getElem?_append_add {a b : List Ev} {n : ℕ} (hn : 1 ≤ n) :
    (a ++ b)[a.length + n - 1]? = b[n - 1]? := by
  rw [show a.length + n - 1 = a.length + (n - 1) by omega, List.getElem?_append_right (by omega)]
  simp

theorem levelR_zero (x : (WhirStateT × List E) × MidValues) (ms) (f : (WhirStateT × List E) × FinValues) :
    levelR (x :: ms) f 0 = x.1 := by simp [levelR]

theorem levelR_succ (x : (WhirStateT × List E) × MidValues) (ms) (f : (WhirStateT × List E) × FinValues)
    (k : ℕ) : levelR (x :: ms) f (k + 1) = levelR ms f k := by
  simp [levelR]

theorem levelQs_succ (x : (WhirStateT × List E) × MidValues) (ms) (f : (WhirStateT × List E) × FinValues)
    (k : ℕ) : levelQs (x :: ms) f (k + 1) = levelQs ms f k := by
  simp [levelQs]

theorem take_ne_nil {l : List Ev} {n : ℕ} (hn : 0 < n) (hl : n ≤ l.length) : l.take n ≠ [] := by
  intro h
  rw [List.take_eq_nil_iff] at h
  rcases h with h | rfl
  · omega
  · simp at hl; omega

/-! ## The run of the levels -/

theorem foldRoundsT_ne_ret {n : ℕ} (hn : 1 ≤ n) (s : WhirStateT) (lf : List E)
    (a : WhirStateT × List E) : foldRoundsT n s lf ≠ .ret a := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro h
  simp only [foldRoundsT, bind_eq, sampleChallenge, VerifierProgram.bind] at h
  cases h

theorem glueMid_folds (μ i : ℕ) (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E)
    (qs : List ℕ) (lam : E) (rows : List (List K)) (hq : List E) :
    (glueMid μ i r z y hy qs lam rows hq).folds = r.1.folds := rfl

theorem midProg_after_next {i : ℕ} {level next : Whir.Level} {rest : List Whir.Level}
    {s : WhirStateT} {lf : List Ev} {r : WhirStateT × List E} {m : MidValues}
    (hf : (foldRoundsT level.fold s []).after lf = some (.ret r)) (run : MidRun μ i level next r m)
    (hm : (midStep μ i level next r).after run.events = some (.ret m)) (y : List Ev) :
    (whirLevelsT μ ℓ₀ w i (level :: next :: rest) s).after (lf ++ run.events ++ y) =
      (whirLevelsT μ ℓ₀ w (i + 1) (next :: rest)
        (glueMid μ i r m.z m.y m.hy m.qs m.lam m.rows m.hq)).after y := by
  rw [whirLevels_mid, midProg, List.append_assoc, after_bind_append _ hf, midTail_eq,
    after_bind_append _ hm]

/-- A group without a prover move commits nothing. -/
theorem commits_of_noMoves {α : Type} {p q : VerifierProgram α} (hp : NoMoves p) :
    ∀ {l : List Ev}, p.after l = some q → commits l = [] := by
  intro l
  induction l generalizing p with
  | nil => intro _; rfl
  | cons e es ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | sample hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      simpa [commits] using ih (hk _) h
    | query hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      simpa [commits] using ih (hk _) h

/-- **The levels' run, cut at its levels' points.** -/
theorem levelsTrace (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) (codes : ℕ → LevelCode)
    (εmax : ENNReal) : ∀ (levels : List Whir.Level) (i : ℕ) (s : WhirStateT) (l : List Ev),
      (∀ lv ∈ levels, 1 ≤ lv.fold) → (whirLevelsT μ ℓ₀ w i levels s).after l = some (.ret ()) →
      ∃ ms f T, LevelsTrace hw hℓ₀ codes εmax i levels s l ms f T
  | [], _, _, l, _, h => by
    rcases l with _ | ⟨e, _⟩
    · simp [whirLevelsT, VerifierProgram.after] at h
    · cases e <;> simp [whirLevelsT, VerifierProgram.after] at h
  | [level], i, s, l, hfold, h => by
    have hacc := h
    rw [whirLevels_fin] at h
    obtain ⟨r, lf, n₁, rfl, hf, h2⟩ := after_bind_eq_ret _ _ _ h
    rw [finTail_eq] at h2
    obtain ⟨fv, l₂, n₂, rfl, h3, -⟩ := after_bind_eq_ret _ _ _ h2
    obtain ⟨run, rfl⟩ := finRun_of_retSplit (retSplit_of_after _ _ n₂ h3)
    have hlf : lf ≠ [] := ne_nil_of_after_ret hf
      (foldRoundsT_ne_ret (hfold level (by simp)) s [])
    have hlq : run.lq ≠ [] := ne_nil_of_after_ret run.hq (queryFrag_ne_ret _ _ _)
    have hl : lf ++ (run.events ++ n₂) = lf ++ (run.lres ++ ([run.eg] ++ run.lq)) ++ n₂ := by
      simp [FinRun.events]
    refine ⟨[], (r, fv), ⟨fun _ ↦ lf.length, fun _ ↦ 0, fun _ ↦ 0,
      fun _ ↦ (lf ++ run.lres ++ [run.eg]).length,
      fun _ ↦ (lf ++ run.lres ++ [run.eg] ++ run.lq).length, fun _ ↦ 0⟩, ⟨?_, rfl, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp only [walkOpening, retSplit_of_after _ _ _ hf, retSplit_of_after _ _ _ h3]
    · intro k hk
      have hpos := List.length_pos_iff.2 hlf
      have hq := List.length_pos_iff.2 hlq
      simp only [FinRun.events, List.length_append, List.length_singleton]
      omega
    · intro k hk; simp at hk
    · intro k hk; simp at hk
    · intro n j ps kk hn
      have hnl : n ≤ (lf ++ (run.events ++ n₂)).length := by
        by_contra hc
        rw [List.take_of_length_le (by omega), hacc] at hn
        cases hn
      have := finProg_query hf run (t := (lf ++ (run.events ++ n₂)).drop n) (x := n₂) (by
        rw [List.take_append_drop]; simp) hn
      obtain ⟨rfl, rfl, h1, h2⟩ := this
      rw [List.length_take_of_le hnl] at h1 h2
      exact ⟨0, le_rfl, rfl, h1, h2, by simp [levelQs]⟩
    · intro k _
      dsimp only
      rw [take_of_eq_append (a := lf) rfl rfl]
      exact finProg_after_b hf
    · intro k _
      dsimp only
      rw [take_of_eq_append hl (by simp)]
      exact finProg_after_e hf run
    · intro k hk; simp at hk
    · intro k hk; simp at hk
    · intro k _
      have := getElem?_of_eq_append (a := lf ++ run.lres) (x := run.eg) (b := run.lq ++ n₂)
        (l := lf ++ (run.events ++ n₂)) (by simp [FinRun.events])
      exact this.trans (congrArg some (grind_eq_ret run.hg))
    · intro pre hA hε hs h₀ l' hl'
      obtain ⟨lf', y, rfl, hlf', hy⟩ := sameH_append_iff.1 hl'.symm
      obtain ⟨ev', n₂', rfl, hev, -⟩ := sameH_append_iff.1 hy
      obtain ⟨run', rfl, hres, hq⟩ := run.sameH hev
      have hf' : (foldRoundsT level.fold s []).after lf' = some (.ret r) := by
        rw [← after_sameH hlf']; exact hf
      have hlen := hlf'.length_eq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk lv hlv hD
        simp only [List.length_nil, Nat.le_zero] at hk
        subst hk
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hlv
        subst hlv
        rw [show (lf' ++ (run'.events ++ n₂')).take lf.length = lf' from
          take_of_eq_append rfl hlen] at hD ⊢
        exact levelsSpec_fin_D_b hw hℓ₀ hf' hD
      · intro k hk; simp at hk
      · intro k hk; simp at hk
      · intro k hk; simp at hk
      · intro k hk; simp at hk
      · intro lv hlv
        simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at hlv
        subst hlv
        have ht : (lf' ++ (run'.events ++ n₂')).take (lf ++ run.lres ++ [run.eg]).length =
            lf' ++ (run'.lres ++ [run'.eg]) :=
          take_of_eq_append (b := run'.lq ++ n₂') (by simp [FinRun.events]) (by simp [hlen, hres])
        rw [ht]
        refine (levelsSpec_fin_D_g hw hℓ₀ hf' run' h₀).trans ?_
        simp only [List.append_assoc]
        exact Iff.rfl
      · intro lv hlv
        simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at hlv
        subst hlv
        have ht : (lf' ++ (run'.events ++ n₂')).take
            (lf ++ run.lres ++ [run.eg] ++ run.lq).length =
            lf' ++ (run'.lres ++ ([run'.eg] ++ run'.lq)) :=
          take_of_eq_append (b := n₂') (by simp [FinRun.events]) (by simp [hlen, hres, hq])
        rw [ht]
        refine (levelsSpec_fin_D_e hw hℓ₀ hf' run' h₀).trans ?_
        simp only [List.append_assoc]
        exact Iff.rfl
    · intro k hk lv hlv
      simp only [List.length_nil, Nat.le_zero] at hk
      subst hk
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hlv
      subst hlv
      simpa [levelQs] using length_queryFrag_le run.hq
    · intro k _
      dsimp only
      rw [take_of_eq_append (a := lf ++ (run.lres ++ ([run.eg] ++ run.lq))) (b := n₂)
          (by simp [FinRun.events]) (by simp),
        take_of_eq_append (a := lf ++ (run.lres ++ [run.eg])) (b := run.lq ++ n₂)
          (by simp [FinRun.events]) (by simp)]
      rw [show lf ++ (run.lres ++ ([run.eg] ++ run.lq)) = lf ++ (run.lres ++ [run.eg]) ++ run.lq
        by simp, Compile.commits_append, commits_of_noMoves (noMoves_queryFrag _ _ _) run.hq,
        List.append_nil]
  | level :: next :: rest, i, s, l, hfold, h => by
    have hacc := h
    rw [whirLevels_mid] at h
    obtain ⟨r, lf, n₁, rfl, hf, h2⟩ := after_bind_eq_ret _ _ _ h
    rw [midTail_eq] at h2
    obtain ⟨mv, l₂, n₂, rfl, h3, h4⟩ := after_bind_eq_ret _ _ _ h2
    obtain ⟨run, rfl⟩ := midRun_of_retSplit (retSplit_of_after _ _ n₂ h3)
    obtain ⟨ms, f, T, hT⟩ := levelsTrace hw hℓ₀ codes εmax (next :: rest) (i + 1) _ n₂
      (fun lv hlv ↦ hfold lv (List.mem_cons_of_mem _ hlv)) h4
    have hlf : lf ≠ [] := ne_nil_of_after_ret hf
      (foldRoundsT_ne_ret (hfold level (by simp)) s [])
    have hlq : run.lq ≠ [] := ne_nil_of_after_ret run.hq (queryFrag_ne_ret _ _ _)
    have hpos := List.length_pos_iff.2 hlf
    have hqpos := List.length_pos_iff.2 hlq
    have hl : lf ++ (run.events ++ n₂) = lf ++ run.events ++ n₂ := by simp
    have htake : ∀ x, (lf ++ (run.events ++ n₂)).take ((lf ++ run.events).length + x) =
        lf ++ run.events ++ n₂.take x := fun x ↦ by rw [hl, take_append_add]
    have hT0 := hT.ordB 0 (Nat.zero_le _)
    refine ⟨(r, mv) :: ms, f, LevelPos.cons lf.length (lf ++ [run.ec]).length
      (lf ++ [run.ec] ++ run.lz).length
      (lf ++ [run.ec] ++ run.lz ++ run.ly ++ run.lhy ++ [run.eg]).length
      (lf ++ [run.ec] ++ run.lz ++ run.ly ++ run.lhy ++ [run.eg] ++ run.lq).length
      (lf ++ run.events).length level.fold T, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_⟩⟩
    · simp only [walkOpening, retSplit_of_after _ _ _ hf, retSplit_of_after _ _ _ h3, hT.walk,
        Option.map_some]
    · simp [hT.len]
    · intro k hk
      rcases k with _ | k
      · simp only [LevelPos.cons, MidRun.events, List.length_append, List.length_singleton]
        omega
      · have := hT.ordB k (by simpa using hk)
        simp only [LevelPos.cons, List.length_append]
        omega
    · intro k hk
      rcases k with _ | k
      · simp only [LevelPos.cons, List.length_append, List.length_singleton]
        omega
      · have := hT.ordM k (by simpa using hk)
        simp only [LevelPos.cons]
        omega
    · intro k hk
      rcases k with _ | k
      · simp only [LevelPos.cons, MidRun.events, List.length_append, List.length_singleton]
        omega
      · have := hT.ordE k (by simpa using hk)
        simp only [LevelPos.cons]
        omega
    · intro n j ps kk hn
      have hnl : n ≤ (lf ++ (run.events ++ n₂)).length := by
        by_contra hc
        rw [List.take_of_length_le (by omega), hacc] at hn
        cases hn
      rcases midProg_query hf run (t := (lf ++ (run.events ++ n₂)).drop n) (x := n₂) (by
          rw [List.take_append_drop]; simp) hn with ⟨rfl, rfl, h1, h2⟩ | ⟨y', hy', hq'⟩
      · rw [List.length_take_of_le hnl] at h1 h2
        exact ⟨0, Nat.zero_le _, rfl, h1, h2, by simp [levelQs]⟩
      · rw [hl] at hy'
        obtain ⟨rfl, hdn⟩ := take_eq_append_inv hy'
        obtain ⟨k, hk, rfl, h1, h2, rfl⟩ := hT.query _ j ps kk hq'
        refine ⟨k + 1, by simpa using hk, by omega, ?_, ?_, (levelQs_succ _ _ _ _).symm⟩
        · simp only [LevelPos.cons]; omega
        · simp only [LevelPos.cons]; omega
    · intro k hk
      rcases k with _ | k
      · dsimp only [LevelPos.cons]
        rw [take_of_eq_append (a := lf) rfl rfl]
        exact midProg_after_b hf
      · dsimp only [LevelPos.cons]
        rw [htake, midProg_after_next hf run h3]
        exact hT.moveB k (by simpa using hk)
    · intro k hk
      rcases k with _ | k
      · dsimp only [LevelPos.cons]
        rw [take_of_eq_append (a := lf ++ ([run.ec] ++ (run.lz ++ (run.ly ++ (run.lhy ++
          ([run.eg] ++ run.lq)))))) (b := run.lhq ++ n₂) (by simp [MidRun.events]) (by simp)]
        exact midProg_after_e hf run
      · dsimp only [LevelPos.cons]
        rw [htake, midProg_after_next hf run h3]
        exact hT.moveE k (by simpa using hk)
    · intro k hk
      rcases k with _ | k
      · dsimp only [LevelPos.cons]
        rw [take_of_eq_append (a := lf ++ ([run.ec] ++ run.lz))
          (b := run.ly ++ run.lhy ++ [run.eg] ++ run.lq ++ run.lhq ++ n₂)
          (by simp [MidRun.events]) (by simp)]
        exact midProg_after_oz hf run
      · dsimp only [LevelPos.cons]
        rw [htake, midProg_after_next hf run h3]
        exact hT.moveOz k (by simpa using hk)
    · intro k hk
      rcases k with _ | k
      · obtain ⟨W, hW⟩ := commit_of_readCommitment run.hc
        have := getElem?_of_eq_append (a := lf) (x := run.ec)
          (b := run.lz ++ run.ly ++ run.lhy ++ [run.eg] ++ run.lq ++ run.lhq ++ n₂)
          (l := lf ++ (run.events ++ n₂)) (by simp [MidRun.events])
        exact ⟨_, _, W, this.trans (congrArg some hW)⟩
      · have hm := hT.ordM k (by simpa using hk)
        have hb := hT.ordB k (by simp at hk; omega)
        dsimp only [LevelPos.cons]
        rw [hl, getElem?_append_add (by omega)]
        exact hT.lastM k (by simpa using hk)
    · intro k hk
      rcases k with _ | k
      · have := getElem?_of_eq_append (a := lf ++ [run.ec] ++ run.lz ++ run.ly ++ run.lhy)
          (x := run.eg) (b := run.lq ++ run.lhq ++ n₂)
          (l := lf ++ (run.events ++ n₂)) (by simp [MidRun.events])
        exact this.trans (congrArg some (grind_eq_ret run.hg))
      · have hb := hT.ordB k (by simpa using hk)
        dsimp only [LevelPos.cons]
        rw [hl, getElem?_append_add (by omega)]
        exact hT.lastG k (by simpa using hk)
    · intro pre hA hε hs h₀ l' hl'
      obtain ⟨lf', y, rfl, hlf', hy⟩ := sameH_append_iff.1 hl'.symm
      obtain ⟨ev', n₂', rfl, hev, hn₂⟩ := sameH_append_iff.1 hy
      obtain ⟨run', rfl, -, hz, hy1, hhy, hq, hhq⟩ := run.sameH hev
      have hf' : (foldRoundsT level.fold s []).after lf' = some (.ret r) := by
        rw [← after_sameH hlf']; exact hf
      have hlen := hlf'.length_eq
      have hn₂len := hn₂.length_eq
      have hd' : (lf' ++ run'.events).length = (lf ++ run.events).length := by
        simp [MidRun.events, hlen, hz, hy1, hhy, hq, hhq]
      have htake' : ∀ x, (lf' ++ (run'.events ++ n₂')).take ((lf ++ run.events).length + x) =
          lf' ++ run'.events ++ n₂'.take x := fun x ↦ by
        rw [← hd', ← List.append_assoc, take_append_add]
      have hfolds : (glueMid μ i r mv.z mv.y mv.hy mv.qs mv.lam mv.rows mv.hq).folds.length =
          pre + level.fold := by
        rw [glueMid_folds, folds_foldRoundsT _ _ _ _ hf, hs]
      have hε' : levelEps codes (i + 1) (next :: rest) ≤ εmax :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hε)
      have hD' := hT.doom (pre + level.fold) hA.2.2.2.2 hε' hfolds (h₀ ++ lf' ++ run'.events) n₂'
        hn₂.symm
      have hnext : ∀ x, x ≠ [] → ((levelsSpec hw hℓ₀ (level :: next :: rest) i pre hA hε s).D h₀
          (lf' ++ run'.events ++ x) ↔ (levelsSpec hw hℓ₀ (next :: rest) (i + 1) (pre + level.fold)
            hA.2.2.2.2 hε' (glueMid μ i r mv.z mv.y mv.hy mv.qs mv.lam mv.rows mv.hq)).D
              (h₀ ++ lf' ++ run'.events) x) :=
        fun x hx ↦ levelsSpec_D_next hw hℓ₀ hf' run' hA.2.2.2.2 hε' h₀ hx
      have hne : ∀ x, 0 < x → x ≤ n₂.length → n₂'.take x ≠ [] :=
        fun x h1 h2 ↦ take_ne_nil h1 (by omega)
      have hidx : ∀ k, i + (k + 1) = i + 1 + k := fun k ↦ by omega
      have hpre : ∀ k, pre + (level.fold + T.pre k) = pre + level.fold + T.pre k :=
        fun k ↦ by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk lv hlv hD
        rcases k with _ | k
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hlv
          subst hlv
          dsimp only [LevelPos.cons] at hD ⊢
          rw [show (lf' ++ (run'.events ++ n₂')).take lf.length = lf' from
            take_of_eq_append rfl hlen] at hD ⊢
          exact levelsSpec_D_b hw hℓ₀ hf' hD
        · have hk' : k ≤ ms.length := by simpa using hk
          have hb := hT.ordB k hk'
          dsimp only [LevelPos.cons] at hD ⊢
          rw [htake'] at hD ⊢
          rw [hnext _ (hne _ hb.1 (by omega))] at hD
          have := hD'.b k hk' lv (by simpa using hlv) hD
          rw [hidx k, hpre k, levelR_succ]
          simpa only [List.append_assoc] using this
      · intro k hk lv nx hlv hnx
        rcases k with _ | k
        · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ]
            at hlv hnx
          subst hlv hnx
          dsimp only [LevelPos.cons]
          rw [take_of_eq_append (a := lf' ++ [run'.ec]) (b := run'.lz ++ run'.ly ++ run'.lhy ++
            [run'.eg] ++ run'.lq ++ run'.lhq ++ n₂') (by simp [MidRun.events]) (by simp [hlen])]
          exact (levelsSpec_D_m hw hℓ₀ hs hf' run' h₀).trans (by simp only [List.append_assoc]; exact Iff.rfl)
        · have hk' : k < ms.length := by simpa using hk
          have hb := hT.ordB k hk'.le
          have hm := hT.ordM k hk'
          dsimp only [LevelPos.cons]
          rw [htake', hnext _ (hne _ (by omega) (by omega)),
            hD'.m k hk' lv nx (by simpa using hlv) (by simpa using hnx), hidx k, hpre k]
          simp only [List.append_assoc]
          exact Iff.rfl
      · intro k hk lv nx hlv hnx
        rcases k with _ | k
        · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ]
            at hlv hnx
          subst hlv hnx
          dsimp only [LevelPos.cons]
          rw [take_of_eq_append (a := lf' ++ ([run'.ec] ++ run'.lz)) (b := run'.ly ++ run'.lhy ++
            [run'.eg] ++ run'.lq ++ run'.lhq ++ n₂') (by simp [MidRun.events]) (by simp [hlen, hz])]
          exact (levelsSpec_D_oz hw hℓ₀ hs hf' run' h₀).trans
            (by simp only [List.append_assoc]; exact Iff.rfl)
        · have hk' : k < ms.length := by simpa using hk
          have hb := hT.ordB k hk'.le
          have hm := hT.ordM k hk'
          dsimp only [LevelPos.cons]
          rw [htake', hnext _ (hne _ (by omega) (by omega)),
            hD'.oz k hk' lv nx (by simpa using hlv) (by simpa using hnx), hidx k, hpre k]
          simp only [List.append_assoc]
          exact Iff.rfl
      · intro k hk lv nx hlv hnx
        rcases k with _ | k
        · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ]
            at hlv hnx
          subst hlv hnx
          dsimp only [LevelPos.cons]
          rw [take_of_eq_append (a := lf' ++ ([run'.ec] ++ (run'.lz ++ (run'.ly ++ (run'.lhy ++
            [run'.eg]))))) (b := run'.lq ++ run'.lhq ++ n₂') (by simp [MidRun.events])
            (by simp [hlen, hz, hy1, hhy])]
          exact (levelsSpec_D_g hw hℓ₀ hf' run' h₀).trans
            (by simp only [List.append_assoc]; exact Iff.rfl)
        · have hk' : k < ms.length := by simpa using hk
          have hb := hT.ordB k hk'.le
          dsimp only [LevelPos.cons]
          rw [htake', hnext _ (hne _ (by omega) (by omega)),
            hD'.g k hk' lv nx (by simpa using hlv) (by simpa using hnx), hidx k, hpre k]
          simp only [List.append_assoc]
          exact Iff.rfl
      · intro k hk lv nx hlv hnx
        rcases k with _ | k
        · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ]
            at hlv hnx
          subst hlv hnx
          dsimp only [LevelPos.cons]
          rw [take_of_eq_append (a := lf' ++ ([run'.ec] ++ (run'.lz ++ (run'.ly ++ (run'.lhy ++
            ([run'.eg] ++ run'.lq)))))) (b := run'.lhq ++ n₂') (by simp [MidRun.events])
            (by simp [hlen, hz, hy1, hhy, hq])]
          exact (levelsSpec_D_e hw hℓ₀ hf' run' h₀).trans
            (by simp only [List.append_assoc]; exact Iff.rfl)
        · have hk' : k < ms.length := by simpa using hk
          have hb := hT.ordB k hk'.le
          dsimp only [LevelPos.cons]
          rw [htake', hnext _ (hne _ (by omega) (by omega)),
            hD'.e k hk' lv nx (by simpa using hlv) (by simpa using hnx), hidx k, hpre k]
          simp only [List.append_assoc]
          exact Iff.rfl
      · intro lv hlv
        have hb := hT.ordB ms.length le_rfl
        simp only [List.length_cons] at hlv ⊢
        dsimp only [LevelPos.cons]
        rw [htake', hnext _ (hne _ (by omega) (by omega)),
          hD'.finG lv (by simpa using hlv), hidx ms.length, hpre ms.length]
        simp only [List.append_assoc]
      · intro lv hlv
        have hb := hT.ordB ms.length le_rfl
        simp only [List.length_cons] at hlv ⊢
        dsimp only [LevelPos.cons]
        rw [htake', hnext _ (hne _ (by omega) (by omega)),
          hD'.finE lv (by simpa using hlv), hidx ms.length, hpre ms.length]
        simp only [List.append_assoc]
    · intro k hk lv hlv
      rcases k with _ | k
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hlv
        subst hlv
        simpa [levelQs] using length_queryFrag_le run.hq
      · rw [levelQs_succ]
        exact hT.qsLen k (by simpa using hk) lv (by simpa using hlv)
    · intro k hk
      rcases k with _ | k
      · dsimp only [LevelPos.cons]
        rw [take_of_eq_append (a := lf ++ ([run.ec] ++ (run.lz ++ (run.ly ++ (run.lhy ++
            ([run.eg] ++ run.lq)))))) (b := run.lhq ++ n₂) (by simp [MidRun.events]) (by simp),
          take_of_eq_append (a := lf ++ ([run.ec] ++ (run.lz ++ (run.ly ++ (run.lhy ++
            [run.eg]))))) (b := run.lq ++ run.lhq ++ n₂) (by simp [MidRun.events]) (by simp)]
        rw [show lf ++ ([run.ec] ++ (run.lz ++ (run.ly ++ (run.lhy ++ ([run.eg] ++ run.lq))))) =
          lf ++ ([run.ec] ++ (run.lz ++ (run.ly ++ (run.lhy ++ [run.eg])))) ++ run.lq by simp,
          Compile.commits_append, commits_of_noMoves (noMoves_queryFrag _ _ _) run.hq, List.append_nil]
      · dsimp only [LevelPos.cons]
        rw [htake, htake, Compile.commits_append (lf ++ run.events),
          Compile.commits_append (lf ++ run.events), hT.commitsGE k (by simpa using hk)]

end
end Recursion

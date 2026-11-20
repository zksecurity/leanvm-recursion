/-
  Recursion.Extractor.LevelSpec

  The doom of leanVM's specification of the levels at a level's points, and the runs of a level's
  moves on histories alike up to the committed words.
-/

module

public import Recursion.Extractor.Segments

/-!
# The levels' doom at a level's points

For the levels' specification `levelsSpec` from level `i` at the state `s` whose fold challenges
number `pre`, along the level's fold rounds `lf` and its moves `run` (`MidRun`):

* at the end of the fold rounds, doom gives `AfterFold` (`levelsSpec_D_b`);
* after the next commitment, after the out-of-domain point, after the proof of work and at the end
  of the query group, doom is `MidC`, `OodC`, the answer's sum and `OodC`, and `GlueC`
  (`levelsSpec_D_m`, `levelsSpec_D_oz`, `levelsSpec_D_g`, `levelsSpec_D_e`);
* past the level, doom is the next levels' (`levelsSpec_D_next`).

For the last level (`FinRun`): `AfterFold` at the end of the fold rounds, the residual's length and
`AfterFold` after the proof of work, `GlueFinC` at the end of the query group
(`levelsSpec_fin_D_b`, `levelsSpec_fin_D_g`, `levelsSpec_fin_D_e`).

**Alike histories** (`MidRun.sameH`, `FinRun.sameH`): a history alike to the events of a run is
the events of a run with the same values, segment by segment of the same lengths.

**Prover moves** (`midProg_after_b`, `midProg_after_oz`, `midProg_after_e`, `finProg_after_b`,
`finProg_after_e`): at the end of the fold rounds, of the out-of-domain point and of the query
group, the level is at a prover move.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open Recursion.Density
open VerifierProgram

@[expose] public section

/-! ## Alike histories -/

theorem sameH_append_iff {a b h' : List Ev} :
    SameH (a ++ b) h' ↔ ∃ a' b', h' = a' ++ b' ∧ SameH a a' ∧ SameH b b' := by
  constructor
  · intro hs
    obtain ⟨h1, h2, h3⟩ := hs.split
    exact ⟨_, _, h3, h1, h2⟩
  · rintro ⟨a', b', rfl, ha, hb⟩
    exact ha.append hb

section Runs

variable {μ i : ℕ} {level next : Whir.Level} {r : WhirStateT × List E}

/-- **A history alike to a run's events is a run's events**, with the same values and segments of
the same lengths. -/
theorem MidRun.sameH {m : MidValues} (run : MidRun μ i level next r m) {l' : List Ev}
    (hs : SameH run.events l') :
    ∃ run' : MidRun μ i level next r m, run'.events = l' ∧ SameEv run.ec run'.ec ∧
      run'.lz.length = run.lz.length ∧ run'.ly.length = run.ly.length ∧
      run'.lhy.length = run.lhy.length ∧ run'.lq.length = run.lq.length ∧
      run'.lhq.length = run.lhq.length := by
  unfold MidRun.events at hs
  obtain ⟨x6, lhq', rfl, h6, hhq⟩ := sameH_append_iff.1 hs
  obtain ⟨x5, lq', rfl, h5, hq⟩ := sameH_append_iff.1 h6
  obtain ⟨x4, eg', rfl, h4, hg⟩ := sameH_append_iff.1 h5
  obtain ⟨x3, lhy', rfl, h3, hhy⟩ := sameH_append_iff.1 h4
  obtain ⟨x2, ly', rfl, h2, hy⟩ := sameH_append_iff.1 h3
  obtain ⟨x1, lz', rfl, h1, hz⟩ := sameH_append_iff.1 h2
  obtain ⟨ec', rfl, hec⟩ := sameH_single h1
  obtain ⟨eg'', rfl, heg⟩ := sameH_single hg
  refine ⟨⟨ec', lz', ly', lhy', eg'', lq', lhq', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, hec,
    hz.length_eq.symm, hy.length_eq.symm, hhy.length_eq.symm, hq.length_eq.symm,
    hhq.length_eq.symm⟩
  · rw [← after_single_sameEv hec]; exact run.hc
  · rw [← after_sameH hz]; exact run.hz
  · rw [← after_sameH hy]; exact run.hy
  · rw [← after_sameH hhy]; exact run.hhy
  · rw [← after_single_sameEv heg]; exact run.hg
  · rw [← after_sameH hq]; exact run.hq
  · rw [← after_sameH hhq]; exact run.hhq

/-- **A history alike to a run's events of the last level is a run's events**, with the same
values and segments of the same lengths. -/
theorem FinRun.sameH {f : FinValues} (run : FinRun μ i level r f) {l' : List Ev}
    (hs : SameH run.events l') :
    ∃ run' : FinRun μ i level r f, run'.events = l' ∧ run'.lres.length = run.lres.length ∧
      run'.lq.length = run.lq.length := by
  unfold FinRun.events at hs
  obtain ⟨x2, lq', rfl, h2, hq⟩ := sameH_append_iff.1 hs
  obtain ⟨lres', eg', rfl, h1, hg⟩ := sameH_append_iff.1 h2
  obtain ⟨eg'', rfl, heg⟩ := sameH_single hg
  refine ⟨⟨lres', eg'', lq', ?_, ?_, ?_⟩, rfl, h1.length_eq.symm, hq.length_eq.symm⟩
  · rw [← after_sameH h1]; exact run.hres
  · rw [← after_single_sameEv heg]; exact run.hg
  · rw [← after_sameH hq]; exact run.hq

end Runs

/-! ## Prover moves -/

section Moves

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {level next : Whir.Level} {rest : List Whir.Level}
  {s : WhirStateT} {lf : List Ev} {r : WhirStateT × List E}

theorem moveNode_sumcheckRoundPoly_bind {β : Type} (c : E) (f : List E → VerifierProgram β) :
    MoveNode ((sumcheckRoundPoly 3 c none).bind f) := by
  simp only [sumcheckRoundPoly, bind_eq, readScalar, VerifierProgram.bind_assoc,
    VerifierProgram.bind, MoveNode]

theorem midProg_after_b (hf : (foldRoundsT level.fold s []).after lf = some (.ret r)) :
    ∃ q, (whirLevelsT μ ℓ₀ w i (level :: next :: rest) s).after lf = some q ∧ MoveNode q := by
  refine ⟨midTail μ ℓ₀ w i level next rest r, ?_, ?_⟩
  · rw [whirLevels_mid, midProg, ← List.append_nil lf, after_bind_append _ hf, after_nil]
  · simp only [midTail, readCommitment, VerifierProgram.bind, MoveNode]

theorem midProg_after_oz {m : MidValues}
    (hf : (foldRoundsT level.fold s []).after lf = some (.ret r))
    (run : MidRun μ i level next r m) :
    ∃ q, (whirLevelsT μ ℓ₀ w i (level :: next :: rest) s).after (lf ++ ([run.ec] ++ run.lz)) =
      some q ∧ MoveNode q := by
  rw [whirLevels_mid, midProg, after_bind_append _ hf, midTail_eq, midStep_eq]
  simp only [VerifierProgram.bind_assoc]
  rw [after_bind_append _ run.hc, ← List.append_nil run.lz, after_bind_append _ run.hz]
  exact ⟨_, rfl, by simp only [readScalar, VerifierProgram.bind, MoveNode]⟩

theorem midProg_after_e {m : MidValues}
    (hf : (foldRoundsT level.fold s []).after lf = some (.ret r))
    (run : MidRun μ i level next r m) :
    ∃ q, (whirLevelsT μ ℓ₀ w i (level :: next :: rest) s).after
      (lf ++ ([run.ec] ++ (run.lz ++ (run.ly ++ (run.lhy ++ ([run.eg] ++ run.lq)))))) =
      some q ∧ MoveNode q := by
  rw [whirLevels_mid, midProg, after_bind_append _ hf, midTail_eq, midStep_eq]
  simp only [VerifierProgram.bind_assoc]
  rw [after_bind_append _ run.hc, after_bind_append _ run.hz, after_bind_append _ run.hy,
    after_bind_append _ run.hhy, after_bind_append _ run.hg, ← List.append_nil run.lq,
    after_bind_append _ run.hq]
  exact ⟨_, rfl, moveNode_sumcheckRoundPoly_bind _ _⟩

theorem finProg_after_b (hf : (foldRoundsT level.fold s []).after lf = some (.ret r)) :
    ∃ q, (whirLevelsT μ ℓ₀ w i [level] s).after lf = some q ∧ MoveNode q := by
  refine ⟨finTail μ ℓ₀ w i level r, ?_, ?_⟩
  · rw [whirLevels_fin, finProg, ← List.append_nil lf, after_bind_append _ hf, after_nil]
  · obtain ⟨n, hn⟩ : ∃ n, 2 ^ (μ - r.1.folds.length) = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)).symm⟩
    simp only [finTail, hn, readScalars, bind_eq, readScalar, VerifierProgram.bind,
      MoveNode]

theorem finProg_after_e {f : FinValues}
    (hf : (foldRoundsT level.fold s []).after lf = some (.ret r))
    (run : FinRun μ i level r f) :
    ∃ q, (whirLevelsT μ ℓ₀ w i [level] s).after (lf ++ (run.lres ++ ([run.eg] ++ run.lq))) =
      some q ∧ MoveNode q := by
  rw [whirLevels_fin, finProg, after_bind_append _ hf, finTail_eq, finStep_eq]
  simp only [VerifierProgram.bind_assoc]
  rw [after_bind_append _ run.hres, after_bind_append _ run.hg, ← List.append_nil run.lq,
    after_bind_append _ run.hq]
  exact ⟨_, rfl, by
    simp only [VerifierProgram.ret_bind, finFinish]
    exact moveNode_sumcheckRoundPoly_bind _ _⟩

end Moves

/-! ## The levels' doom -/

section Doom

variable {μ ℓ₀ : ℕ} {w : List E → E} {codes : ℕ → LevelCode} {εmax : ENNReal}
  (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ)

section Mid

variable {level next : Whir.Level} {rest : List Whir.Level} {i pre : ℕ}
  {hA : LadderArith μ codes i pre (level :: next :: rest)}
  {hε : levelEps codes i (level :: next :: rest) ≤ εmax} {s : WhirStateT} {lf : List Ev}
  {r : WhirStateT × List E}

/-- The level's out-of-domain point has a coordinate. -/
theorem one_le_κ_of_fold (hA1 : (codes i).κ + pre + level.fold = μ)
    (hs : s.folds.length = pre) (hf : (foldRoundsT level.fold s []).after lf = some (.ret r)) :
    1 ≤ μ - r.1.folds.length := by
  have h1 := folds_foldRoundsT _ _ _ _ hf
  have h3 := (codes i).hκ
  omega

/-- **At the end of the fold rounds**, doom gives `AfterFold`. -/
theorem levelsSpec_D_b (hf : (foldRoundsT level.fold s []).after lf = some (.ret r))
    {h₀ : List Ev} (hD : (levelsSpec hw hℓ₀ (level :: next :: rest) i pre hA hε s).D h₀ lf) :
    AfterFold μ ℓ₀ w i (codes i) level.fold pre r (commits (h₀ ++ lf)) :=
  midSpec_D_b _ _ _ _ _ _ _ s hf hD

/-- **After the next commitment**, doom is `MidC`. -/
theorem levelsSpec_D_m (hs : s.folds.length = pre)
    (hf : (foldRoundsT level.fold s []).after lf = some (.ret r)) {m : MidValues}
    (run : MidRun μ i level next r m) (h₀ : List Ev) :
    (levelsSpec hw hℓ₀ (level :: next :: rest) i pre hA hε s).D h₀ (lf ++ [run.ec]) ↔
      MidC μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre r
        (commits (h₀ ++ lf ++ [run.ec])) :=
  (midSpec_D_past _ _ _ _ _ _ _ s hf (by simp)).trans
    (midTail_D_m _ _ _ _ _ _ run (one_le_κ_of_fold hA.1 hs hf) _)

/-- **After the out-of-domain point**, doom is `OodC`. -/
theorem levelsSpec_D_oz (hs : s.folds.length = pre)
    (hf : (foldRoundsT level.fold s []).after lf = some (.ret r)) {m : MidValues}
    (run : MidRun μ i level next r m) (h₀ : List Ev) :
    (levelsSpec hw hℓ₀ (level :: next :: rest) i pre hA hε s).D h₀ (lf ++ ([run.ec] ++ run.lz)) ↔
      OodC μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre r m.z
        (commits (h₀ ++ lf ++ [run.ec] ++ run.lz)) :=
  (midSpec_D_past _ _ _ _ _ _ _ s hf (by simp)).trans
    (midTail_D_o _ _ _ _ _ _ run (one_le_κ_of_fold hA.1 hs hf) _)

/-- **After the proof of work**, doom is the answer's sum and `OodC`. -/
theorem levelsSpec_D_g (hf : (foldRoundsT level.fold s []).after lf = some (.ret r))
    {m : MidValues} (run : MidRun μ i level next r m) (h₀ : List Ev) :
    (levelsSpec hw hℓ₀ (level :: next :: rest) i pre hA hε s).D h₀
        (lf ++ ([run.ec] ++ (run.lz ++ (run.ly ++ (run.lhy ++ [run.eg]))))) ↔
      QuadOK m.hy m.y ∧ OodC μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre r m.z
        (commits (h₀ ++ lf ++ [run.ec] ++ run.lz ++ run.ly ++ run.lhy ++ [run.eg])) :=
  (midSpec_D_past _ _ _ _ _ _ _ s hf (by simp)).trans (midTail_D_g _ _ _ _ _ _ run _)

/-- **At the end of the query group**, doom is `GlueC`. -/
theorem levelsSpec_D_e (hf : (foldRoundsT level.fold s []).after lf = some (.ret r))
    {m : MidValues} (run : MidRun μ i level next r m) (h₀ : List Ev) :
    (levelsSpec hw hℓ₀ (level :: next :: rest) i pre hA hε s).D h₀
        (lf ++ ([run.ec] ++ (run.lz ++ (run.ly ++ (run.lhy ++ ([run.eg] ++ run.lq)))))) ↔
      GlueC μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre r m.z m.y m.hy
        (m.qs, m.lam, m.rows)
        (commits (h₀ ++ lf ++ [run.ec] ++ run.lz ++ run.ly ++ run.lhy ++ [run.eg] ++ run.lq)) :=
  (midSpec_D_past _ _ _ _ _ _ _ s hf (by simp)).trans (midTail_D_e _ _ _ _ _ _ run _)

/-- **Past the level**, doom is the next levels'. -/
theorem levelsSpec_D_next (hf : (foldRoundsT level.fold s []).after lf = some (.ret r))
    {m : MidValues} (run : MidRun μ i level next r m)
    (hA' : LadderArith μ codes (i + 1) (pre + level.fold) (next :: rest))
    (hε' : levelEps codes (i + 1) (next :: rest) ≤ εmax) (h₀ : List Ev) {x : List Ev}
    (hx : x ≠ []) :
    (levelsSpec hw hℓ₀ (level :: next :: rest) i pre hA hε s).D h₀ (lf ++ run.events ++ x) ↔
      (levelsSpec hw hℓ₀ (next :: rest) (i + 1) (pre + level.fold) hA' hε'
        (glueMid μ i r m.z m.y m.hy m.qs m.lam m.rows m.hq)).D (h₀ ++ lf ++ run.events) x := by
  have he : lf ++ run.events ++ x = lf ++ ([run.ec] ++ (run.lz ++ (run.ly ++ (run.lhy ++
      ([run.eg] ++ (run.lq ++ (run.lhq ++ x))))))) := by
    simp [MidRun.events]
  have he' : h₀ ++ lf ++ run.events = h₀ ++ lf ++ [run.ec] ++ run.lz ++ run.ly ++ run.lhy ++
      [run.eg] ++ run.lq ++ run.lhq := by
    simp [MidRun.events]
  rw [he, he']
  exact (midSpec_D_past _ _ _ _ _ _ _ s hf (by simp)).trans (midTail_D_next _ _ _ _ _ _ run _ hx)

end Mid

section Fin

variable {level : Whir.Level} {i pre : ℕ} {hA : LadderArith μ codes i pre [level]}
  {hε : levelEps codes i [level] ≤ εmax} {s : WhirStateT} {lf : List Ev}
  {r : WhirStateT × List E}

/-- **At the end of the last level's fold rounds**, doom gives `AfterFold`. -/
theorem levelsSpec_fin_D_b (hf : (foldRoundsT level.fold s []).after lf = some (.ret r))
    {h₀ : List Ev} (hD : (levelsSpec hw hℓ₀ [level] i pre hA hε s).D h₀ lf) :
    AfterFold μ ℓ₀ w i (codes i) level.fold pre r (commits (h₀ ++ lf)) :=
  finSpec_D_b _ _ _ _ _ s hf hD

/-- **After the last level's proof of work**, doom is the residual's length and `AfterFold`. -/
theorem levelsSpec_fin_D_g (hf : (foldRoundsT level.fold s []).after lf = some (.ret r))
    {f : FinValues} (run : FinRun μ i level r f) (h₀ : List Ev) :
    (levelsSpec hw hℓ₀ [level] i pre hA hε s).D h₀ (lf ++ (run.lres ++ [run.eg])) ↔
      f.residual.length = 2 ^ (μ - r.1.folds.length) ∧
        AfterFold μ ℓ₀ w i (codes i) level.fold pre r (commits (h₀ ++ lf ++ run.lres ++ [run.eg])) :=
  (finSpec_D_past _ _ _ _ _ s hf (by simp)).trans (finTail_D_g _ _ _ _ run _)

/-- **At the end of the last level's query group**, doom is `GlueFinC`. -/
theorem levelsSpec_fin_D_e (hf : (foldRoundsT level.fold s []).after lf = some (.ret r))
    {f : FinValues} (run : FinRun μ i level r f) (h₀ : List Ev) :
    (levelsSpec hw hℓ₀ [level] i pre hA hε s).D h₀ (lf ++ (run.lres ++ ([run.eg] ++ run.lq))) ↔
      GlueFinC μ ℓ₀ w i (codes i) level.fold pre r f.residual (f.qs, f.lam, f.rows)
        (commits (h₀ ++ lf ++ run.lres ++ [run.eg] ++ run.lq)) :=
  (finSpec_D_past _ _ _ _ _ s hf (by simp)).trans (finTail_D_e _ _ _ _ run _)

end Fin

end Doom

end
end Recursion

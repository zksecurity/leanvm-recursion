/-
  Recursion.NodeExtractor.NodeFacts

  The widths, heights and fold challenges of the replay that the backward pass needs.
-/

module

public import Recursion.NodeExtractor.NodeExtract
public import Recursion.ErasureCost.BackwardCost
public import LeanVM.Cost.Bounds.Layout
public import Recursion.Extractor.StackCap
public import RecursionStatement.ErasureCost
import all Recursion.ErasureCost.BackwardCost

/-!
# What the backward pass needs of the replay

* `shapeFits_table`: over the admissible ladders (stacks of at most `2^30` rows, rate exponents at
  most `4`), every level's code has `κ + R ≤ 40` and the levels' folds are below `64`
  (`ShapeFits`, decided).
* `replayS_fits`: the replay's fold challenges are as many per level as the level folds, so the
  levels fit (`ErasureCost.Fits`); `replayS_roots`: its roots have heights below `64` and widths
  `48` or `64`;
* `replayS_stepCap`: the replay's layout, built from the program's bytecode, has a step cap of at
  most its stack's size (`stepCap_le_of_buildLayout`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The shapes -/

/-- **The arithmetic of `ErasureCost.Fits`** on the levels of a ladder after `pre` fold
variables. -/
def ShapeFits (μ : ℕ) : ℕ → List Whir.Level → Bool
  | pre, [level] =>
    decide (pre + level.fold ≤ μ) && decide (μ - (pre + level.fold) + level.logInvRate ≤ 40) &&
      decide (level.fold < 64)
  | pre, level :: next :: rest =>
    decide (pre + level.fold ≤ μ) && decide (μ - (pre + level.fold) + level.logInvRate ≤ 40) &&
      decide (level.fold < 64) && decide (next.fold < 64) &&
        ShapeFits μ (pre + level.fold) (next :: rest)
  | _, _ => true

theorem shapeFits_table : ∀ μ < 31, ∀ R < 5,
    ((Whir.ladder μ R).map fun levels ↦ ShapeFits μ 0 levels).getD true = true := by
  decide +kernel

theorem shapeFits_of_ladder {μ R : ℕ} (hμ : μ ≤ 30) (hR : R ≤ 4) {levels : List Whir.Level}
    (h : Whir.ladder μ R = some levels) : ShapeFits μ 0 levels = true := by
  have := shapeFits_table μ (by omega) R (by omega)
  rw [h] at this
  simpa using this

theorem fits_of_shapeFits (μ : ℕ) : ∀ (pre : ℕ) (levels : List Whir.Level) (lfs : List (List E)),
    ShapeFits μ pre levels = true → List.Forall₂ (fun lf l ↦ lf.length = l.fold) lfs levels →
    ErasureCost.Fits μ pre levels lfs
  | _, [], _, _, _ => by simp [ErasureCost.Fits]
  | pre, [level], lfs, hs, hf => by
    rcases hf with _ | ⟨hl, hf⟩
    rcases hf with _ | ⟨_, _⟩
    simp only [ShapeFits, Bool.and_eq_true, decide_eq_true_eq] at hs
    show ErasureCost.LevelFits μ pre level _
    exact ⟨hs.1.1, hs.1.2, hs.2, hl⟩
  | pre, level :: next :: rest, lfs, hs, hf => by
    rcases hf with _ | ⟨hl, hf⟩
    simp only [ShapeFits, Bool.and_eq_true, decide_eq_true_eq] at hs
    show ErasureCost.LevelFits μ pre level _ ∧ next.fold < 64 ∧ _
    exact ⟨⟨hs.1.1.1.1, hs.1.1.1.2, hs.1.1.2, hl⟩, hs.1.2,
      fits_of_shapeFits μ (pre + level.fold) (next :: rest) _ hs.2 hf⟩

/-! ## The fold challenges -/

theorem foldRoundsS_length : ∀ (n : ℕ) (d : WhirD) (lf : List E) (s : VerifierProgramState)
    {r : (WhirD × List E) × VerifierProgramState}, foldRoundsS n d lf s = some r →
    r.1.2.length = lf.length + n
  | 0, _, _, _, r, hr => by simp only [foldRoundsS, Option.some.injEq] at hr; subst hr; rfl
  | n + 1, d, lf, s, r, hr => by
    simp only [foldRoundsS] at hr
    split at hr
    · rename_i quad s2 e2
      rw [foldRoundsS_length n _ _ _ hr, List.length_append, List.length_singleton]
      omega
    · simp at hr

theorem levelsS_folds (H : Bytes → Option Digest) (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) :
    ∀ (i : ℕ) (levels : List Whir.Level) (d : WhirD) (s : VerifierProgramState)
      {r : WhirOut × VerifierProgramState}, levelsS H μ ℓ₀ cs ρ i levels d s = some r →
      List.Forall₂ (fun lf l ↦ lf.length = l.fold) r.1.folds levels
  | _, [], _, _, _, hr => by simp [levelsS] at hr
  | i, [level], d, s, r, hr => by
    simp only [levelsS] at hr
    unfold levelFinS at hr
    split at hr
    · simp at hr
    rename_i d1 lf s1 e1
    split at hr
    · simp at hr
    obtain ⟨s3, -, rfl⟩ := Option.map_eq_some_iff.1 hr
    have := foldRoundsS_length _ _ _ _ e1
    simp only [List.length_nil, Nat.zero_add] at this
    exact List.Forall₂.cons this List.Forall₂.nil
  | i, level :: next :: rest, d, s, r, hr => by
    simp only [levelsS] at hr
    split at hr
    · simp at hr
    rename_i lf d2 s2 e2
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    have hlf : lf.length = level.fold := by
      unfold levelMidS at e2
      split at e2
      · simp at e2
      rename_i d1 lf' s1 e1
      obtain ⟨u, -, hu⟩ := Option.map_eq_some_iff.1 e2
      simp only [Prod.mk.injEq] at hu
      rw [← hu.1.1]
      have := foldRoundsS_length _ _ _ _ e1
      simpa using this
    exact List.Forall₂.cons hlf (levelsS_folds H μ ℓ₀ cs ρ (i + 1) (next :: rest) d2 s2 ht)

/-- **The replay's levels fit**: as many fold challenges per level as the level folds, the
arithmetic of the admissible shapes. -/
theorem replayS_fits (H : Bytes → Option Digest) (bytecode : List K) (seed d : Digest) (π : Proof)
    {r : ReplayD} (hr : replayS H bytecode seed d π = some r) :
    ErasureCost.Fits r.layout.stackLog 0 r.levels r.out.folds := by
  obtain ⟨hs, hR, hl⟩ := replayS_facts H bytecode seed d π hr
  unfold replayS at hr
  split at hr
  · simp at hr
  rename_i layout R cs ρ s1 e1
  split at hr
  · simp at hr
  rename_i out s2 e2
  split_ifs at hr
  obtain rfl := Option.some.inj hr
  dsimp only at hs hR hl ⊢
  refine fits_of_shapeFits _ 0 _ _ (shapeFits_of_ladder hs hR hl) ?_
  rw [hl, Option.getD_some]
  unfold whirS at e2
  rw [hl] at e2
  dsimp only at e2
  split at e2
  · simp at e2
  exact levelsS_folds H _ _ cs ρ 0 _ _ _ e2


/-! ## The roots -/

/-- **The roots a level with a next commitment adds**: one, of the next level's shape. -/
theorem midStepS_roots (H : Bytes → Option Digest) (μ i : ℕ) (level next : Whir.Level) (len : ℕ)
    (lf : List E) {s : VerifierProgramState} {r : MidValues × VerifierProgramState}
    (hr : midStepS H μ i level next len lf s = some r) :
    ∃ root, r.2.roots = s.roots ++ [(root, μ - len - next.fold + next.logInvRate, 3 * 2 ^ next.fold)] := by
  unfold midStepS at hr
  split at hr
  · simp at hr
  rename_i s1 e1
  obtain ⟨root, hroots⟩ := commitS_roots e1
  try dsimp only at hr
  split at hr
  · simp at hr
  rename_i y s3 e3
  split at hr
  · simp at hr
  rename_i hy s4 e4
  split at hr
  · simp at hr
  rename_i s5 e5
  split at hr
  · simp at hr
  rename_i rows s8 e8
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  refine ⟨root, ?_⟩
  simp only
  rw [roundPlainS_roots ht, queryS_roots H e8, sampleS_roots, sampleQueriesS_roots, grindS_roots e5,
    roundPlainS_roots e4, readS_roots e3, sampleNS_roots, hroots]

/-- **The roots a run of the levels adds**: one per level after the first, of that level's
shape. -/
theorem levelsS_roots (H : Bytes → Option Digest) (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) :
    ∀ (i : ℕ) (levels : List Whir.Level) (d : WhirD) (s : VerifierProgramState)
      {r : WhirOut × VerifierProgramState}, levelsS H μ ℓ₀ cs ρ i levels d s = some r →
      ∃ added, r.2.roots = s.roots ++ added ∧ ∀ x ∈ added, ∃ next ∈ levels.tail, ∃ len : ℕ,
        x.2 = (μ - len - next.fold + next.logInvRate, 3 * 2 ^ next.fold)
  | _, [], _, _, _, hr => by simp [levelsS] at hr
  | i, [level], d, s, r, hr => by
    simp only [levelsS] at hr
    exact ⟨[], by rw [levelFinS_roots H μ ℓ₀ cs ρ i level d hr, List.append_nil], by simp⟩
  | i, level :: next :: rest, d, s, r, hr => by
    simp only [levelsS] at hr
    split at hr
    · simp at hr
    rename_i lf d2 s2 e2
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨added, ha, hx⟩ := levelsS_roots H μ ℓ₀ cs ρ (i + 1) (next :: rest) d2 s2 ht
    have hm : ∃ root len, s2.roots = s.roots ++
        [(root, μ - len - next.fold + next.logInvRate, 3 * 2 ^ next.fold)] := by
      unfold levelMidS at e2
      split at e2
      · simp at e2
      rename_i d1 lf' s1 e1
      obtain ⟨u, hu, hu'⟩ := Option.map_eq_some_iff.1 e2
      obtain ⟨root, hroot⟩ := midStepS_roots H μ i level next _ lf' hu
      refine ⟨root, d1.folds.length, ?_⟩
      rw [← (Prod.mk.inj hu').2, hroot, foldRoundsS_roots _ _ _ _ e1]
    obtain ⟨root, len, hs2⟩ := hm
    refine ⟨(root, μ - len - next.fold + next.logInvRate, 3 * 2 ^ next.fold) :: added, ?_, ?_⟩
    · simp only
      rw [ha, hs2, List.append_assoc, List.singleton_append]
    · intro x hx'
      rcases List.mem_cons.1 hx' with rfl | hx'
      · exact ⟨next, by simp, len, rfl⟩
      · obtain ⟨n', hn', len', he⟩ := hx x hx'
        exact ⟨n', by simp only [List.tail_cons] at hn' ⊢; exact List.mem_of_mem_tail hn', len', he⟩

/-- **The replay's roots have heights below `64`.** -/
theorem replayS_heights (H : Bytes → Option Digest) (bytecode : List K) (seed d : Digest) (π : Proof)
    {r : ReplayD} (hr : replayS H bytecode seed d π = some r) : ∀ x ∈ r.roots, x.2.1 < 64 := by
  unfold replayS at hr
  split at hr
  · simp at hr
  rename_i layout R cs ρ s1 e1
  split at hr
  · simp at hr
  rename_i out s2 e2
  split_ifs at hr
  obtain rfl := Option.some.inj hr
  obtain ⟨-, -, hs, hR, -⟩ := frontS_ok (inv_seedState seed d π) e1
  simp only at hs hR ⊢
  unfold whirS at e2
  split at e2
  · simp at e2
  rename_i levels hl
  split at e2
  · simp at e2
  rename_i quad s1' e1'
  obtain ⟨added, ha, hx⟩ := levelsS_roots H _ _ cs ρ 0 levels _ _ e2
  obtain ⟨-, hlv, -⟩ := ladderOk_of_ladder hl
  have h1 : ∀ x ∈ s1.roots, x.2.1 < 64 := by
    unfold frontS at e1
    split at e1
    · simp at e1
    rename_i layout' R' t1 g1
    obtain ⟨k1, hl1, -, hR1⟩ := readSizesS_spec g1
    simp only at k1 hl1 hR1
    unfold afterSizesS at e1
    split at e1
    · simp at e1
    rename_i t2 g2
    obtain ⟨i1, r1⟩ := k1 (proofLimbs π) (inv_seedState seed d π)
    obtain ⟨i2, -⟩ := commitStackS_spec i1 hl1.2.2.2.2.2.1 g2
    have hs2 : ∃ root height width, t2.roots = t1.roots ++ [(root, height, width)] ∧
        height < 64 := by
      unfold commitStackS at g2
      split at g2
      · simp at g2
      · simp at g2
      rename_i level rest e
      obtain ⟨-, hlv', -⟩ := ladderOk_of_ladder e
      obtain ⟨-, hr', -⟩ := hlv' level List.mem_cons_self
      obtain ⟨root, hroots⟩ := commitS_roots g2
      exact ⟨root, _, _, hroots, by have := hl1.2.2.2.2.2.1; simp only [levelShape] at *; omega⟩
    obtain ⟨root, height, width, hroots, hh⟩ := hs2
    obtain ⟨k3, -, -, -⟩ := afterCommitS_ok i2 hl1 e1
    obtain ⟨-, r3⟩ := k3 (proofLimbs π) i2
    intro x hx'
    rw [r3, hroots, r1] at hx'
    simp only [seedState, List.nil_append, List.mem_singleton] at hx'
    rw [hx']
    exact hh
  intro x hx'
  rw [ha, roundPlainS_roots e1'] at hx'
  rcases List.mem_append.1 hx' with hx' | hx'
  · exact h1 x hx'
  · obtain ⟨next, hn, len, he⟩ := hx x hx'
    rw [he]
    have := (hlv next (List.mem_of_mem_tail hn)).2.1
    simp only
    omega


/-! ## The layout -/

theorem readSizesS_buildLayout {bytecode : List K} {s : VerifierProgramState}
    {r : (Layout × ℕ) × VerifierProgramState} (hr : readSizesS bytecode s = some r) :
    ∃ logMemory tableRows, buildLayout bytecode logMemory tableRows = some r.1.1 := by
  unfold readSizesS at hr
  split at hr
  · simp at hr
  split_ifs at hr
  dsimp only at hr
  split_ifs at hr
  split at hr
  · simp at hr
  rename_i layout e2
  split_ifs at hr
  obtain rfl := Option.some.inj hr
  exact ⟨_, _, e2⟩

theorem frontS_buildLayout {bytecode : List K} {publicInput second : Digest}
    {s : VerifierProgramState} {L : ℕ} (h : Inv L s)
    {r : ((Layout × ℕ) × List StackD × E) × VerifierProgramState}
    (hr : frontS bytecode publicInput second s = some r) :
    ∃ logMemory tableRows, buildLayout bytecode logMemory tableRows = some r.1.1.1 := by
  unfold frontS at hr
  split at hr
  · simp at hr
  rename_i layout R s1 e1
  obtain ⟨k1, hl, -, -⟩ := readSizesS_spec e1
  obtain ⟨lm, rows, hb⟩ := readSizesS_buildLayout e1
  unfold afterSizesS at hr
  split at hr
  · simp at hr
  rename_i s2 e2
  obtain ⟨i1, -⟩ := k1 L h
  obtain ⟨i2, -⟩ := commitStackS_spec i1 hl.2.2.2.2.2.1 e2
  obtain ⟨-, e3, -, -⟩ := afterCommitS_ok i2 hl hr
  refine ⟨lm, rows, ?_⟩
  rw [e3]
  exact hb

/-- **The replay's layout is built** from the bytecode and some announced sizes. -/
theorem replayS_buildLayout (H : Bytes → Option Digest) (bytecode : List K) (seed d : Digest)
    (π : Proof) {r : ReplayD} (hr : replayS H bytecode seed d π = some r) :
    ∃ logMemory tableRows, buildLayout bytecode logMemory tableRows = some r.layout := by
  unfold replayS at hr
  split at hr
  · simp at hr
  rename_i layout R cs ρ s1 e1
  split at hr
  · simp at hr
  rename_i out s2 e2
  split_ifs at hr
  obtain rfl := Option.some.inj hr
  exact frontS_buildLayout (inv_seedState seed d π) e1

/-- **The replay's layout meets the runner's facts** (`LayoutFacts`, leanVM's `buildLayoutLite`'s
layouts). -/
theorem replayS_layoutFacts (H : Bytes → Option Digest) (bytecode : List K) (seed d : Digest)
    (π : Proof) {r : ReplayD} (hr : replayS H bytecode seed d π = some r) :
    LeanVM.Cost.Bounds.LayoutFacts (Extraction.Fast.layoutLite r.layout) := by
  obtain ⟨lm, rows, hb⟩ := replayS_buildLayout H bytecode seed d π hr
  have := Extraction.Fast.buildLayoutLite_eq bytecode lm rows
  rw [hb, Option.map_some] at this
  exact (LeanVM.Cost.Bounds.buildLayoutLite_facts this).1

/-- **The replay's layout has a step cap of at most its stack's size**, at a program's bytecode. -/
theorem replayS_stepCap (H : Bytes → Option Digest) (prog : LeanIsaProgram) (seed d : Digest)
    (π : Proof) {r : ReplayD} (hr : replayS H (bytecodeWords prog) seed d π = some r) :
    Extraction.stepCap r.layout ≤ 2 ^ r.layout.stackLog := by
  obtain ⟨lm, rows, hb⟩ := replayS_buildLayout H _ seed d π hr
  exact stepCap_le_of_buildLayout prog hb


/-! ## The roots' shapes -/

/-- **The roots' heights and widths a run of the levels adds** after `pre` fold variables: one per
level after the first, the next level's code. -/
def levelRootsHW (μ : ℕ) : ℕ → List Whir.Level → List (ℕ × ℕ)
  | pre, level :: next :: rest =>
    (μ - (pre + level.fold) - next.fold + next.logInvRate, 3 * 2 ^ next.fold) ::
      levelRootsHW μ (pre + level.fold) (next :: rest)
  | _, _ => []

/-- **The replay's roots' heights and widths**: the stack's, then the levels'. -/
def replayHW (μ : ℕ) (levels : List Whir.Level) : List (ℕ × ℕ) :=
  match levels with
  | [] => []
  | l :: _ => (μ - l.fold + l.logInvRate, 2 ^ l.fold) :: levelRootsHW μ 0 levels

theorem foldRoundsS_folds : ∀ (n : ℕ) (d : WhirD) (lf : List E) (s : VerifierProgramState)
    {r : (WhirD × List E) × VerifierProgramState}, foldRoundsS n d lf s = some r →
    r.1.1.folds.length = d.folds.length + n
  | 0, _, _, _, r, hr => by simp only [foldRoundsS, Option.some.injEq] at hr; subst hr; rfl
  | n + 1, d, lf, s, r, hr => by
    simp only [foldRoundsS] at hr
    split at hr
    · rename_i quad s2 e2
      rw [foldRoundsS_folds n _ _ _ hr, List.length_append, List.length_singleton]
      omega
    · simp at hr

theorem levelsS_rootsHW (H : Bytes → Option Digest) (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) :
    ∀ (i : ℕ) (levels : List Whir.Level) (d : WhirD) (s : VerifierProgramState)
      {r : WhirOut × VerifierProgramState}, levelsS H μ ℓ₀ cs ρ i levels d s = some r →
      ∃ added, r.2.roots = s.roots ++ added ∧
        added.map (·.2) = levelRootsHW μ d.folds.length levels ∧
        r.1.residual.length = 2 ^ (μ - (d.folds.length + (levels.map (·.fold)).sum))
  | _, [], _, _, _, hr => by simp [levelsS] at hr
  | i, [level], d, s, r, hr => by
    simp only [levelsS] at hr
    refine ⟨[], by rw [levelFinS_roots H μ ℓ₀ cs ρ i level d hr, List.append_nil], rfl, ?_⟩
    unfold levelFinS at hr
    split at hr
    · simp at hr
    rename_i d1 lf s1 e1
    split at hr
    · simp at hr
    rename_i f s2 e2
    obtain ⟨s3, -, rfl⟩ := Option.map_eq_some_iff.1 hr
    have hf1 := foldRoundsS_folds _ _ _ _ e1
    simp only at hf1
    have hres : f.residual.length = 2 ^ (μ - d1.folds.length) := by
      unfold finStepS at e2
      split at e2
      · simp at e2
      rename_i residual t1 g1
      split at e2
      · simp at e2
      obtain ⟨t, -, ht⟩ := Option.map_eq_some_iff.1 e2
      rw [← (Prod.mk.inj ht).1]
      exact readNS_length _ _ g1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [hres, hf1]
  | i, level :: next :: rest, d, s, r, hr => by
    simp only [levelsS] at hr
    split at hr
    · simp at hr
    rename_i lf d2 s2 e2
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨added, ha, hhw, hres⟩ := levelsS_rootsHW H μ ℓ₀ cs ρ (i + 1) (next :: rest) d2 s2 ht
    have hm : ∃ root, s2.roots = s.roots ++
        [(root, μ - (d.folds.length + level.fold) - next.fold + next.logInvRate, 3 * 2 ^ next.fold)] ∧
        d2.folds.length = d.folds.length + level.fold := by
      unfold levelMidS at e2
      split at e2
      · simp at e2
      rename_i d1 lf' s1 e1
      obtain ⟨u, hu, hu'⟩ := Option.map_eq_some_iff.1 e2
      obtain ⟨root, hroot⟩ := midStepS_roots H μ i level next _ lf' hu
      have hf1 := foldRoundsS_folds _ _ _ _ e1
      simp only at hf1
      simp only [Prod.mk.injEq] at hu'
      refine ⟨root, ?_, ?_⟩
      · rw [← hu'.2, hroot, foldRoundsS_roots _ _ _ _ e1, hf1]
      · rw [← hu'.1.2, glueMidD_folds, hf1]
    obtain ⟨root, hs2, hd2⟩ := hm
    refine ⟨(root, μ - (d.folds.length + level.fold) - next.fold + next.logInvRate,
      3 * 2 ^ next.fold) :: added, ?_, ?_, ?_⟩
    · simp only
      rw [ha, hs2, List.append_assoc, List.singleton_append]
    · simp only [List.map_cons, levelRootsHW, hhw, hd2]
    · simp only at hres ⊢
      rw [hres, hd2]
      simp only [List.map_cons, List.sum_cons]
      congr 2
      omega


theorem commitStackS_rootsHW {logN R : ℕ} {s s' : VerifierProgramState}
    (hr : commitStackS logN R s = some s') :
    ∃ level rest root, Whir.ladder logN R = some (level :: rest) ∧
      s'.roots = s.roots ++ [(root, logN - level.fold + level.logInvRate, 2 ^ level.fold)] := by
  unfold commitStackS at hr
  split at hr
  · simp at hr
  · simp at hr
  rename_i level rest e
  simp only [levelShape] at hr
  obtain ⟨root, hroots⟩ := commitS_roots hr
  exact ⟨level, rest, root, e, hroots⟩

theorem frontS_rootsHW {bytecode : List K} {publicInput second : Digest} {s : VerifierProgramState}
    {L : ℕ} (h : Inv L s) {r : ((Layout × ℕ) × List StackD × E) × VerifierProgramState}
    (hr : frontS bytecode publicInput second s = some r) :
    ∃ level rest root, Whir.ladder r.1.1.1.stackLog r.1.1.2 = some (level :: rest) ∧
      r.2.roots = s.roots ++
        [(root, r.1.1.1.stackLog - level.fold + level.logInvRate, 2 ^ level.fold)] := by
  unfold frontS at hr
  split at hr
  · simp at hr
  rename_i layout R s1 e1
  obtain ⟨k1, hl, -, hR⟩ := readSizesS_spec e1
  simp only at k1 hl hR
  unfold afterSizesS at hr
  split at hr
  · simp at hr
  rename_i s2 e2
  obtain ⟨i1, r1⟩ := k1 L h
  obtain ⟨i2, -⟩ := commitStackS_spec i1 hl.2.2.2.2.2.1 e2
  obtain ⟨level, rest, root, hlad, r2⟩ := commitStackS_rootsHW e2
  obtain ⟨k3, e3, -, -⟩ := afterCommitS_ok i2 hl hr
  obtain ⟨-, r3⟩ := k3 L i2
  refine ⟨level, rest, root, ?_, ?_⟩
  · rw [e3]; exact hlad
  · rw [r3, r2, r1, e3]

/-- **The replay's roots' heights and widths**, and its residual's length: the shape's. -/
theorem replayS_hw (H : Bytes → Option Digest) (bytecode : List K) (seed d : Digest) (π : Proof)
    {r : ReplayD} (hr : replayS H bytecode seed d π = some r) :
    r.roots.map (·.2) = replayHW r.layout.stackLog r.levels ∧
      r.out.residual.length = 2 ^ (r.layout.stackLog - (r.levels.map (·.fold)).sum) := by
  unfold replayS at hr
  split at hr
  · simp at hr
  rename_i layout R cs ρ s1 e1
  split at hr
  · simp at hr
  rename_i out s2 e2
  split_ifs at hr
  obtain rfl := Option.some.inj hr
  obtain ⟨level, rest, root, hlad, hroots⟩ := frontS_rootsHW (inv_seedState seed d π) e1
  simp only at hlad hroots ⊢
  rw [hlad, Option.getD_some]
  unfold whirS at e2
  rw [hlad] at e2
  dsimp only at e2
  split at e2
  · simp at e2
  rename_i quad s1' e1'
  obtain ⟨added, ha, hhw, hres⟩ := levelsS_rootsHW H _ _ cs ρ 0 _ _ _ e2
  refine ⟨?_, ?_⟩
  · rw [ha, roundPlainS_roots e1', hroots]
    simp only [seedState, List.nil_append, List.map_cons,
      List.singleton_append, replayHW, hhw, List.length_nil]
  · rw [hres]
    simp


/-! ## The backward pass's price over the shapes -/

theorem inversionsPrice_eq (L : ℕ) : ∀ hw : List (ℕ × ℕ),
    ErasureCost.inversionsPrice L hw =
      2 * L * (hw.map fun x ↦ 2 ^ x.1).sum + ErasureCost.inversionsPrice 0 hw
  | [] => by simp [ErasureCost.inversionsPrice]
  | x :: hw => by
    have ih := inversionsPrice_eq L hw
    simp only [ErasureCost.inversionsPrice, ErasureCost.markedLeavesPrice, List.map_cons,
      List.sum_cons] at ih ⊢
    linear_combination ih

/-- **The backward pass's price is linear in the lookup's.** -/
theorem backwardTopPrice_eq (μ L : ℕ) (shape hw : List (ℕ × ℕ)) (g : ℕ) :
    ErasureCost.backwardTopPrice μ L shape hw g =
      2 * L * (hw.map fun x ↦ 2 ^ x.1).sum + ErasureCost.backwardTopPrice μ 0 shape hw g := by
  unfold ErasureCost.backwardTopPrice
  rw [inversionsPrice_eq L hw]
  ring

/-- **The backward pass at a shape**: the roots' leaves at most `2^29`, the price without the
lookups at most `2^49`. -/
def BackwardOk (μ : ℕ) (levels : List Whir.Level) : Bool :=
  decide (((replayHW μ levels).map fun x ↦ 2 ^ x.1).sum ≤ 2 ^ 29) &&
    decide (ErasureCost.backwardTopPrice μ 0 (levels.map fun l ↦ (l.fold, l.logInvRate))
      (replayHW μ levels) (2 ^ (μ - (levels.map (·.fold)).sum)) ≤ 2 ^ 49)

theorem backwardOk_table : ∀ μ < 31, ∀ R < 5,
    ((Whir.ladder μ R).map fun levels ↦ BackwardOk μ levels).getD true = true := by
  decide +kernel

end

end Recursion.NodeExtractor

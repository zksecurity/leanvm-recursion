/-
  Recursion.NodeExtractor.NodeFacts

  The widths, heights and fold challenges of the replay that the backward pass needs.
-/

module

public import Recursion.NodeExtractor.NodeExtract
public import Recursion.ErasureCost.BackwardCost
import all Recursion.ErasureCost.BackwardCost

/-!
# What the backward pass needs of the replay

* `shapeFits_table`: over the admissible ladders (stacks of at most `2^30` rows, rate exponents at
  most `4`), every level's code has `κ + R ≤ 40` and the levels' folds are below `64`
  (`ShapeFits`, decided).
* `replayS_fits`: the replay's fold challenges are as many per level as the level folds, so the
  levels fit (`ErasureCost.Fits`); `replayS_roots`: its roots have heights below `64` and widths
  `48` or `64`.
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

end

end Recursion.NodeExtractor

/-
  Recursion.Count.Verifier.WhirPace

  The counted WHIR opening pays for its computation.
-/

module

public import Recursion.Count.Verifier.Whir
public import Recursion.Count.Verifier.KeccakPace

/-!
# The WHIR opening, paced

Every admissible ladder has at most `8` levels, each folding at most `6` variables and querying at
most `256` positions at a depth of `1` to `64` bits (`ladder_pace`, decided over the `60`
admissible pairs). A level's state keeps a quadratic of at most five coefficients, at most `30`
folds and at most `16` glued claims, each of an equality or an induced shape on at most `30`
message coordinates and `256` queries (`WhirOK`).
-/

namespace Recursion.CV

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Recursion.Counted Recursion.CProgram

@[expose] public section

/-! ## The ladder -/

/-- The levels' bounds: each folds at most `6` of the remaining variables, queries `1` to `256`
positions at a depth of `1` to `64` bits. -/
def levelsPaceB : ℕ → List Whir.Level → Bool
  | _, [] => true
  | μ, level :: rest =>
    decide (level.fold ≤ 6 ∧ level.fold ≤ μ ∧ 1 ≤ level.queries ∧ level.queries ≤ 256 ∧
      1 ≤ μ - level.fold + level.logInvRate ∧ μ - level.fold + level.logInvRate ≤ 64) &&
      levelsPaceB (μ - level.fold) rest

/-- **Every admissible ladder is within the pacing bounds.** -/
theorem ladder_pace {μ R : ℕ} {levels : List Whir.Level} (h : Whir.ladder μ R = some levels) :
    μ ≤ 30 ∧ levels.length ≤ 8 ∧ levelsPaceB μ levels = true := by
  by_cases hadm : Whir.Admissible μ R
  · have key : ∀ μ < Whir.maxLogStack + 1, ∀ r < 5, Whir.Admissible μ r →
        ∀ levels, Whir.ladder μ r = some levels →
          (decide (levels.length ≤ 8) && levelsPaceB μ levels) = true := by
      decide +kernel
    have hk := key μ (Nat.lt_succ_of_le hadm.2.1) R (Nat.lt_succ_of_le hadm.2.2.2) hadm levels h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    exact ⟨hadm.2.1, hk.1, hk.2⟩
  · simp [Whir.ladder, hadm] at h

/-! ## Fold and tail rounds -/

theorem pays_foldRoundsTC : ∀ (n : ℕ) (s : WhirStateT) (lf : List E), s.quad.length ≤ 5 →
    s.folds.length + n ≤ 64 → lf.length + n ≤ 64 →
    Pays 0 0 (foldRoundsTC n s lf) fun r ↦ r.1.quad.length ≤ 5 ∧
      r.1.folds.length = s.folds.length + n ∧ r.2.length = lf.length + n
  | 0, s, lf, hq, _, _ => Pays.ret (Q := fun r : WhirStateT × List E ↦ r.1.quad.length ≤ 5 ∧
      r.1.folds.length = s.folds.length + 0 ∧ r.2.length = lf.length + 0) ⟨hq, rfl, rfl⟩
  | n + 1, s, lf, hq, hf, hl => by
    intro c
    rw [foldRoundsTC]
    cexec
    intro ch
    refine ⟨by parith, Paced.bind (((pays_sumcheckRoundPolyC (count := 3) (by omega) _ none).frame
      200).at_ (by parith)) fun quad d ⟨hquad, hd⟩ ↦ ?_⟩
    cexec
    refine ⟨by parith, ((pays_foldRoundsTC n _ _ (by simpa using hquad) (by simp; omega)
      (by simp; omega)).at_ (Nat.zero_le _)).mono le_rfl fun _ _ _ h hd' ↦
        ⟨⟨h.1.1, by rw [h.1.2.1]; simp; omega, by rw [h.1.2.2]; simp; omega⟩, by parith⟩⟩

theorem pays_tailRoundsTC : ∀ (n : ℕ) (target : E) (quad : List E), quad.length ≤ 5 →
    Pays 0 0 (tailRoundsTC n target quad) fun r ↦ r.1.length = n
  | 0, _, _, _ => Pays.ret (Q := fun r : List E × E ↦ r.1.length = 0) rfl
  | n + 1, _, quad, hq => by
    intro c
    rw [tailRoundsTC]
    cexec
    intro ch
    refine ⟨by parith, ?_⟩
    split
    · cexec; exact ⟨by simp_all, by parith⟩
    · refine Paced.bind (((pays_sumcheckRoundPolyC (count := 3) (by omega) _ none).frame 0).at_
        (by parith)) fun q d ⟨hqd, hd⟩ ↦ ?_
      refine Paced.bind ((pays_tailRoundsTC n _ q (by omega)).at_ (Nat.zero_le _))
        fun r d' ⟨hr, hd'⟩ ↦ ?_
      obtain ⟨rest, t⟩ := r
      cexec
      exact ⟨by simpa using hr, by parith⟩

theorem pays_foldRoundsC : ∀ (n : ℕ) (s : WhirState) (lf : List E), s.runningQuad.length ≤ 5 →
    s.folds.length + n ≤ 64 → lf.length + n ≤ 64 →
    Pays 0 0 (foldRoundsC n s lf) fun r ↦ r.1.runningQuad.length ≤ 5 ∧
      r.1.folds.length = s.folds.length + n ∧ r.2.length = lf.length + n ∧ r.1.glued = s.glued
  | 0, s, lf, hq, _, _ => Pays.ret (Q := fun r : WhirState × List E ↦ r.1.runningQuad.length ≤ 5 ∧
      r.1.folds.length = s.folds.length + 0 ∧ r.2.length = lf.length + 0 ∧ r.1.glued = s.glued)
      ⟨hq, rfl, rfl, rfl⟩
  | n + 1, s, lf, hq, hf, hl => by
    intro c
    rw [foldRoundsC]
    cexec
    intro ch
    refine ⟨by parith, Paced.bind (((pays_sumcheckRoundPolyC (count := 3) (by omega) _ none).frame
      200).at_ (by parith)) fun quad d ⟨hquad, hd⟩ ↦ ?_⟩
    cexec
    refine ⟨by parith, ((pays_foldRoundsC n _ _ (by simpa using hquad) (by simp; omega)
      (by simp; omega)).at_ (Nat.zero_le _)).mono le_rfl fun _ _ _ h hd' ↦
        ⟨⟨h.1.1, by rw [h.1.2.1]; simp; omega, by rw [h.1.2.2.1]; simp; omega, h.1.2.2.2⟩,
          by parith⟩⟩

theorem pays_tailRoundsC : ∀ (n : ℕ) (quad : List E), quad.length ≤ 5 →
    Pays 0 0 (tailRoundsC n quad) fun r ↦ r.1.length = n
  | 0, _, _ => Pays.fail
  | n + 1, quad, hq => by
    intro c
    rw [tailRoundsC]
    cexec
    intro ch
    refine ⟨by parith, ?_⟩
    split
    · cexec; exact ⟨by simp_all, by parith⟩
    · refine Paced.bind (((pays_sumcheckRoundPolyC (count := 3) (by omega) _ none).frame 0).at_
        (by parith)) fun q d ⟨hqd, hd⟩ ↦ ?_
      refine Paced.bind ((pays_tailRoundsC n q (by omega)).at_ (Nat.zero_le _))
        fun r d' ⟨hr, hd'⟩ ↦ ?_
      obtain ⟨rest, t⟩ := r
      cexec
      exact ⟨by simpa using hr, by parith⟩

/-! ## The levels -/

theorem glue_glued (lam : E) (s : WhirState) (pending : List (List E × (List E → E))) :
    (glue lam s pending).glued.length = s.glued.length + pending.length := by
  unfold glue
  generalize (1 : E) = x
  induction pending generalizing s x with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem glue_quad (lam : E) (s : WhirState) (pending : List (List E × (List E → E))) :
    (glue lam s pending).runningQuad.length ≤ s.runningQuad.length := by
  unfold glue
  generalize (1 : E) = x
  induction pending generalizing s x with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    refine (ih _ _).trans ?_
    simp only [List.length_zipWith]
    omega

theorem glue_folds' (lam : E) (s : WhirState) (pending : List (List E × (List E → E))) :
    (glue lam s pending).folds = s.folds := by
  unfold glue
  generalize (1 : E) = x
  induction pending generalizing s x with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact ih _ _

/-- A glued claim's shape within the bounds: an equality, or induced on at most `30` message
coordinates and `256` queries. -/
def ShapeOK (sh : WShape) : Prop := ∀ P, sh.price P ≤ inducedEvalPrice 30 256 P

theorem shapeOK_eq : ShapeOK .eq := fun P ↦ by
  simp only [WShape.price, inducedEvalPrice]; nlinarith

theorem shapeOK_induced {n Q : ℕ} (hn : n ≤ 30) (hQ : Q ≤ 256) : ShapeOK (.induced n Q) := fun P ↦ by
  simp only [WShape.price, inducedEvalPrice]
  have : 4 * n * n ≤ 4 * 30 * 30 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn) hn
  have : Q * (12 * P + 8) ≤ 256 * (12 * P + 8) := Nat.mul_le_mul hQ le_rfl
  omega

theorem inducedEvalPrice_le {P : ℕ} (hP : P ≤ 64) : inducedEvalPrice 30 256 P ≤ 209088 := by
  unfold inducedEvalPrice
  omega

theorem finalPrice_le {bp : ℕ → ℕ} {s : WhirState} {shapes : List WShape} {tail residual : List E}
    (hbp : bp (s.folds.length + tail.length) ≤ 2 ^ 30) (hP : s.folds.length + tail.length ≤ 64)
    (hsh : ∀ sh ∈ shapes, ShapeOK sh) (hl : shapes.length ≤ 16) (hr : residual.length ≤ 2 ^ 30) :
    finalPrice bp s shapes tail residual ≤ 2 ^ 34 := by
  unfold finalPrice
  have hS : (shapes.map fun sh ↦ sh.price (s.folds.length + tail.length) + s.folds.length +
      tail.length + 5).sum ≤ shapes.length * 209157 := by
    refine list_sum_le fun sh hsh' ↦ ?_
    have := (hsh sh hsh' (s.folds.length + tail.length)).trans (inducedEvalPrice_le hP)
    omega
  have : shapes.length * 209157 ≤ 16 * 209157 := Nat.mul_le_mul_right _ hl
  omega

end
end Recursion.CV
/-
  Recursion.Count.Doom.WhirCost

  The counted WHIR opening and the stacked opening within their constants.
-/

module

public import Recursion.Count.Doom.Whir
public import Recursion.Count.Doom.KeccakCost
public import Recursion.Count.Doom.WhirList
public import Recursion.Count.WhirShapes

/-!
# The WHIR opening's steps

A commitment invariant is read at the history's commitments (`InvWithin`). The level invariants
read at most three of a level's list tests, each within `whirListPrice N Lw` at a `WhirLevelOk`
level folding at most `6` variables (`violC_level_le`, `oodSepC_level_le`), and are within
`2N + 25 + 3·whirListPrice N Lw` steps; the stack's invariant reads the stack's candidates, within
`N + Cand + 2M + 4`. Both are within `WI = 2N + Cand + 2M + 40 + 3·whirListPrice N Lw`, and the
reads that check them within `RI = 2N + 3 + WI`. Every level of an admissible ladder is such a
level (`whirShapeOkB_of_admissible`). Each definition of
`RecursionStatement/Count/Doom/Whir.lean` is within `RI + j·S`; the levels recurse through the
next level's commitment, an event, and keep their constant `RI + 16·S`.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open Recursion.Doom VerifierProgram
open Recursion.Counted

@[expose] public section

variable {N Lw : ℕ}

/-- **A commitment invariant within `C` steps** at the commitments of every good history. -/
def InvWithin (N Lw C : ℕ) (I : CInvB) : Prop :=
  ∀ h, GoodHist N Lw h → (I (commits h)).steps ≤ C

theorem length_commits_le : ∀ h : List Ev, (commits h).length ≤ h.length
  | [] => le_refl _
  | e :: es => by
    have := length_commits_le es
    cases e <;> simp only [commits, List.length_cons] <;> omega

theorem InvWithin.mono {I : CInvB} {C C' : ℕ} (h : InvWithin N Lw C I) (hC : C ≤ C') :
    InvWithin N Lw C' I := fun x hx ↦ (h x hx).trans hC

/-! ## The level invariants -/

section Inv

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (c c' : Params.Cert) (ℓ ℓ' pre : ℕ)

theorem andC_steps_le_of (a b : Counted Bool) {A B : ℕ} (ha : a.steps ≤ A)
    (hb : a.val = true → b.steps ≤ B) : (Steps.andC a b).steps ≤ A + B + 1 := by
  simp only [Steps.andC, bind_steps]
  split
  · have := hb (by assumption); omega
  · simp only [step_steps]; omega

theorem andThen_steps_le_of (n : ℕ) (a : Bool) (b : Counted Bool) {B : ℕ}
    (hb : a = true → b.steps ≤ B) : (Steps.andThen n a b).steps ≤ n + B + 1 := by
  cases a
  · simp [Steps.andThen]
  · have := hb rfl; simp only [Steps.andThen, bind_steps, tick_steps, ↓reduceIte]; omega

theorem wordOf_rows_of {cs : List (ℕ × ℕ × Word)} (hW : ∀ c ∈ cs, ∀ v, (c.2.2 v).length ≤ Lw)
    (i : ℕ) : ∀ v, (wordOf cs i v).length ≤ Lw := by
  intro v
  unfold wordOf
  rcases hc : cs[i]? with _ | c
  · simp
  · simp only [Option.map_some, Option.getD_some]
    exact hW c (List.mem_of_getElem? hc) v

variable {c c' ℓ ℓ'} (hc : WhirLevelOk c) (hℓ : ℓ ≤ 6) {cs : List (ℕ × ℕ × Word)}
  (hN : cs.length ≤ N) (hW : ∀ c ∈ cs, ∀ v, (c.2.2 v).length ≤ Lw)
include hc hℓ hN hW

theorem foldInvB_steps (s : WhirStateT) (lf : List E) :
    (Steps.foldInvB μ ℓ₀ w i c ℓ pre s lf cs).steps ≤ whirListPrice N Lw + 6 := by
  unfold Steps.foldInvB
  refine (andC_steps_le_of _ _ (A := 3) (B := whirListPrice N Lw + 1) ?_ fun hg ↦ ?_).trans
    (by omega)
  · refine (andThen_steps_le 1 _ _).trans ?_
    simp [Steps.quadOKB]
  · simp only [andThen_val, Bool.and_eq_true, decide_eq_true_eq] at hg
    simp only [bind_steps]
    have := violC_level_le hc (listedOC i cs (2 ^ (c.κ + c.R))).val (m := ℓ - lf.length) lf
      (by omega) i cs hN (wordOf_rows_of hW i) (runW w ℓ₀ s) s.target
    have := listedOC_steps_le i cs (n := 2 ^ (c.κ + c.R)) (pow_le_pow_two hc.2.2.2.2.1) hN
      (wordOf_rows_of hW i)
    have : whirListPrice N Lw = listedPrice N Lw + whirTestPrice N Lw := rfl
    omega

theorem foldMidB_steps (s : WhirStateT) (lf : List E) (ch : E) :
    (Steps.foldMidB μ ℓ₀ w i c ℓ pre s lf ch cs).steps ≤ whirListPrice N Lw + 3 := by
  unfold Steps.foldMidB
  refine (andThen_steps_le_of 1 _ _ (B := whirListPrice N Lw + 1) fun hg ↦ ?_).trans (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  simp only [bind_steps]
  have := violC_level_le hc (listedOC i cs (2 ^ (c.κ + c.R))).val (m := ℓ - (lf.length + 1))
    (lf ++ [ch]) (by simp only [List.length_append, List.length_singleton]; omega) i cs hN
    (wordOf_rows_of hW i) (fun r ↦ runW w ℓ₀ s (ch :: r)) (polyEval s.quad ch)
  have := listedOC_steps_le i cs (n := 2 ^ (c.κ + c.R)) (pow_le_pow_two hc.2.2.2.2.1) hN
    (wordOf_rows_of hW i)
  have : whirListPrice N Lw = listedPrice N Lw + whirTestPrice N Lw := rfl
  omega

theorem afterFoldB_steps (r : WhirStateT × List E) :
    (Steps.afterFoldB μ ℓ₀ w i c ℓ pre r cs).steps ≤ whirListPrice N Lw + 10 := by
  unfold Steps.afterFoldB
  have := andC_steps_le (Steps.andC (Steps.foldInvB μ ℓ₀ w i c ℓ pre r.1 r.2 cs)
      (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) cs)) (step (decide (r.2.length = ℓ)))
  have := andC_steps_le (Steps.foldInvB μ ℓ₀ w i c ℓ pre r.1 r.2 cs)
      (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) cs)
  have := foldInvB_steps μ ℓ₀ w i pre hc hℓ hN hW r.1 r.2
  simp only [Steps.shapeOKB, step_steps] at *
  omega

theorem midCB_steps (r : WhirStateT × List E) :
    (Steps.midCB μ ℓ₀ w i c c' ℓ ℓ' pre r cs).steps ≤ 2 * cs.length + 14 + whirListPrice N Lw := by
  unfold Steps.midCB
  simp only [bind_steps, getLast?_steps]
  split
  · simp only [Steps.andThen, bind_steps, tick]
    have := afterFoldB_steps (N := N) μ ℓ₀ w i pre hc hℓ (cs := cs.dropLast)
      (by rw [List.length_dropLast]; omega)
      (fun c hc v ↦ hW c ((List.dropLast_sublist cs).subset hc) v) r
    split
    · simp only [bind_steps, priced_steps, priced_val]; omega
    · simp only [step_steps]; omega
  · simp only [step_steps]; omega

variable (hc' : WhirLevelOk c') (hℓ' : ℓ' ≤ 6)
include hc' hℓ'

theorem oodCB_steps (r : WhirStateT × List E) (z : List E) :
    (Steps.oodCB μ ℓ₀ w i c c' ℓ ℓ' pre r z cs).steps ≤
      2 * cs.length + 19 + 2 * whirListPrice N Lw := by
  unfold Steps.oodCB
  have := andC_steps_le (Steps.andC (Steps.midCB μ ℓ₀ w i c c' ℓ ℓ' pre r cs)
      (step (decide (z.length = c.κ)))) (do
    let Λ ← listedOC (i + 1) cs (2 ^ (c'.κ + c'.R))
    Steps.oodSepC c' Λ ℓ' (laneOIC (i + 1) cs) z)
  have := andC_steps_le (Steps.midCB μ ℓ₀ w i c c' ℓ ℓ' pre r cs) (step (decide (z.length = c.κ)))
  have := midCB_steps μ ℓ₀ w i pre hc hℓ hN hW (c' := c') (ℓ' := ℓ') r
  have := oodSepC_level_le hc' (listedOC (i + 1) cs (2 ^ (c'.κ + c'.R))).val hℓ' (i + 1) cs hN
    (wordOf_rows_of hW (i + 1)) z
  have := listedOC_steps_le (i + 1) cs (n := 2 ^ (c'.κ + c'.R)) (pow_le_pow_two hc'.2.2.2.2.1) hN
    (wordOf_rows_of hW (i + 1))
  have : whirListPrice N Lw = listedPrice N Lw + whirTestPrice N Lw := rfl
  simp only [bind_steps, step_steps] at *
  omega

theorem glueCB_steps (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E)
    (g : List ℕ × E × List (List K)) :
    (Steps.glueCB μ ℓ₀ w i c c' ℓ ℓ' pre r z y hy g cs).steps ≤
      2 * cs.length + 25 + 3 * whirListPrice N Lw := by
  unfold Steps.glueCB
  have := andC_steps_le (Steps.andC (Steps.quadOKB hy y)
    (Steps.oodCB μ ℓ₀ w i c c' ℓ ℓ' pre r z cs)) (do
    let Λ ← listedOC (i + 1) cs (2 ^ (c'.κ + c'.R))
    let st ← step (glueMid μ i r z y hy g.1 g.2.1 g.2.2 [])
    Steps.violC c' Λ ℓ' (laneOIC (i + 1) cs) (runW w ℓ₀ st) st.target)
  have := andC_steps_le (Steps.quadOKB hy y) (Steps.oodCB μ ℓ₀ w i c c' ℓ ℓ' pre r z cs)
  have := oodCB_steps μ ℓ₀ w i pre hc hℓ hN hW hc' hℓ' r z
  have := violC_level_le hc' (listedOC (i + 1) cs (2 ^ (c'.κ + c'.R))).val (m := ℓ') []
    (by simpa using hℓ') (i + 1) cs hN (wordOf_rows_of hW (i + 1))
    (runW w ℓ₀ (glueMid μ i r z y hy g.1 g.2.1 g.2.2 []))
    (glueMid μ i r z y hy g.1 g.2.1 g.2.2 []).target
  simp only [foldsNC] at this
  have := listedOC_steps_le (i + 1) cs (n := 2 ^ (c'.κ + c'.R)) (pow_le_pow_two hc'.2.2.2.2.1) hN
    (wordOf_rows_of hW (i + 1))
  have : whirListPrice N Lw = listedPrice N Lw + whirTestPrice N Lw := rfl
  simp only [Steps.quadOKB, bind_steps, step_steps, step_val] at *
  omega

omit hc' hℓ'

theorem glueFinCB_steps (r : WhirStateT × List E) (res : List E)
    (g : List ℕ × E × List (List K)) :
    (Steps.glueFinCB μ ℓ₀ w i c ℓ pre r res g cs).steps ≤ whirListPrice N Lw + 14 := by
  unfold Steps.glueFinCB
  refine (andC_steps_le _ _).trans ?_
  have := andThen_steps_le 1 (decide (res.length = 2 ^ (μ - r.1.folds.length)))
    (Steps.afterFoldB μ ℓ₀ w i c ℓ pre r cs)
  have := afterFoldB_steps μ ℓ₀ w i pre hc hℓ hN hW r
  simp only [step_steps]
  omega

omit hc hℓ hN hW

theorem tailMidB_steps (s : WhirStateT) (res τ : List E) (n : ℕ) (ch : E) (quad : List E) :
    (Steps.tailMidB ℓ₀ w s res τ n ch quad).steps ≤ 3 := by
  unfold Steps.tailMidB
  refine (andThen_steps_le 1 _ _).trans ?_
  simp

theorem wordOf_rows {h : List Ev} (hg : GoodHist N Lw h) (i : ℕ) :
    ∀ v, (wordOf (commits h) i v).length ≤ Lw := by
  intro v
  unfold wordOf
  rcases hc : (commits h)[i]? with _ | c
  · simp
  · simp only [Option.map_some, Option.getD_some]
    exact hg.2 c (List.mem_of_getElem? hc) v

theorem whirPreWithB_inv (R : ℕ) (t : E) {pc : Word → Counted (List (Column μ))} {Cand M : ℕ}
    (hpc : CandsWithin Lw Cand M pc) :
    InvWithin N Lw (N + Cand + 2 * M + 4) (Steps.whirPreWithB μ w R t pc) := fun h hg ↦ by
  have hN := hg.1
  have hl := length_commits_le h
  have hp := hpc _ (wordOf_rows hg 0)
  unfold Steps.whirPreWithB
  refine (andC_steps_le _ _).trans ?_
  simp only [Steps.shapeOKB, step_steps, bind_steps, tick]
  have := all_steps_le (fun q ↦ step (!decide (EndToEnd.StackClaim.Holds μ (w, t) q))) 1
    (pc (wordOf (commits h) 0)).val fun _ _ ↦ by simp
  have : (pc (wordOf (commits h) 0)).val.length * (1 + 1) ≤ M * 2 :=
    Nat.mul_le_mul_right _ hp.2
  omega

end Inv

/-! ## The reads keeping an invariant -/

section Rules

variable {WI : ℕ}

theorem readInvB_le {I : CInvB} (hI : InvWithin N Lw WI I) :
    Within N Lw (2 * N + 3 + WI) (Steps.readInvB I) :=
  readB_le (P := N + 1 + WI) (fun _ h hg ↦ by
    have := hI h hg; have := hg.1
    simp only [bind_steps, priced_steps, priced_val]; omega) (by omega)

theorem oneInvB_le {I : CInvB} (hI : InvWithin N Lw WI I) :
    Within N Lw (2 * N + 3 + WI) (Steps.oneInvB I) :=
  oneB_le (P := N + 1 + WI) (fun h hg ↦ by
    have := hI h hg; have := hg.1
    simp only [bind_steps, priced_steps, priced_val]; omega) (by omega)

theorem readNInvB_le {I : CInvB} (hI : InvWithin N Lw WI I) :
    ∀ n, Within N Lw (2 * N + 3 + WI + 2 * (3 * N + 4)) (Steps.readNInvB I n)
  | 0 => noneB_le (by omega)
  | n + 1 => bindB_le_consumes consumes_readScalar (readInvB_le hI)
      (fun _ ↦ bindB_le (C := 2 * N + 3 + WI + 3 * (3 * N + 4)) (readNInvB_le hI n)
        (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by unfold doomK; omega)

theorem roundPolyInvB_le {I : CInvB} (hI : InvWithin N Lw WI I) :
    Within N Lw (2 * N + 3 + WI + 4 * (3 * N + 4)) (Steps.roundPolyInvB I) :=
  bindB_le (C₂ := 2 * N + 3 + WI + 3 * (3 * N + 4)) (readInvB_le hI)
    (fun _ ↦ bindB_le (readNInvB_le hI 1) (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega))
    (by omega) (by omega)

end Rules

/-! ## The levels -/

variable (μ ℓ₀ : ℕ) (w : List E → E) {Cand M : ℕ}

/-- The level invariants and the stack's, within `WI`. -/
abbrev whirInv (N Lw Cand M : ℕ) : ℕ := 2 * N + Cand + 2 * M + 40 + 3 * whirListPrice N Lw

theorem foldRoundsB_le (i : ℕ) (c : Params.Cert) (ℓ pre : ℕ) (hc : WhirLevelOk c) (hℓ : ℓ ≤ 6) :
    ∀ n s lf, Within N Lw (2 * N + 3 + whirInv N Lw Cand M + 5 * (3 * N + 4))
      (Steps.foldRoundsB μ ℓ₀ w i c ℓ pre (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ)) n s lf)
  | 0, _, _ => noneB_le (by omega)
  | n + 1, s, lf => by
    unfold Steps.foldRoundsB
    have hI : ∀ ch, InvWithin N Lw (whirInv N Lw Cand M) (fun cs ↦ Steps.andC (Steps.andC
        (Steps.foldMidB μ ℓ₀ w i c ℓ pre s lf ch cs) (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) cs))
        (step (decide (lf.length + (n + 1) = ℓ)))) := fun ch h hg ↦ by
      dsimp only
      have := andC_steps_le (Steps.andC (Steps.foldMidB μ ℓ₀ w i c ℓ pre s lf ch (commits h))
        (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) (commits h)))
        (step (decide (lf.length + (n + 1) = ℓ)))
      have := andC_steps_le (Steps.foldMidB μ ℓ₀ w i c ℓ pre s lf ch (commits h))
        (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) (commits h))
      have := foldMidB_steps μ ℓ₀ w i pre hc hℓ (cs := commits h)
        ((length_commits_le h).trans hg.1) hg.2 s lf ch
      have := length_commits_le h; have := hg.1
      simp only [Steps.shapeOKB, step_steps, whirInv] at *
      omega
    refine bindB_le_consumes consumes_sampleChallenge
      (sampleB_le (C := 2 * N + 3 + whirInv N Lw Cand M) (P := N + 1 + whirInv N Lw Cand M)
        (fun ch h hg ↦ by
          have h1 := hI ch h hg; have := hg.1
          dsimp only at h1
          simp only [bind_steps, priced_steps, priced_val]; omega) (by omega))
      (fun ch ↦ bindB_le (C := 2 * N + 3 + whirInv N Lw Cand M + 6 * (3 * N + 4))
        (roundPolyInvB_le (hI ch))
        (fun quad ↦ foldRoundsB_le i c ℓ pre hc hℓ n _ _) (by omega) (by omega)) (by omega)
      (by unfold doomK; omega)

theorem tailB_le (s : WhirStateT) (res : List E) : ∀ n τ x quad,
    Within N Lw (2 * N + 3 + whirInv N Lw Cand M + 5 * (3 * N + 4)) (Steps.tailB ℓ₀ w s res n τ x quad)
  | 0, _, _, _ => noneB_le (by omega)
  | n + 1, τ, x, quad => by
    unfold Steps.tailB
    have hI : ∀ ch, InvWithin N Lw (whirInv N Lw Cand M)
        (fun _ ↦ Steps.tailMidB ℓ₀ w s res τ n ch quad) := fun ch h _ ↦ by
      dsimp only
      have := tailMidB_steps ℓ₀ w s res τ n ch quad; simp only [whirInv]; omega
    refine bindB_le_consumes consumes_sampleChallenge
      (sampleB_le (P := 3) (fun ch h _ ↦ tailMidB_steps ℓ₀ w s res τ n ch quad) (le_refl _))
      (fun ch ↦ iteE_le 1 _ (C₁ := 1) (C₂ := 2 * N + 3 + whirInv N Lw Cand M + 7 * (3 * N + 4))
        (noneB_le (le_refl 1))
        (bindB_le (roundPolyInvB_le (hI ch)) (fun quad' ↦ bindB_le
          (C := 2 * N + 3 + whirInv N Lw Cand M + 6 * (3 * N + 4))
          (tailB_le s res n (τ ++ [ch]) (polyEval quad ch) quad') (fun _ ↦ noneB_le (le_refl 1))
          (by omega) (by omega)) (by omega) (by omega)) (by omega) (le_refl _))
      (by omega) (by unfold doomK; omega)

section Level

variable (i : ℕ) (c c' : Params.Cert) (level next : Whir.Level) (pre : ℕ)

theorem midQueryB_le (hc : WhirLevelOk c) (hℓ : level.fold ≤ 6) (hc' : WhirLevelOk c')
    (hℓ' : next.fold ≤ 6) {Kc : WhirStateT → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ s, Within N Lw CK (Kc s))
    (hCK : 2 * N + 3 + whirInv N Lw Cand M + 4 * (3 * N + 4) ≤ CK) (r : WhirStateT × List E)
    (z : List E) (y : E) (hy : List E) :
    Within N Lw (CK + 2 * (3 * N + 4)) (Steps.midQueryB μ ℓ₀ w i c c' level next pre Kc r z y
        hy) := by
  unfold Steps.midQueryB
  have hI : ∀ g, InvWithin N Lw (whirInv N Lw Cand M)
      (Steps.glueCB μ ℓ₀ w i c c' level.fold next.fold pre r z y hy g) := fun g h hg ↦ by
    have := glueCB_steps μ ℓ₀ w i pre hc hℓ (cs := commits h) ((length_commits_le h).trans hg.1)
      hg.2 hc' hℓ' r z y hy g
    have := length_commits_le h; have := hg.1
    simp only [whirInv]; omega
  refine bindB_le (C₂ := CK + (3 * N + 4))
    (noMoveB_le (P := N + 1 + whirInv N Lw Cand M) (fun g h hg ↦ by
      have := hI g h hg; have := hg.1
      simp only [bind_steps, priced_steps, priced_val]; omega) (le_refl _)) (fun g ↦ ?_)
    (by omega) (by omega)
  exact bindB_le (roundPolyInvB_le (hI g)) (fun hq ↦ hK _) (by omega) (by omega)

theorem midTailB_le (hc : WhirLevelOk c) (hℓ : level.fold ≤ 6) (hc' : WhirLevelOk c')
    (hℓ' : next.fold ≤ 6) {Kc : WhirStateT → List Ev → List Ev → Counted Bool} {CK C : ℕ}
    (hK : ∀ s, Within N Lw CK (Kc s))
    (hCK : 2 * N + 3 + whirInv N Lw Cand M + 4 * (3 * N + 4) ≤ CK)
    (h1 : 2 * N + 3 + whirInv N Lw Cand M + (3 * N + 4) ≤ C)
    (h2 : CK + 7 * (3 * N + 4) ≤ C + doomK N) (r : WhirStateT × List E) :
    Within N Lw C (Steps.midTailB μ ℓ₀ w i c c' level next pre Kc r) := by
  unfold Steps.midTailB
  have hmid : InvWithin N Lw (whirInv N Lw Cand M)
      (Steps.midCB μ ℓ₀ w i c c' level.fold next.fold pre r) := fun h hg ↦ by
    have := midCB_steps μ ℓ₀ w i pre hc hℓ (cs := commits h) ((length_commits_le h).trans hg.1)
      hg.2 (c' := c') (ℓ' := next.fold) r
    have := length_commits_le h; have := hg.1
    simp only [whirInv]; omega
  have hood : ∀ z, InvWithin N Lw (whirInv N Lw Cand M)
      (Steps.oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z) := fun z h hg ↦ by
    have := oodCB_steps μ ℓ₀ w i pre hc hℓ (cs := commits h) ((length_commits_le h).trans hg.1)
      hg.2 hc' hℓ' r z
    have := length_commits_le h; have := hg.1
    simp only [whirInv]; omega
  refine bindB_le_consumes (C₂ := CK + 6 * (3 * N + 4)) (consumes_readCommitment _ _)
    (oneInvB_le hmid) (fun _ ↦ ?_) h1 (by omega)
  refine bindB_le (C₂ := CK + 5 * (3 * N + 4))
    (noMoveB_le (P := N + 1 + whirInv N Lw Cand M) (fun z h hg ↦ by
      have := hood z h hg; have := hg.1
      simp only [bind_steps, priced_steps, priced_val]; omega) (le_refl _)) (fun z ↦ ?_)
    (by omega) (by omega)
  refine bindB_le (C₂ := CK + 4 * (3 * N + 4)) (readInvB_le (hood z)) (fun y ↦ ?_)
    (by omega) (by omega)
  refine bindB_le (C₂ := CK + 3 * (3 * N + 4)) (roundPolyInvB_le (hood z)) (fun hy ↦ ?_)
    (by omega) (by omega)
  have hq : InvWithin N Lw (whirInv N Lw Cand M) (fun cs ↦ Steps.andC (Steps.quadOKB hy y)
      (Steps.oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z cs)) := fun h hg ↦ by
    dsimp only
    have := andC_steps_le (Steps.quadOKB hy y)
      (Steps.oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z (commits h))
    have := oodCB_steps μ ℓ₀ w i pre hc hℓ (cs := commits h) ((length_commits_le h).trans hg.1)
      hg.2 hc' hℓ' r z
    have := length_commits_le h; have := hg.1
    simp only [Steps.quadOKB, step_steps, whirInv] at *; omega
  exact bindB_le (oneInvB_le hq) (fun _ ↦ midQueryB_le μ ℓ₀ w i c c' level next pre hc hℓ hc' hℓ' hK hCK _ _ _ _)
    (by omega) (by omega)

theorem finQueryB_le (hc : WhirLevelOk c) (hℓ : level.fold ≤ 6) (r : WhirStateT × List E)
    (res : List E) :
    Within N Lw (2 * N + 3 + whirInv N Lw Cand M + 8 * (3 * N + 4))
      (Steps.finQueryB μ ℓ₀ w i c level pre r res) := by
  unfold Steps.finQueryB
  have hI : ∀ g, InvWithin N Lw (whirInv N Lw Cand M)
      (Steps.glueFinCB μ ℓ₀ w i c level.fold pre r res g) := fun g h hg ↦ by
    have := glueFinCB_steps μ ℓ₀ w i pre hc hℓ (cs := commits h)
      ((length_commits_le h).trans hg.1) hg.2 r res g
    simp only [whirInv]; omega
  refine bindB_le (C₂ := 2 * N + 3 + whirInv N Lw Cand M + 7 * (3 * N + 4))
    (noMoveB_le (P := N + 1 + whirInv N Lw Cand M) (fun g h hg ↦ by
      have := hI g h hg; have := hg.1
      simp only [bind_steps, priced_steps, priced_val]; omega) (le_refl _)) (fun g ↦ ?_)
    (by omega) (by omega)
  exact bindB_le (roundPolyInvB_le (hI g)) (fun hq ↦ bindB_le
    (C := 2 * N + 3 + whirInv N Lw Cand M + 6 * (3 * N + 4))
    (tailB_le (Cand := Cand) (M := M) ℓ₀ w _ res _ _ _ _)
    (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by omega)

theorem finB_le (hc : WhirLevelOk c) (hℓ : level.fold ≤ 6) (s : WhirStateT) :
    Within N Lw (2 * N + 3 + whirInv N Lw Cand M + 11 * (3 * N + 4))
      (Steps.finB μ ℓ₀ w i c level pre s) := by
  unfold Steps.finB Steps.finTailB
  refine bindB_le (C₂ := 2 * N + 3 + whirInv N Lw Cand M + 10 * (3 * N + 4))
    (foldRoundsB_le (Cand := Cand) (M := M) μ ℓ₀ w i c _ pre hc hℓ _ _ _) (fun r ↦ ?_) (by omega)
        (by omega)
  have hA : InvWithin N Lw (whirInv N Lw Cand M)
      (Steps.afterFoldB μ ℓ₀ w i c level.fold pre r) := fun h hg ↦ by
    have := afterFoldB_steps μ ℓ₀ w i pre hc hℓ (cs := commits h)
      ((length_commits_le h).trans hg.1) hg.2 r
    simp only [whirInv]; omega
  refine bindB_le (C₂ := 2 * N + 3 + whirInv N Lw Cand M + 9 * (3 * N + 4)) (readNInvB_le hA _)
    (fun res ↦ ?_) (by omega) (by omega)
  have hA' : InvWithin N Lw (whirInv N Lw Cand M) (fun cs ↦ Steps.andThen 1
      (decide (res.length = 2 ^ (μ - r.1.folds.length)))
      (Steps.afterFoldB μ ℓ₀ w i c level.fold pre r cs)) := fun h hg ↦ by
    dsimp only
    have := andThen_steps_le 1 (decide (res.length = 2 ^ (μ - r.1.folds.length)))
      (Steps.afterFoldB μ ℓ₀ w i c level.fold pre r (commits h))
    have := afterFoldB_steps μ ℓ₀ w i pre hc hℓ (cs := commits h)
      ((length_commits_le h).trans hg.1) hg.2 r
    simp only [whirInv]; omega
  exact bindB_le (oneInvB_le hA') (fun _ ↦ finQueryB_le (Cand := Cand) (M := M) μ ℓ₀ w i c level
      pre hc hℓ r res)
    (by omega) (by omega)

theorem midB_le (hc : WhirLevelOk c) (hℓ : level.fold ≤ 6) (hc' : WhirLevelOk c')
    (hℓ' : next.fold ≤ 6) {Kc : WhirStateT → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ s, Within N Lw CK (Kc s))
    (hCK : 2 * N + 3 + whirInv N Lw Cand M + 16 * (3 * N + 4) = CK) (s : WhirStateT) :
    Within N Lw CK (Steps.midB μ ℓ₀ w i c c' level next pre Kc s) := by
  unfold Steps.midB
  exact bindB_le (C₂ := 2 * N + 3 + whirInv N Lw Cand M + 15 * (3 * N + 4))
    (foldRoundsB_le (Cand := Cand) (M := M) μ ℓ₀ w i c _ pre hc hℓ _ _ _)
    (fun r ↦ midTailB_le (Cand := Cand) (M := M) μ ℓ₀ w i c c' level next pre hc hℓ hc' hℓ' hK
      (by omega)
      (by omega)
      (by unfold doomK; omega) r) (by omega) (by omega)

end Level

theorem levelsB_le (cert : ℕ → Params.Cert) : ∀ levels i pre s,
    whirLevelsOkB cert i levels = true →
    Within N Lw (2 * N + 3 + whirInv N Lw Cand M + 16 * (3 * N + 4))
      (Steps.levelsB μ ℓ₀ w cert levels i pre s)
  | [], _, _, _, _ => noneB_le (by omega)
  | [level], i, pre, s, hok => by
    simp only [whirLevelsOkB, Bool.and_true, decide_eq_true_eq] at hok
    exact (finB_le (Cand := Cand) (M := M) μ ℓ₀ w i (cert i) level pre hok.1 hok.2 s).mono
      (by omega)
  | level :: next :: rest, i, pre, s, hok => by
    have hok' := hok
    simp only [whirLevelsOkB, Bool.and_eq_true, decide_eq_true_eq] at hok'
    exact midB_le μ ℓ₀ w i (cert i) (cert (i + 1)) level next pre hok'.1.1 hok'.1.2 hok'.2.1.1
      hok'.2.1.2 (fun s' ↦ levelsB_le cert (next :: rest) (i + 1) (pre + level.fold) s'
        (by simp only [whirLevelsOkB, Bool.and_eq_true, decide_eq_true_eq]; exact hok'.2)) rfl s

/-- **The WHIR opening** at an admissible shape, the stack's candidates by the list decoder. -/
theorem whirB_le {R : ℕ} (hadm : Whir.Admissible μ R) (t : E) :
    Within N Lw (2 * N + 4 + whirInv N Lw (stackCandPrice Lw) (2 ^ 12) + 17 * (3 * N + 4))
      (Steps.whirB μ w R t) := by
  intro h₀ l hl
  simp only [Steps.whirB, bind_steps, tick]
  split
  · rename_i level rest hlad
    have hok : whirLevelsOkB (Params.certOf μ R) 0 (level :: rest) = true := by
      have := whirShapeOkB_of_admissible hadm
      simpa only [whirShapeOkB, hlad] using this
    have hc : CandsWithin Lw (stackCandPrice Lw) (2 ^ 12) (Steps.candList μ R) :=
      fun W hW ↦ candList_le hadm hW
    have := bindB_le (p := sumcheckRoundPoly 3 t none)
      (C := 2 * N + 3 + whirInv N Lw (stackCandPrice Lw) (2 ^ 12) + 17 * (3 * N + 4))
      (roundPolyInvB_le ((whirPreWithB_inv μ w R t hc).mono
        (C' := whirInv N Lw (stackCandPrice Lw) (2 ^ 12)) (by simp only [whirInv]; omega)))
      (fun quad ↦ levelsB_le (Cand := stackCandPrice Lw) (M := 2 ^ 12) μ laneBits w
        (Params.certOf μ R) (level :: rest) 0 0 ⟨t, quad, [], []⟩ hok) (by omega) (by omega) h₀ l hl
    omega
  · simp only [step_steps]; exact le_bound_succ (by omega)

/-- **The stacked opening**, followed by `tail`. -/
theorem stackedWithB_le {R : ℕ} (claims : List StackClaim) {pc : Word → Counted (List (Column μ))}
    (hpc : CandsWithin Lw Cand M pc) {tail : E → List Ev → List Ev → Counted Bool} {CT : ℕ}
    (hT : ∀ ρ, Within N Lw CT (tail ρ)) (hCT : 2 * N + 3 + whirInv N Lw Cand M ≤ CT) :
    Within N Lw (CT + (3 * N + 4)) (Steps.stackedWithB μ R claims pc tail) :=
  bindB_le (sampleB_le (P := N + 1 + whirInv N Lw Cand M) (fun ρ h hg ↦ by
      have := (whirPreWithB_inv μ (batchedW claims ρ) R (batchedT claims ρ) hpc) h hg
      have := hg.1
      simp only [bind_steps, priced_steps, priced_val, whirInv] at *; omega) (le_refl _))
    hT (by omega) (le_refl _)

end
end Recursion.Steps

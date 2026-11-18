/-
  Recursion.Count.Doom.WhirCost

  The counted WHIR opening and the stacked opening within their constants.
-/

module

public import Recursion.Count.Doom.Whir
public import Recursion.Count.Doom.KeccakCost

/-!
# The WHIR opening's steps

A commitment invariant is read at the history's commitments (`InvWithin`). The level invariants,
whose lists are oracle calls, are within `2N + 25` steps; the stack's invariant reads the stack's
candidates, within `N + Cand + 2M + 4`. Both are within `WI = 2N + Cand + 2M + 40`, and the
reads that check them within `RI = 2N + 3 + WI`. Each definition of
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

theorem foldInvB_steps (s : WhirStateT) (lf : List E) (cs : List (ℕ × ℕ × Word)) :
    (Steps.foldInvB μ ℓ₀ w i c ℓ pre s lf cs).steps ≤ 6 := by
  unfold Steps.foldInvB
  have := andC_steps_le (Steps.andThen 1
      (decide (s.folds.length = pre + lf.length) && decide (lf.length ≤ ℓ) &&
        decide (c.κ + pre + ℓ = μ)) (Steps.quadOKB s.quad s.target)) (do
    let Λ ← step (listedO i cs (2 ^ (c.κ + c.R)))
    Steps.violC c Λ (Whir.Sound.rowsOf (ℓ - lf.length) (foldsN lf (laneOI i cs))) (runW w ℓ₀ s)
      s.target)
  have := andThen_steps_le 1 (decide (s.folds.length = pre + lf.length) && decide (lf.length ≤ ℓ) &&
        decide (c.κ + pre + ℓ = μ)) (Steps.quadOKB s.quad s.target)
  simp only [Steps.quadOKB, Steps.violC, bind_steps, step_steps] at *
  omega

theorem foldMidB_steps (s : WhirStateT) (lf : List E) (ch : E) (cs : List (ℕ × ℕ × Word)) :
    (Steps.foldMidB μ ℓ₀ w i c ℓ pre s lf ch cs).steps ≤ 4 := by
  unfold Steps.foldMidB
  refine (andThen_steps_le 1 _ _).trans ?_
  simp only [Steps.violC, bind_steps, step_steps]
  omega

theorem afterFoldB_steps (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) :
    (Steps.afterFoldB μ ℓ₀ w i c ℓ pre r cs).steps ≤ 10 := by
  unfold Steps.afterFoldB
  have := andC_steps_le (Steps.andC (Steps.foldInvB μ ℓ₀ w i c ℓ pre r.1 r.2 cs)
      (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) cs)) (step (decide (r.2.length = ℓ)))
  have := andC_steps_le (Steps.foldInvB μ ℓ₀ w i c ℓ pre r.1 r.2 cs)
      (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) cs)
  have := foldInvB_steps μ ℓ₀ w i c ℓ pre r.1 r.2 cs
  simp only [Steps.shapeOKB, step_steps] at *
  omega

theorem midCB_steps (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) :
    (Steps.midCB μ ℓ₀ w i c c' ℓ ℓ' pre r cs).steps ≤ 2 * cs.length + 14 := by
  unfold Steps.midCB
  simp only [bind_steps, getLast?_steps]
  split
  · simp only [Steps.andThen, bind_steps, tick]
    have := afterFoldB_steps μ ℓ₀ w i c ℓ pre r cs.dropLast
    split
    · simp only [bind_steps, priced_steps, priced_val]; omega
    · simp only [step_steps]; omega
  · simp only [step_steps]; omega

theorem oodCB_steps (r : WhirStateT × List E) (z : List E) (cs : List (ℕ × ℕ × Word)) :
    (Steps.oodCB μ ℓ₀ w i c c' ℓ ℓ' pre r z cs).steps ≤ 2 * cs.length + 19 := by
  unfold Steps.oodCB
  have := andC_steps_le (Steps.andC (Steps.midCB μ ℓ₀ w i c c' ℓ ℓ' pre r cs)
      (step (decide (z.length = c.κ)))) (do
    let Λ ← step (listedO (i + 1) cs (2 ^ (c'.κ + c'.R)))
    Steps.oodSepC c' Λ (Whir.Sound.rowsOf ℓ' (laneOI (i + 1) cs)) z)
  have := andC_steps_le (Steps.midCB μ ℓ₀ w i c c' ℓ ℓ' pre r cs) (step (decide (z.length = c.κ)))
  have := midCB_steps μ ℓ₀ w i c c' ℓ ℓ' pre r cs
  simp only [Steps.oodSepC, bind_steps, step_steps] at *
  omega

theorem glueCB_steps (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E)
    (g : List ℕ × E × List (List K)) (cs : List (ℕ × ℕ × Word)) :
    (Steps.glueCB μ ℓ₀ w i c c' ℓ ℓ' pre r z y hy g cs).steps ≤ 2 * cs.length + 25 := by
  unfold Steps.glueCB
  have := andC_steps_le (Steps.andC (Steps.quadOKB hy y)
    (Steps.oodCB μ ℓ₀ w i c c' ℓ ℓ' pre r z cs)) (do
    let Λ ← step (listedO (i + 1) cs (2 ^ (c'.κ + c'.R)))
    let st ← step (glueMid μ i r z y hy g.1 g.2.1 g.2.2 [])
    Steps.violC c' Λ (Whir.Sound.rowsOf ℓ' (laneOI (i + 1) cs)) (runW w ℓ₀ st) st.target)
  have := andC_steps_le (Steps.quadOKB hy y) (Steps.oodCB μ ℓ₀ w i c c' ℓ ℓ' pre r z cs)
  have := oodCB_steps μ ℓ₀ w i c c' ℓ ℓ' pre r z cs
  simp only [Steps.quadOKB, Steps.violC, bind_steps, step_steps] at *
  omega

theorem glueFinCB_steps (r : WhirStateT × List E) (res : List E)
    (g : List ℕ × E × List (List K)) (cs : List (ℕ × ℕ × Word)) :
    (Steps.glueFinCB μ ℓ₀ w i c ℓ pre r res g cs).steps ≤ 14 := by
  unfold Steps.glueFinCB
  refine (andC_steps_le _ _).trans ?_
  have := andThen_steps_le 1 (decide (res.length = 2 ^ (μ - r.1.folds.length)))
    (Steps.afterFoldB μ ℓ₀ w i c ℓ pre r cs)
  have := afterFoldB_steps μ ℓ₀ w i c ℓ pre r cs
  simp only [step_steps]
  omega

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
abbrev whirInv (N Cand M : ℕ) : ℕ := 2 * N + Cand + 2 * M + 40

theorem foldRoundsB_le (i : ℕ) (c : Params.Cert) (ℓ pre : ℕ) :
    ∀ n s lf, Within N Lw (2 * N + 3 + whirInv N Cand M + 5 * (3 * N + 4))
      (Steps.foldRoundsB μ ℓ₀ w i c ℓ pre (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ)) n s lf)
  | 0, _, _ => noneB_le (by omega)
  | n + 1, s, lf => by
    unfold Steps.foldRoundsB
    have hI : ∀ ch, InvWithin N Lw (whirInv N Cand M) (fun cs ↦ Steps.andC (Steps.andC
        (Steps.foldMidB μ ℓ₀ w i c ℓ pre s lf ch cs) (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) cs))
        (step (decide (lf.length + (n + 1) = ℓ)))) := fun ch h _ ↦ by
      dsimp only
      have := andC_steps_le (Steps.andC (Steps.foldMidB μ ℓ₀ w i c ℓ pre s lf ch (commits h))
        (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) (commits h)))
        (step (decide (lf.length + (n + 1) = ℓ)))
      have := andC_steps_le (Steps.foldMidB μ ℓ₀ w i c ℓ pre s lf ch (commits h))
        (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) (commits h))
      have := foldMidB_steps μ ℓ₀ w i c ℓ pre s lf ch (commits h)
      simp only [Steps.shapeOKB, step_steps, whirInv] at *
      omega
    refine bindB_le_consumes consumes_sampleChallenge
      (sampleB_le (C := 2 * N + 3 + whirInv N Cand M) (P := N + 1 + whirInv N Cand M)
        (fun ch h hg ↦ by
          have h1 := hI ch h hg; have := hg.1
          dsimp only at h1
          simp only [bind_steps, priced_steps, priced_val]; omega) (by omega))
      (fun ch ↦ bindB_le (C := 2 * N + 3 + whirInv N Cand M + 6 * (3 * N + 4))
        (roundPolyInvB_le (hI ch))
        (fun quad ↦ foldRoundsB_le i c ℓ pre n _ _) (by omega) (by omega)) (by omega)
      (by unfold doomK; omega)

theorem tailB_le (s : WhirStateT) (res : List E) : ∀ n τ x quad,
    Within N Lw (2 * N + 3 + whirInv N Cand M + 5 * (3 * N + 4)) (Steps.tailB ℓ₀ w s res n τ x quad)
  | 0, _, _, _ => noneB_le (by omega)
  | n + 1, τ, x, quad => by
    unfold Steps.tailB
    have hI : ∀ ch, InvWithin N Lw (whirInv N Cand M)
        (fun _ ↦ Steps.tailMidB ℓ₀ w s res τ n ch quad) := fun ch h _ ↦ by
      dsimp only
      have := tailMidB_steps ℓ₀ w s res τ n ch quad; simp only [whirInv]; omega
    refine bindB_le_consumes consumes_sampleChallenge
      (sampleB_le (P := 3) (fun ch h _ ↦ tailMidB_steps ℓ₀ w s res τ n ch quad) (le_refl _))
      (fun ch ↦ iteE_le 1 _ (C₁ := 1) (C₂ := 2 * N + 3 + whirInv N Cand M + 7 * (3 * N + 4))
        (noneB_le (le_refl 1))
        (bindB_le (roundPolyInvB_le (hI ch)) (fun quad' ↦ bindB_le
          (C := 2 * N + 3 + whirInv N Cand M + 6 * (3 * N + 4))
          (tailB_le s res n (τ ++ [ch]) (polyEval quad ch) quad') (fun _ ↦ noneB_le (le_refl 1))
          (by omega) (by omega)) (by omega) (by omega)) (by omega) (le_refl _))
      (by omega) (by unfold doomK; omega)

section Level

variable (i : ℕ) (c c' : Params.Cert) (level next : Whir.Level) (pre : ℕ)

theorem midQueryB_le {Kc : WhirStateT → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ s, Within N Lw CK (Kc s))
    (hCK : 2 * N + 3 + whirInv N Cand M + 4 * (3 * N + 4) ≤ CK) (r : WhirStateT × List E)
    (z : List E) (y : E) (hy : List E) :
    Within N Lw (CK + 2 * (3 * N + 4)) (Steps.midQueryB μ ℓ₀ w i c c' level next pre Kc r z y
        hy) := by
  unfold Steps.midQueryB
  have hI : ∀ g, InvWithin N Lw (whirInv N Cand M)
      (Steps.glueCB μ ℓ₀ w i c c' level.fold next.fold pre r z y hy g) := fun g h hg ↦ by
    have := glueCB_steps μ ℓ₀ w i c c' level.fold next.fold pre r z y hy g (commits h)
    have := length_commits_le h; have := hg.1
    simp only [whirInv]; omega
  refine bindB_le (C₂ := CK + (3 * N + 4))
    (noMoveB_le (P := N + 1 + whirInv N Cand M) (fun g h hg ↦ by
      have := hI g h hg; have := hg.1
      simp only [bind_steps, priced_steps, priced_val]; omega) (le_refl _)) (fun g ↦ ?_)
    (by omega) (by omega)
  exact bindB_le (roundPolyInvB_le (hI g)) (fun hq ↦ hK _) (by omega) (by omega)

theorem midTailB_le {Kc : WhirStateT → List Ev → List Ev → Counted Bool} {CK C : ℕ}
    (hK : ∀ s, Within N Lw CK (Kc s))
    (hCK : 2 * N + 3 + whirInv N Cand M + 4 * (3 * N + 4) ≤ CK)
    (h1 : 2 * N + 3 + whirInv N Cand M + (3 * N + 4) ≤ C)
    (h2 : CK + 7 * (3 * N + 4) ≤ C + doomK N) (r : WhirStateT × List E) :
    Within N Lw C (Steps.midTailB μ ℓ₀ w i c c' level next pre Kc r) := by
  unfold Steps.midTailB
  have hmid : InvWithin N Lw (whirInv N Cand M)
      (Steps.midCB μ ℓ₀ w i c c' level.fold next.fold pre r) := fun h hg ↦ by
    have := midCB_steps μ ℓ₀ w i c c' level.fold next.fold pre r (commits h)
    have := length_commits_le h; have := hg.1
    simp only [whirInv]; omega
  have hood : ∀ z, InvWithin N Lw (whirInv N Cand M)
      (Steps.oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z) := fun z h hg ↦ by
    have := oodCB_steps μ ℓ₀ w i c c' level.fold next.fold pre r z (commits h)
    have := length_commits_le h; have := hg.1
    simp only [whirInv]; omega
  refine bindB_le_consumes (C₂ := CK + 6 * (3 * N + 4)) (consumes_readCommitment _ _)
    (oneInvB_le hmid) (fun _ ↦ ?_) h1 (by omega)
  refine bindB_le (C₂ := CK + 5 * (3 * N + 4))
    (noMoveB_le (P := N + 1 + whirInv N Cand M) (fun z h hg ↦ by
      have := hood z h hg; have := hg.1
      simp only [bind_steps, priced_steps, priced_val]; omega) (le_refl _)) (fun z ↦ ?_)
    (by omega) (by omega)
  refine bindB_le (C₂ := CK + 4 * (3 * N + 4)) (readInvB_le (hood z)) (fun y ↦ ?_)
    (by omega) (by omega)
  refine bindB_le (C₂ := CK + 3 * (3 * N + 4)) (roundPolyInvB_le (hood z)) (fun hy ↦ ?_)
    (by omega) (by omega)
  have hq : InvWithin N Lw (whirInv N Cand M) (fun cs ↦ Steps.andC (Steps.quadOKB hy y)
      (Steps.oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z cs)) := fun h hg ↦ by
    dsimp only
    have := andC_steps_le (Steps.quadOKB hy y)
      (Steps.oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z (commits h))
    have := oodCB_steps μ ℓ₀ w i c c' level.fold next.fold pre r z (commits h)
    have := length_commits_le h; have := hg.1
    simp only [Steps.quadOKB, step_steps, whirInv] at *; omega
  exact bindB_le (oneInvB_le hq) (fun _ ↦ midQueryB_le μ ℓ₀ w i c c' level next pre hK hCK _ _ _ _)
    (by omega) (by omega)

theorem finQueryB_le (r : WhirStateT × List E) (res : List E) :
    Within N Lw (2 * N + 3 + whirInv N Cand M + 8 * (3 * N + 4))
      (Steps.finQueryB μ ℓ₀ w i c level pre r res) := by
  unfold Steps.finQueryB
  have hI : ∀ g, InvWithin N Lw (whirInv N Cand M)
      (Steps.glueFinCB μ ℓ₀ w i c level.fold pre r res g) := fun g h hg ↦ by
    have := glueFinCB_steps μ ℓ₀ w i c level.fold pre r res g (commits h)
    simp only [whirInv]; omega
  refine bindB_le (C₂ := 2 * N + 3 + whirInv N Cand M + 7 * (3 * N + 4))
    (noMoveB_le (P := N + 1 + whirInv N Cand M) (fun g h hg ↦ by
      have := hI g h hg; have := hg.1
      simp only [bind_steps, priced_steps, priced_val]; omega) (le_refl _)) (fun g ↦ ?_)
    (by omega) (by omega)
  exact bindB_le (roundPolyInvB_le (hI g)) (fun hq ↦ bindB_le
    (C := 2 * N + 3 + whirInv N Cand M + 6 * (3 * N + 4))
    (tailB_le (Cand := Cand) (M := M) ℓ₀ w _ res _ _ _ _)
    (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by omega)

theorem finB_le (s : WhirStateT) :
    Within N Lw (2 * N + 3 + whirInv N Cand M + 11 * (3 * N + 4))
      (Steps.finB μ ℓ₀ w i c level pre s) := by
  unfold Steps.finB Steps.finTailB
  refine bindB_le (C₂ := 2 * N + 3 + whirInv N Cand M + 10 * (3 * N + 4))
    (foldRoundsB_le (Cand := Cand) (M := M) μ ℓ₀ w i c _ pre _ _ _) (fun r ↦ ?_) (by omega)
        (by omega)
  have hA : InvWithin N Lw (whirInv N Cand M)
      (Steps.afterFoldB μ ℓ₀ w i c level.fold pre r) := fun h hg ↦ by
    have := afterFoldB_steps μ ℓ₀ w i c level.fold pre r (commits h)
    simp only [whirInv]; omega
  refine bindB_le (C₂ := 2 * N + 3 + whirInv N Cand M + 9 * (3 * N + 4)) (readNInvB_le hA _)
    (fun res ↦ ?_) (by omega) (by omega)
  have hA' : InvWithin N Lw (whirInv N Cand M) (fun cs ↦ Steps.andThen 1
      (decide (res.length = 2 ^ (μ - r.1.folds.length)))
      (Steps.afterFoldB μ ℓ₀ w i c level.fold pre r cs)) := fun h hg ↦ by
    dsimp only
    have := andThen_steps_le 1 (decide (res.length = 2 ^ (μ - r.1.folds.length)))
      (Steps.afterFoldB μ ℓ₀ w i c level.fold pre r (commits h))
    have := afterFoldB_steps μ ℓ₀ w i c level.fold pre r (commits h)
    simp only [whirInv]; omega
  exact bindB_le (oneInvB_le hA') (fun _ ↦ finQueryB_le (Cand := Cand) (M := M) μ ℓ₀ w i c level
      pre r res)
    (by omega) (by omega)

theorem midB_le {Kc : WhirStateT → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ s, Within N Lw CK (Kc s))
    (hCK : 2 * N + 3 + whirInv N Cand M + 16 * (3 * N + 4) = CK) (s : WhirStateT) :
    Within N Lw CK (Steps.midB μ ℓ₀ w i c c' level next pre Kc s) := by
  unfold Steps.midB
  exact bindB_le (C₂ := 2 * N + 3 + whirInv N Cand M + 15 * (3 * N + 4))
    (foldRoundsB_le (Cand := Cand) (M := M) μ ℓ₀ w i c _ pre _ _ _)
    (fun r ↦ midTailB_le (Cand := Cand) (M := M) μ ℓ₀ w i c c' level next pre hK (by omega)
      (by omega)
      (by unfold doomK; omega) r) (by omega) (by omega)

end Level

theorem levelsB_le (cert : ℕ → Params.Cert) : ∀ levels i pre s,
    Within N Lw (2 * N + 3 + whirInv N Cand M + 16 * (3 * N + 4))
      (Steps.levelsB μ ℓ₀ w cert levels i pre s)
  | [], _, _, _ => noneB_le (by omega)
  | [level], i, pre, s => (finB_le (Cand := Cand) (M := M) μ ℓ₀ w i (cert i) level pre s).mono
    (by omega)
  | level :: next :: rest, i, pre, s =>
    midB_le μ ℓ₀ w i (cert i) (cert (i + 1)) level next pre
      (fun s' ↦ levelsB_le cert (next :: rest) (i + 1) (pre + level.fold) s') rfl s

/-- **The WHIR opening** at an admissible shape, the stack's candidates by the list decoder. -/
theorem whirB_le {R : ℕ} (hadm : Whir.Admissible μ R) (t : E) :
    Within N Lw (2 * N + 4 + whirInv N (stackCandPrice Lw) (2 ^ 12) + 17 * (3 * N + 4))
      (Steps.whirB μ w R t) := by
  intro h₀ l hl
  simp only [Steps.whirB, bind_steps, tick]
  split
  · rename_i level rest _
    have hc : CandsWithin Lw (stackCandPrice Lw) (2 ^ 12) (Steps.candList μ R) :=
      fun W hW ↦ candList_le hadm hW
    have := bindB_le (p := sumcheckRoundPoly 3 t none)
      (C := 2 * N + 3 + whirInv N (stackCandPrice Lw) (2 ^ 12) + 17 * (3 * N + 4))
      (roundPolyInvB_le ((whirPreWithB_inv μ w R t hc).mono
        (C' := whirInv N (stackCandPrice Lw) (2 ^ 12)) (by simp only [whirInv]; omega)))
      (fun quad ↦ levelsB_le (Cand := stackCandPrice Lw) (M := 2 ^ 12) μ laneBits w
        (Params.certOf μ R) (level :: rest) 0 0 ⟨t, quad, [], []⟩) (by omega) (by omega) h₀ l hl
    omega
  · simp only [step_steps]; exact le_bound_succ (by omega)

/-- **The stacked opening**, followed by `tail`. -/
theorem stackedWithB_le {R : ℕ} (claims : List StackClaim) {pc : Word → Counted (List (Column μ))}
    (hpc : CandsWithin Lw Cand M pc) {tail : E → List Ev → List Ev → Counted Bool} {CT : ℕ}
    (hT : ∀ ρ, Within N Lw CT (tail ρ)) (hCT : 2 * N + 3 + whirInv N Cand M ≤ CT) :
    Within N Lw (CT + (3 * N + 4)) (Steps.stackedWithB μ R claims pc tail) :=
  bindB_le (sampleB_le (P := N + 1 + whirInv N Cand M) (fun ρ h hg ↦ by
      have := (whirPreWithB_inv μ (batchedW claims ρ) R (batchedT claims ρ) hpc) h hg
      have := hg.1
      simp only [bind_steps, priced_steps, priced_val, whirInv] at *; omega) (le_refl _))
    hT (by omega) (le_refl _)

end
end Recursion.Steps

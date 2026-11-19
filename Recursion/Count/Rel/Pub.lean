/-
  Recursion.Count.Rel.Pub

  The counted public-input relations decide leanVM's, within their prices.
-/

module

public import RecursionStatement.Count.Rel.Pub
public import Recursion.Count.Rel.LeanIsaCost
public import Recursion.Count.Rel.KeccakZero
public import RecursionStatement.Doom.Pub

/-!
# The public-input phase's relations: values and steps

`wireHoldsC` decides `WireHolds` (`wireHoldsC_iff`: on an output lane by leanVM's reading of the
derived column, on any other column by the stack claim, whose weight reads only the first
`stackLog` coordinates of its point, `eqEval_take`), `pubLinesC` and `auxLeanIsaC` decide
`PublicLinesHold` and `auxAt`; at sizes whose stack has at most `30` variables a claim is within
`wirePrice` (`wireHoldsC_steps_le`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open CompPoly Recursion.Counted

@[expose] public section

theorem zipWith_take_length {α β γ : Type} (f : α → β → γ) :
    ∀ (l : List α) (r : List β), List.zipWith f (l.take r.length) r = List.zipWith f l r
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: r => by
    simp only [List.length_cons, List.take_succ_cons, List.zipWith_cons_cons,
      zipWith_take_length f l r]

theorem eqEval_take (l r : List E) : eqEval (l.take r.length) r = eqEval l r := by
  unfold eqEval
  rw [zipWith_take_length]

theorem length_boolPoint (μ x : ℕ) : (boolPoint μ x).length = μ := by
  simp [boolPoint]

theorem eqStackHoldsC_iff (μ : ℕ) (pt : List E) (v : E) (q : Column μ) :
    (eqStackHoldsC μ pt v q).val = true ↔ StackClaim.Holds μ (fun x ↦ eqEval pt x, v) q := by
  simp only [eqStackHoldsC, bind_val, sumFin_val, priced_val, step_val, StackClaim.Holds]
  exact decide_eq_true_iff

theorem eqStackHoldsC_steps_le (μ : ℕ) (pt : List E) (v : E) (q : Column μ) :
    (eqStackHoldsC μ pt v q).steps ≤ 2 ^ μ * (4 * μ + 7) + 1 + 1 := by
  have := sumFin_steps_le (n := 2 ^ μ) (B := 4 * μ + 6) (f := fun x ↦ (do
    let b ← priced (μ + 1) (boolPoint μ x)
    let w ← priced (3 * μ + 2) (eqEval pt b)
    priced 3 (w * ofK (q.values.getD x 0)) : Counted E)) fun x ↦ by
      simp only [bind_steps, priced_steps]; omega
  simp only [eqStackHoldsC, bind_steps, step_steps]
  rw [show 4 * μ + 7 = 4 * μ + 6 + 1 from rfl]
  omega

variable (prog : LeanIsaProgram) (s : Sizes)

theorem outColumn_val (q : Column (verifierLayout prog s).stackLog) (l : Fin 25) :
    (Vector.ofFn fun x : Fin (2 ^ s.τ 5) ↦ (leanIsaCellC prog s (stackOrder prog s) (toI prog s q)
      (outCol l) x).val) = ((leanIsaInstance prog s).column (toI prog s q) (outCol l)).values := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact (leanIsaCellC_val prog s (toI prog s q) (outCol l) ⟨i, hi⟩).trans rfl

theorem wireHoldsC_iff (q : Column (verifierLayout prog s).stackLog) (c : Verifier.ColumnClaim) :
    (wireHoldsC prog s (stackOrder prog s) q c).val = true ↔ WireHolds prog s c q := by
  unfold wireHoldsC WireHolds
  simp only [bind_val, priced_val, tick]
  by_cases hm : c.column ∈ keccakOutputColumns
  · simp only [hm, decide_true, ↓reduceIte]
    by_cases hl : c.point.length = s.τ 5
    · simp only [hl, ↓reduceDIte, bind_val, step_val, decide_eq_true_iff, ofFn_val,
        outColumn_val, exists_true_left]
      exact Iff.of_eq (congrArg (fun z ↦ z = c.value) (eval₂MleC_val _ _ _))
    · simp only [hl, ↓reduceDIte, bind_val, step_val, Bool.false_eq_true, false_iff]
      rintro ⟨h, -⟩
      exact h.elim
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, bind_val, priced_val]
    rw [eqStackHoldsC_iff]
    unfold StackClaim.Holds ColumnClaim.stackClaim
    have h : ∀ x : ℕ, eqEval ((((verifierLayout prog s).placement c.column).stackPoint c.point
        (verifierLayout prog s).stackLog).take (verifierLayout prog s).stackLog)
          (boolPoint (verifierLayout prog s).stackLog x) =
        eqEval (((verifierLayout prog s).placement c.column).stackPoint c.point
          (verifierLayout prog s).stackLog) (boolPoint (verifierLayout prog s).stackLog x) :=
      fun x ↦ by
        have := eqEval_take (((verifierLayout prog s).placement c.column).stackPoint c.point
          (verifierLayout prog s).stackLog) (boolPoint (verifierLayout prog s).stackLog x)
        rwa [length_boolPoint] at this
    simp only [h]

theorem claimsHoldC_val (cl : List Verifier.ColumnClaim)
    (q : Column (verifierLayout prog s).stackLog) :
    (claimsHoldC prog s (stackOrder prog s) cl q).val = Doom.claimsHoldB prog s cl q := by
  simp only [claimsHoldC, all_val, Doom.claimsHoldB]
  congr 1
  funext c
  exact Bool.eq_iff_iff.mpr ((wireHoldsC_iff prog s q c).trans decide_eq_true_iff.symm)

theorem pubLinesC_val (input : PublicInput) (q : Column (verifierLayout prog s).stackLog) :
    (pubLinesC prog s (stackOrder prog s) input q).val =
      decide ((leanIsaInstance prog s).PublicLinesHold input (toI prog s q)) :=
  publicLinesHoldC_val (leanIsaCellC_readsAs prog s (toI prog s q)) input

theorem auxLeanIsaC_val (p : List E) (q : Column (verifierLayout prog s).stackLog) :
    (auxLeanIsaC prog s (stackOrder prog s) p q).val = Doom.auxB prog s p q :=
  Bool.eq_iff_iff.mpr ((auxAtC_iff (leanIsaCellC_readsAs prog s (toI prog s q)) p).trans
    decide_eq_true_iff.symm)

/-! ## Steps -/

variable {prog s} (hμ : leanIsaμ prog s ≤ 30)

include hμ in
theorem wireHoldsC_steps_le (q : Column (verifierLayout prog s).stackLog)
    (c : Verifier.ColumnClaim) : (wireHoldsC prog s (stackOrder prog s) q c).steps ≤ wirePrice := by
  have hμ' : (verifierLayout prog s).stackLog ≤ 30 := by rw [stackLog_verifierLayout]; exact hμ
  have h5 : s.τ 5 ≤ 30 := (height_le_μ prog s (opIdx 5)).trans hμ
  have hp5 : 2 ^ s.τ 5 ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) h5
  have hpμ : 2 ^ (verifierLayout prog s).stackLog ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hμ'
  unfold wireHoldsC wirePrice
  simp only [bind_steps, priced_steps, priced_val]
  by_cases hm : c.column ∈ keccakOutputColumns
  · simp only [hm, decide_true, ↓reduceIte, bind_steps, tick_steps]
    split
    · rename_i hl
      have h1 := ofFn_steps_le (n := 2 ^ s.τ 5) (B := cellPrice) (f := fun x ↦
        leanIsaCellC prog s (stackOrder prog s) (toI prog s q)
          (outCol ⟨(c.column - 113) % 25, Nat.mod_lt _ (by norm_num)⟩) x)
        fun x ↦ leanIsaCellC_steps_le hμ _ _ _
      have h2 := eval₂MleC_steps_le (ofFn (2 ^ s.τ 5) fun x ↦ leanIsaCellC prog s
        (stackOrder prog s) (toI prog s q)
          (outCol ⟨(c.column - 113) % 25, Nat.mod_lt _ (by norm_num)⟩) x).val (algebraMap K E)
          (⟨c.point.toArray, by simpa using hl⟩ : Vector E (s.τ 5))
      have h3 : 2 ^ s.τ 5 * (cellPrice + 1) ≤ 2 ^ 30 * (cellPrice + 1) := Nat.mul_le_mul_right _ hp5
      have h4 : mlePrice (s.τ 5) ≤ mlePrice 30 := by unfold mlePrice; omega
      simp only [bind_steps, step_steps]
      omega
    · simp only [step_steps]; omega
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, bind_steps, priced_steps,
      priced_val]
    have h1 := eqStackHoldsC_steps_le (verifierLayout prog s).stackLog
      (((verifierLayout prog s).placement c.column).stackPoint c.point
        (verifierLayout prog s).stackLog |>.take (verifierLayout prog s).stackLog) c.value q
    have h2 : 2 ^ (verifierLayout prog s).stackLog * (4 * (verifierLayout prog s).stackLog + 7) ≤
        2 ^ 30 * (31 + 92 + 3 + 3) := Nat.mul_le_mul hpμ (by omega)
    omega

include hμ in
theorem claimsHoldC_steps_le (cl : List Verifier.ColumnClaim)
    (q : Column (verifierLayout prog s).stackLog) :
    (claimsHoldC prog s (stackOrder prog s) cl q).steps ≤ cl.length * (wirePrice + 1) + 1 :=
  all_steps_le _ _ _ fun c _ ↦ wireHoldsC_steps_le hμ q c

include hμ in
theorem pubLinesC_steps_le (input : PublicInput) (q : Column (verifierLayout prog s).stackLog) :
    (pubLinesC prog s (stackOrder prog s) input q).steps ≤ linesPrice cellPrice 3 :=
  publicLinesHoldC_steps_le (I := leanIsaInstance prog s)
    (cell := leanIsaCellC prog s (stackOrder prog s) (toI prog s q)) (Rc := cellPrice)
    (fun c x ↦ leanIsaCellC_steps_le hμ (toI prog s q) c x) input

include hμ in
theorem auxLeanIsaC_steps_le (p : List E) (q : Column (verifierLayout prog s).stackLog) :
    (auxLeanIsaC prog s (stackOrder prog s) p q).steps ≤ 30 + 20 + holdsOnPrice cellPrice 30 30 :=
  auxAtC_steps_le (I := leanIsaInstance prog s)
    (cell := leanIsaCellC prog s (stackOrder prog s) (toI prog s q)) (Rc := cellPrice)
    (fun c x ↦ leanIsaCellC_steps_le hμ (toI prog s q) c x) (fun r hr ↦ by
    simp only [Option.mem_def, Option.some.injEq] at hr
    subst hr
    exact (height_le_μ prog s (opIdx 5)).trans hμ) p

end
end Recursion.Steps

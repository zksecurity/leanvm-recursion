/-
  Recursion.Count.Doom.Bus

  The counted bus phase and table sumcheck compute their doom.
-/

module

public import RecursionStatement.Count.Doom.Bus
public import Recursion.Count.Doom.Rules

/-!
# The counted bus phase's values

Each counted definition of `RecursionStatement/Count/Doom/Bus.lean` computes the doom of the same
name at its parts' values (`readNB_val₂`, …, `busTableB_val₂`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.TableSumcheck
open LeanVM.Protocol.LeanIsa CompPoly Recursion.Doom
open Recursion.Counted

@[expose] public section

theorem readNB_val₂ (P : List Ev → Counted Bool) :
    ∀ n, val₂ (Steps.readNB P n) = Doom.readNB (fun h ↦ (P h).val) n
  | 0 => noneB_val₂
  | n + 1 => by
    simp only [Steps.readNB, Doom.readNB, bindB_val₂, readB_val₂, noneB_val₂, readNB_val₂ P n]

section Sumcheck

variable {I : M3Instance} (cl : Word → Counted (List (∀ i, TheOracle I i))) {X : Type} (d : ℕ)
  (rel : (j : ℕ) → SumcheckRound.Stmt X E j → (∀ i, TheOracle I i) → Bool)

theorem wireRoundPolyB_val₂ (j : ℕ) (s : SumcheckRound.Stmt X E j) (eq : Option E) :
    val₂ (Steps.wireRoundPolyB cl d rel j s eq) =
      Doom.wireRoundPolyB (fun W ↦ (cl W).val) d rel j s eq := by
  cases eq <;> simp only [Steps.wireRoundPolyB, Doom.wireRoundPolyB, bindB_val₂, readB_val₂,
    noneB_val₂, readNB_val₂, hdoomB_val]

theorem roundChallengeB_val₂ (j : ℕ) (s : SumcheckRound.Stmt X E j) (msg : List E) :
    val₂ (Steps.roundChallengeB cl rel j s msg) =
      Doom.roundChallengeB (fun W ↦ (cl W).val) rel j s msg := by
  simp only [Steps.roundChallengeB, Doom.roundChallengeB, sampleB_val₂, hdoomB_val]

theorem sumcheckPostB_val (x : X) (m : ℕ) {j : ℕ} (cv : Vector E j) (r : List E × E)
    (h : List Ev) : (Steps.sumcheckPostB cl rel x m cv r h).val =
      Doom.sumcheckPostB (fun W ↦ (cl W).val) rel x m cv r h := by
  simp only [Steps.sumcheckPostB, Doom.sumcheckPostB, andThen_val, hdoomB_val]

theorem wireSumcheckB_val₂ (x : X) (m : ℕ) :
    ∀ (eqs : List (Option E)) (j : ℕ) (cv : Vector E j) (claim : E),
      val₂ (Steps.wireSumcheckB cl d rel x m eqs j cv claim) =
        Doom.wireSumcheckB (fun W ↦ (cl W).val) d rel x m eqs j cv claim
  | [], _, _, _ => noneB_val₂
  | eq :: eqs, j, cv, claim => by
    simp only [Steps.wireSumcheckB, Doom.wireSumcheckB, bindB_val₂, wireRoundPolyB_val₂,
      roundChallengeB_val₂, noneB_val₂, wireSumcheckB_val₂ x m eqs]

end Sumcheck

section Gkr

variable {I : M3Instance} (cl : Word → Counted (List (∀ i, TheOracle I i))) {X : Type} {μ : ℕ}
  (leaves : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ)
  (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))

section Track

variable {ρ m : ℕ} (T : Gkr.RiderTrack μ riders ρ m)

theorem interpB_val₂ [∀ x o χ i u, Decidable (T.invU x o χ i u)] (base : X × (Vector E m × (Fin 3 → CMlPolynomialEval E ρ))) :
    ∀ (n i : ℕ) (pre : Vector E i), val₂ (Steps.interpB cl leaves riders T base n i pre) =
      Doom.interpB (fun W ↦ (cl W).val) leaves riders T base n i pre
  | 0, _, _ => noneB_val₂
  | n + 1, i, pre => by
    simp only [Steps.interpB, Doom.interpB, bindB_val₂, sampleB_val₂, hdoomB_val, noneB_val₂,
      interpB_val₂ base n]

variable [∀ x o j v, Decidable (T.inv x o j v)] [∀ x o χ i u, Decidable (T.invU x o χ i u)]
  (data : X)

theorem stepB_val₂ (s : GkrState) :
    val₂ (Steps.stepB cl leaves riders T data s) =
      Doom.stepB (fun W ↦ (cl W).val) leaves riders T data s := by
  simp only [Steps.stepB, Doom.stepB, iteD_val₂, bindB_val₂, sampleB_val₂, hdoomB_val,
    wireSumcheckB_val₂, readNB_val₂, sumcheckPostB_val, andThen_val, noneB_val₂, interpB_val₂]

end Track

variable (data : X)

theorem walkStepB_val₂ (n m : ℕ) (h : m + n = μ) (s : GkrState) :
    val₂ (Steps.walkStepB cl leaves riders data n m h s) =
      Doom.walkStepB (fun W ↦ (cl W).val) leaves riders data n m h s :=
  stepB_val₂ cl leaves riders _ data s

theorem gkrLayersB_val₂ : ∀ (n m : ℕ) (h : m + n = μ) (s : GkrState),
    val₂ (Steps.gkrLayersB cl leaves riders data n m h s) =
      Doom.gkrLayersB (fun W ↦ (cl W).val) leaves riders data n m h s
  | 0, _, _, _ => noneB_val₂
  | 1, m, h, s => by
    simp only [Steps.gkrLayersB, Doom.gkrLayersB, bindB_val₂, walkStepB_val₂]
    rfl
  | n + 2, m, h, s => by
    simp only [Steps.gkrLayersB, Doom.gkrLayersB]
    split
    · simp only [bindB_val₂, walkStepB_val₂, gkrLayersB_val₂ (n + 1) (m + 1)]
    · simp only [bindB_val₂, walkStepB_val₂, gkrLayersB_val₂ n (m + 2)]

end Gkr

section Phase

variable (I : M3Instance) (hI : Bus.Conditions I) (cl : Word → Counted (List (∀ i, TheOracle I i)))
  (input : I.Stmt) (layout : Verifier.Layout)

theorem abB_val₂ : val₂ (Steps.abB I cl input) = Doom.abB I (fun W ↦ (cl W).val) input := by
  simp only [Steps.abB, Doom.abB, noMoveB_val₂, hdoomB_val]

theorem abB4_val₂ : val₂ (Steps.abB4 I cl input) = Doom.abB4 I (fun W ↦ (cl W).val) input := by
  simp only [Steps.abB4, Doom.abB4, bindB_val₂, abB_val₂, noneB_val₂]

theorem gkrB_val₂ (data : Bus.Data I) :
    val₂ (Steps.gkrB I cl data) = Doom.gkrB I (fun W ↦ (cl W).val) data := by
  simp only [Steps.gkrB, Doom.gkrB, bindB_val₂, readB_val₂, hdoomB_val, orC_val, step_val,
    iteE_val₂, noneB_val₂, gkrLayersB_val₂]
  rfl

theorem busAtB_val (w : BusWit) (h : List Ev) :
    (Steps.busAtB I hI cl input w h).val = Doom.busAtB I hI (fun W ↦ (cl W).val) input w h := by
  simp only [Steps.busAtB, Doom.busAtB, andThen_val, hdoomB_val]

theorem busTailB4_val₂ (dK : BusWit → List Ev → List Ev → Counted Bool) (alphas : List E)
    (beta : E) (x : E × List E × List E) :
    val₂ (Steps.busTailB4 I hI cl input dK alphas beta x) =
      Doom.busTailB4 I hI (fun W ↦ (cl W).val) input (fun w ↦ val₂ (dK w)) alphas beta x := by
  obtain ⟨countRoot, point, values⟩ := x
  simp only [Steps.busTailB4, Doom.busTailB4, bindB_val₂, noneB_val₂, readNB_val₂, readB_val₂,
    andThen_val, hdoomB_val, busAtB_val]

theorem busThenB4_val₂ (dK : BusWit → List Ev → List Ev → Counted Bool) :
    val₂ (Steps.busThenB4 I hI cl input layout dK) =
      Doom.busThenB4 I hI (fun W ↦ (cl W).val) input layout (fun w ↦ val₂ (dK w)) := by
  simp only [Steps.busThenB4, Doom.busThenB4, bindB_val₂, abB4_val₂, iteD_val₂, gkrB_val₂,
    busTailB4_val₂]

theorem tableTermsB_val₂ : ∀ (P : List Ev → Counted Bool) (rows : List (Table × ℕ × List Form × E)),
    val₂ (Steps.tableTermsB P rows) = Doom.tableTermsB (fun h ↦ (P h).val) rows
  | _, [] => noneB_val₂
  | P, (table, _, _, _) :: rest => by
    simp only [Steps.tableTermsB, Doom.tableTermsB, bindB_val₂, readNB_val₂]
    congr 1
    funext evaluations
    rw [tableTermsB_val₂ _ rest]
    simp only [andThen_val]

theorem tableSumcheckB_val₂ (w : BusWit) (ξ : E) :
    val₂ (Steps.tableSumcheckB I hI cl input layout w ξ) =
      Doom.tableSumcheckB I hI (fun W ↦ (cl W).val) input layout w ξ := by
  simp only [Steps.tableSumcheckB, Doom.tableSumcheckB, bindB_val₂, wireSumcheckB_val₂,
    tableTermsB_val₂, sumcheckPostB_val, noneB_val₂]

theorem tablePhaseB_val₂ (w : BusWit) :
    val₂ (Steps.tablePhaseB I hI cl input layout w) =
      Doom.tablePhaseB I hI (fun W ↦ (cl W).val) input layout w := by
  simp only [Steps.tablePhaseB, Doom.tablePhaseB, bindB_val₂, sampleB_val₂, hdoomB_val,
    tableSumcheckB_val₂, noneB_val₂]

end Phase

theorem busTableB_val₂ (prog : LeanIsaProgram) (s : Sizes)
    (fl : Option (KeccakRegion (shape prog s)))
    (cl : Word → Counted (List (∀ i, TheOracle (leanIsaWith prog s fl) i))) (input : PublicInput) :
    val₂ (Steps.busTableB prog s fl cl input) =
      Doom.busTableB prog s fl (fun W ↦ (cl W).val) input := by
  simp only [Steps.busTableB, Doom.busTableB, busThenB4_val₂, iteD_val₂, tablePhaseB_val₂]

end
end Recursion.Steps

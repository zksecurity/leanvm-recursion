/-
  Recursion.Density.FrontBus

  The bus phase and the table sumcheck read the candidates only as a conjunction over those of
  the first word.
-/

module

public import Recursion.Density.Form

/-!
# The bus phase and the table sumcheck

For a family of candidate lists `rd o` of the first word, each executable doom of the bus phase
and the table sumcheck at `rd o` has the form of `FormD`: `formD_busThenB4` (for a continuation of
that form), `formD_tablePhaseB`, and `formD_busTableB` at the leanISA instance. `form_step` is one
step of the closure principle of `Recursion.Density.Form`.
-/

namespace Recursion.Density

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.TableSumcheck
open LeanVM.Protocol.LeanIsa Recursion.Doom CompPoly

/-- **One step of the closure principle**: a rule of the executable dooms, or an atom that does
not read the candidates. -/
macro "form_step" : tactic => `(tactic| first
  | exact formD_noneB
  | exact formD_false
  | exact formD_true
  | exact formH_const _ fun _ _ _ ↦ rfl
  | refine formD_bindB _ ?_ fun _ ↦ ?_
  | refine formD_readB fun _ ↦ ?_
  | refine formD_sampleB fun _ ↦ ?_
  | refine formD_queryB fun _ ↦ ?_
  | refine formD_oneB ?_
  | refine formD_noMoveB _ fun _ ↦ ?_
  | refine formD_stackShape ?_
  | refine formD_ite ?_ ?_
  | refine formD_dite (fun _ ↦ ?_) (fun _ ↦ ?_)
  | refine formH_and ?_ ?_
  | refine formH_or_left _ ?_
  | refine formH_ite ?_ ?_
  | exact formH_hdoomB _ _)

@[expose] public section

variable {ι : Type}

/-! ## Reads -/

theorem formD_readNB {γ : Type} {rd : ι → Word → List γ} {P : ι → List Ev → Bool}
    (hP : FormH rd P) : ∀ n, FormD rd fun o ↦ readNB (P o) n
  | 0 => formD_noneB
  | n + 1 => by
    simp only [readNB]
    exact formD_bindB _ (formD_readB fun _ ↦ hP) fun _ ↦
      formD_bindB _ (formD_readNB hP n) fun _ ↦ formD_noneB

/-! ## The wire's sumcheck -/

section Sumcheck

variable {I : M3Instance} {rd : ι → Word → List (∀ j, TheOracle I j)} {X : Type} (d : ℕ)
  (rel : (j : ℕ) → SumcheckRound.Stmt X E j → (∀ i, TheOracle I i) → Bool)

theorem formD_wireRoundPolyB (j : ℕ) (s : SumcheckRound.Stmt X E j) :
    ∀ eq, FormD rd fun o ↦ wireRoundPolyB (rd o) d rel j s eq
  | none => by
    simp only [wireRoundPolyB]
    repeat
      with_reducible
        first
        | refine formD_readNB ?_ _
        | form_step
  | some _ => by
    simp only [wireRoundPolyB]
    repeat
      with_reducible
        first
        | refine formD_readNB ?_ _
        | form_step

theorem formD_roundChallengeB (j : ℕ) (s : SumcheckRound.Stmt X E j) (msg : List E) :
    FormD rd fun o ↦ roundChallengeB (rd o) rel j s msg := by
  unfold roundChallengeB
  repeat (with_reducible form_step)

theorem formH_sumcheckPostB (x : X) (m : ℕ) {j : ℕ} (cv : Vector E j) (r : List E × E) :
    FormH rd fun o ↦ sumcheckPostB (rd o) rel x m cv r := by
  unfold sumcheckPostB
  repeat (with_reducible form_step)

theorem formD_wireSumcheckB (x : X) (m : ℕ) :
    ∀ (eqs : List (Option E)) (j : ℕ) (cv : Vector E j) (claim : E),
      FormD rd fun o ↦ wireSumcheckB (rd o) d rel x m eqs j cv claim
  | [], _, _, _ => by
    simp only [wireSumcheckB]
    exact formD_noneB
  | eq :: eqs, j, cv, claim => by
    simp only [wireSumcheckB]
    exact formD_bindB _ (formD_wireRoundPolyB d rel j _ eq) fun msg ↦
      formD_bindB _ (formD_roundChallengeB rel j _ msg) fun c ↦
        formD_bindB _ (formD_wireSumcheckB x m eqs (j + 1) _ _) fun _ ↦ formD_noneB

end Sumcheck

/-! ## The GKR walk -/

section Gkr

variable {I : M3Instance} {rd : ι → Word → List (∀ j, TheOracle I j)} {X : Type} {μ : ℕ}
  (leaves : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ)
  (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))

section Track

variable {ρ m : ℕ} (T : Gkr.RiderTrack μ riders ρ m)

theorem formD_interpB [∀ x o χ i u, Decidable (T.invU x o χ i u)]
    (base : X × (Vector E m × (Fin 3 → CMlPolynomialEval E ρ))) :
    ∀ (n i : ℕ) (pre : Vector E i), FormD rd fun o ↦ interpB (rd o) leaves riders T base n i pre
  | 0, _, _ => by
    simp only [interpB]
    exact formD_noneB
  | n + 1, i, pre => by
    simp only [interpB]
    refine formD_bindB _ ?_ fun c ↦ formD_bindB _ (formD_interpB base n (i + 1) _) fun _ ↦
      formD_noneB
    repeat (with_reducible form_step)

theorem formD_stepB [∀ x o j v, Decidable (T.inv x o j v)]
    [∀ x o χ i u, Decidable (T.invU x o χ i u)] [∀ x o ζ, Decidable (T.out x o ζ)] (data : X)
    (s : GkrState) : FormD rd fun o ↦ Doom.stepB (rd o) leaves riders T data s := by
  unfold Doom.stepB
  dsimp only
  repeat
    with_reducible
      first
      | refine formD_readNB ?_ _
      | exact formD_wireSumcheckB _ _ _ _ _ _ _ _
      | exact formH_sumcheckPostB _ _ _ _ _
      | exact formD_interpB leaves riders T _ _ _ _
      | form_step

end Track

theorem formD_gkrLayersB (data : X) :
    ∀ (n m : ℕ) (h : m + n = μ) (s : GkrState),
      FormD rd fun o ↦ gkrLayersB (rd o) leaves riders data n m h s
  | 0, _, _, _ => by
    simp only [gkrLayersB]
    exact formD_noneB
  | 1, m, h, s => by
    simp only [gkrLayersB, walkStepB]
    exact formD_bindB _ (formD_stepB leaves riders _ data s) fun _ ↦ formD_noneB
  | n + 2, m, h, s => by
    simp only [gkrLayersB, walkStepB]
    exact formD_ite
      (formD_bindB _ (formD_stepB leaves riders _ data s) fun s' ↦
        formD_gkrLayersB data (n + 1) (m + 1) (by omega) s')
      (formD_bindB _ (formD_stepB leaves riders _ data s) fun s' ↦
        formD_gkrLayersB data n (m + 2) (by omega) s')

end Gkr

/-! ## The phase -/

section Phase

variable (I : M3Instance) (hI : Bus.Conditions I) {rd : ι → Word → List (∀ j, TheOracle I j)}
  (input : I.Stmt) (layout : Verifier.Layout)

theorem formD_gkrB (data : Bus.Data I) : FormD rd fun o ↦ gkrB I (rd o) data := by
  unfold gkrB
  repeat
    with_reducible
      first
      | exact formD_gkrLayersB _ _ _ _ _ _ _
      | form_step

theorem formH_busAtB (w : BusWit) : FormH rd fun o ↦ busAtB I hI (rd o) input w := by
  unfold busAtB
  repeat (with_reducible form_step)

theorem formD_busTailB4 {dK : ι → BusWit → List Ev → List Ev → Bool}
    (hK : ∀ w, FormD rd fun o ↦ dK o w) (alphas : List E) (beta : E) :
    ∀ x, FormD rd fun o ↦ busTailB4 I hI (rd o) input (dK o) alphas beta x
  | (countRoot, point, values) => by
    simp only [busTailB4]
    repeat
      with_reducible
        first
        | exact hK _
        | exact formH_busAtB I hI input _
        | refine formD_readNB ?_ _
        | form_step

theorem formD_busThenB4 {dK : ι → BusWit → List Ev → List Ev → Bool}
    (hK : ∀ w, FormD rd fun o ↦ dK o w) :
    FormD rd fun o ↦ busThenB4 I hI (rd o) input layout (dK o) := by
  unfold busThenB4 abB4 abB
  repeat
    with_reducible
      first
      | exact formD_gkrB I _
      | exact formD_busTailB4 I hI input hK _ _ _
      | form_step

/-! ## The table sumcheck -/

theorem formD_tableTermsB {P : ι → List Ev → Bool} (hP : FormH rd P) :
    ∀ rows : List (Table × ℕ × List Form × E), FormD rd fun o ↦ tableTermsB (P o) rows
  | [] => by
    simp only [tableTermsB]
    exact formD_noneB
  | (table, _, _, _) :: rest => by
    simp only [tableTermsB]
    refine formD_bindB _ (formD_readNB hP _) fun ev ↦ formD_tableTermsB ?_ rest
    exact formH_and (formH_const _ fun _ _ _ ↦ rfl) hP

theorem formD_tableSumcheckB (w : BusWit) (ξ : E) :
    FormD rd fun o ↦ tableSumcheckB I hI (rd o) input layout w ξ := by
  unfold tableSumcheckB
  dsimp only
  repeat
    with_reducible
      first
      | exact formD_wireSumcheckB _ _ _ _ _ _ _ _
      | exact formD_tableTermsB I (formH_sumcheckPostB _ _ _ _ _) _
      | form_step

theorem formD_tablePhaseB (w : BusWit) :
    FormD rd fun o ↦ tablePhaseB I hI (rd o) input layout w := by
  unfold tablePhaseB
  repeat
    with_reducible
      first
      | exact formD_tableSumcheckB I hI input layout w _
      | form_step

end Phase

/-- **The bus phase, then the table sumcheck, at the leanISA instance.** -/
theorem formD_busTableB (prog : LeanIsaProgram) (s : Sizes)
    (fl : Option (KeccakRegion (shape prog s)))
    {rd : ι → Word → List (∀ j, TheOracle (leanIsaWith prog s fl) j)} (input : PublicInput) :
    FormD rd fun o ↦ busTableB prog s fl (rd o) input := by
  unfold busTableB
  exact formD_busThenB4 _ _ _ _ fun w ↦ formD_ite (formD_tablePhaseB _ _ _ _ w) formD_false

end
end Recursion.Density

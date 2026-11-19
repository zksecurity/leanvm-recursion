/-
  Recursion.Density.FrontKeccak

  The stack's root, the public input, the Keccak reduction and ring switching read the candidates
  only as a conjunction over those of the first word.
-/

module

public import Recursion.Density.FrontBus
public import Recursion.Doom.Commit

/-!
# The stack's root, the public input, the Keccak reduction and ring switching

For a family of candidate lists `rd o` of the first word, read on a history through
`firstCandsWith (rd o)`, each executable doom of these phases has the form of `FormD`:
`formD_commitB`, `formD_pubPhaseB`, `formH_pubPreB`, `formD_keccakPhaseKB` and `formD_ringB`.
-/

namespace Recursion.Density

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open Recursion.Doom

@[expose] public section

variable {ι : Type}

/-! ## Words and shapes -/

theorem formH_isSome {γ : Type} {rd : ι → Word → List γ} :
    FormH rd fun _ h ↦ (firstWord h).isSome :=
  formH_const _ fun _ _ hs ↦ (isSome_firstWord_sameH hs).symm

theorem formH_stackShapeB {γ : Type} {rd : ι → Word → List γ} (μ R : ℕ) :
    FormH rd fun _ ↦ stackShapeB μ R :=
  formH_const _ fun _ _ hs ↦ (stackShapeB_sameH hs μ R).symm

/-! ## The Keccak reduction -/

section Keccak

variable {β : Type} {rd : ι → Word → List β}

theorem formH_doomedB (a : β → Bool) : FormH rd fun o h ↦ doomedB (firstCandsWith (rd o)) a h :=
  formH_firstCandsWith _

theorem formD_doomReadNB (a : β → Bool) :
    ∀ n, FormD rd fun o ↦ doomReadNB (firstCandsWith (rd o)) a n
  | 0 => by
    simp only [doomReadNB]
    repeat
      with_reducible
        first
        | exact formH_doomedB _
        | form_step
  | n + 1 => by
    simp only [doomReadNB]
    repeat
      with_reducible
        first
        | exact formD_doomReadNB a n
        | exact formH_doomedB _
        | form_step

theorem formD_kReadNB (a : β → Bool) : ∀ n, FormD rd fun o ↦ kReadNB (firstCandsWith (rd o)) a n
  | 0 => by
    simp only [kReadNB]
    exact formD_noneB
  | n + 1 => by
    simp only [kReadNB]
    exact formD_doomReadNB a n

theorem formD_roundKB (a : β → Bool) (count : ℕ) :
    ∀ e, FormD rd fun o ↦ roundKB (firstCandsWith (rd o)) a count e
  | none => by
    simp only [roundKB]
    repeat
      with_reducible
        first
        | exact formD_kReadNB _ _
        | exact formH_doomedB _
        | form_step
  | some _ => by
    simp only [roundKB]
    repeat
      with_reducible
        first
        | exact formD_doomReadNB _ _
        | form_step

theorem formD_doomSampleB (a : E → β → Bool) :
    FormD rd fun o ↦ doomSampleB (firstCandsWith (rd o)) a := by
  unfold doomSampleB
  repeat
    with_reducible
      first
      | exact formH_doomedB _
      | form_step

theorem formD_doomSampleNB (a : List E → β → Bool) :
    ∀ n acc, FormD rd fun o ↦ doomSampleNB (firstCandsWith (rd o)) a n acc
  | 0, _ => by
    simp only [doomSampleNB]
    exact formD_noneB
  | n + 1, acc => by
    simp only [doomSampleNB]
    repeat
      with_reducible
        first
        | exact formD_doomSampleNB a n _
        | exact formD_doomSampleB _
        | form_step

variable (f : β → List E → E) (r : β → Bool)

theorem formD_sumcheckKB (count : ℕ) :
    ∀ n acc claim, FormD rd fun o ↦ sumcheckKB (firstCandsWith (rd o)) f r count n acc claim
  | 0, _, _ => by
    simp only [sumcheckKB]
    exact formD_noneB
  | n + 1, acc, claim => by
    simp only [sumcheckKB]
    repeat
      with_reducible
        first
        | exact formD_sumcheckKB count n _ _
        | exact formD_roundKB _ _ _
        | exact formD_doomSampleB _
        | form_step

theorem formD_packKB :
    ∀ rs acc value scale, FormD rd fun o ↦ packKB (firstCandsWith (rd o)) f r rs acc value scale
  | [], _, _, _ => by
    simp only [packKB]
    exact formD_noneB
  | rk :: rs, acc, value, scale => by
    simp only [packKB]
    repeat
      with_reducible
        first
        | exact formD_packKB rs _ _ _
        | exact formD_roundKB _ _ _
        | exact formD_doomSampleB _
        | form_step

end Keccak

section Reduction

variable {β : Type} {rd : ι → Word → List β} (r : β → Bool)

theorem formD_tailKB (tq : β → States) (P : ℕ) (claim : KeccakClaim) (s : E)
    (res : E × E × List E) (res2 : List E × E) :
    FormD rd fun o ↦ tailKB (firstCandsWith (rd o)) r tq P claim s res res2 := by
  unfold tailKB
  repeat
    with_reducible
      first
      | exact formD_doomReadNB _ _
      | exact formD_doomSampleB _
      | form_step

theorem formD_layerKB (tq : β → States) (step P : ℕ) (claim : KeccakClaim) :
    FormD rd fun o ↦ layerKB (firstCandsWith (rd o)) r tq step P claim := by
  unfold layerKB
  repeat
    with_reducible
      first
      | exact formD_doomReadNB _ _
      | exact formD_doomSampleB _
      | exact formD_packKB _ _ _ _ _ _
      | exact formD_sumcheckKB _ _ _ _ _ _
      | exact formD_tailKB _ _ _ _ _ _ _
      | form_step

variable (qk : β → ℕ → K) (P : ℕ)

theorem formD_layersKB :
    ∀ n d claim, FormD rd fun o ↦ layersKB (firstCandsWith (rd o)) r qk P n d claim
  | 0, _, _ => by
    simp only [layersKB]
    exact formD_noneB
  | n + 1, d, claim => by
    simp only [layersKB]
    repeat
      with_reducible
        first
        | exact formD_layersKB n _ _
        | exact formD_layerKB _ _ _ _ _
        | form_step

theorem formD_inputKB (claim : KeccakClaim) :
    FormD rd fun o ↦ inputKB (firstCandsWith (rd o)) r qk P claim := by
  unfold inputKB
  repeat
    with_reducible
      first
      | exact formD_doomReadNB _ _
      | exact formD_sumcheckKB _ _ _ _ _ _
      | form_step

theorem formD_midKB (inst segment lanesPt output : List E) (committed : E) :
    FormD rd fun o ↦
      midKB (firstCandsWith (rd o)) r qk P inst segment lanesPt output committed := by
  unfold midKB
  dsimp only
  repeat
    with_reducible
      first
      | exact formD_layersKB _ _ _ _ _ _
      | exact formD_sumcheckKB _ _ _ _ _ _
      | exact formD_inputKB _ _ _ _
      | exact formH_doomedB _
      | form_step

theorem formD_gkrKB (σ : Segments) (inst output : List E) :
    FormD rd fun o ↦ gkrKB σ (firstCandsWith (rd o)) r qk P inst output := by
  unfold gkrKB
  dsimp only
  repeat
    with_reducible
      first
      | exact formD_doomSampleNB _ _ _
      | exact formD_midKB _ _ _ _ _ _ _ _
      | exact formH_doomedB _
      | form_step

end Reduction

/-! ## The phases at the verifier's layout -/

section Layout

variable (σ : Segments) (prog : LeanIsaProgram) (s : Sizes)
  {rd : ι → Word → List (Column (verifierLayout prog s).stackLog)}

theorem formD_keccakPhaseKB (claims : List ColumnClaim) :
    FormD rd fun o ↦ keccakPhaseKB σ prog s (firstCandsWith (rd o)) claims := by
  unfold keccakPhaseKB
  dsimp only
  repeat
    with_reducible
      first
      | exact formD_gkrKB _ _ _ σ _ _
      | form_step

theorem formD_ringB (cl : List ColumnClaim) (pt sv : List E) :
    FormD rd fun o ↦ ringB prog s (firstCandsWith (rd o)) cl pt sv := by
  unfold ringB
  repeat
    with_reducible
      first
      | exact formD_doomSampleNB _ _ _
      | form_step

theorem formH_pubPreB (cl : List ColumnClaim) (input : PublicInput) (p : List E) :
    FormH rd fun o ↦ pubPreB σ prog s (firstCandsWith (rd o)) cl input p :=
  formH_firstCandsWith _

theorem formD_pubPhaseB (input : PublicInput) (cl : List ColumnClaim) (p : List E) :
    FormD rd fun o ↦ pubPhaseB σ prog s (firstCandsWith (rd o)) input cl p := by
  unfold pubPhaseB pubPostB
  repeat
    with_reducible
      first
      | exact formH_firstCandsWith _
      | form_step

end Layout

/-- **The stack's root.** -/
theorem formD_commitB (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput)
    {cands : ι → CandSource prog} (s : Sizes) (ρ : ℕ) :
    FormD (fun o ↦ cands o s ρ) fun o ↦
      commitB σ prog input (cands o) (verifierLayout prog s, ρ) := by
  unfold commitB
  refine formD_bindB _ formD_noneB fun config ↦ ?_
  cases config with
  | nil => exact formD_noneB
  | cons level rest =>
    refine formD_oneB
      (post := fun o h ↦ commitPostB σ prog input (cands o) (verifierLayout prog s, ρ) h) ?_
    simp only [commitPostB, commitDoomB, sizesOf_verifierLayout]
    exact formH_and (formH_and formH_isSome (formH_firstCandsWith _)) (formH_stackShapeB _ _)

end
end Recursion.Density

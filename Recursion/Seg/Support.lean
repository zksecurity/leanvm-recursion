/-
  Recursion.Seg.Support

  The doom at two segment functions is a conjunction over the candidates of the stack's word with
  their views: it reads the segment functions only at the candidates' keys.
-/

module

public import Recursion.Seg.Local
public import Recursion.Seg.FormGeneric
public import Recursion.Doom.Commit

/-!
# The doom reads the segments through the candidates' views

Fix a history `H`, sizes `s` and a rate `ρ`, and a source of candidates `cands`. `viewsAt` lists
the candidates of the first word of `H` with their views at the segment functions. Phase by phase,
the doom at two segment functions is a conjunction over this list at every point inside `H`
(`formD_commitB`, `formD_busTableB`, `formD_restPubB`, `formD_keccakPartB`, `formD_realB`): each of
its tests of a candidate is local (`Recursion/Seg/Local.lean`), and the rules keep the form
(`Recursion/Seg/Form.lean`, `Recursion/Seg/FormGeneric.lean`).
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom (memB hdoomB firstCandsWith CandSource doomedB noneB bindB frameB stackShapeB
  outLanesB pubPointOf abB abB4 gkrB busAtB busTailB4 busThenB4 tableRelB tableSumcheckB
  tablePhaseB busTableB commitDoomB commitPostB commitB claimsHoldB auxB pubPostB pubPhaseB
  pubPartB pubGuardB restPubB gkrKB keccakPhaseKB keccakPartB restB realB)

@[expose] public section

variable (prog : LeanIsaProgram) (cands : CandSource prog) (s : Sizes) (ρ : ℕ) (H : List Ev)

/-- The candidates of the first word of `H` from the source `cands`. -/
def candsAt : List (Column (verifierLayout prog s).stackLog) :=
  match firstWord H with
  | some W => cands s ρ W
  | none => []

/-- **The candidates with their views**: the list the doom is a conjunction over. -/
def viewsAt (σ : Segments) :
    List (Column (verifierLayout prog s).stackLog × (Fin 2 → Fin (2 ^ s.τ 5) → KeccakState)) :=
  (candsAt prog cands s ρ H).map fun q ↦ (q, view prog s σ q)

/-- The candidates of the bus phase and the table sumcheck: the source's, as oracles. -/
abbrev busCl : Word → List (∀ i, TheOracle (inst prog s) i) :=
  fun W ↦ (cands s ρ W).map fun q _ ↦ toI prog s q

variable {prog cands s ρ H}

/-! ## The atoms -/

theorem allForm_cands {W : Word} (hW : firstWord H = some W)
    {P : Segments → Column (verifierLayout prog s).stackLog → Bool} (hP : Local P) :
    AllForm (viewsAt prog cands s ρ H) fun σ ↦ (cands s ρ W).all (P σ) := by
  have : candsAt prog cands s ρ H = cands s ρ W := by simp [candsAt, hW]
  unfold viewsAt
  rw [this]
  exact allForm_of_local _ hP

theorem formH_bus {X : Type} (r : Segments → X → (∀ i, TheOracle (inst prog s) i) → Bool) (x : X)
    (hr : Local fun σ q ↦ r σ x (fun _ ↦ toI prog s q)) :
    FormH (viewsAt prog cands s ρ H) H fun σ ↦ hdoomB (busCl prog cands s ρ) (r σ) x :=
  formH_hdoomB _ _ x fun W hW ↦ by
    simp only [busCl, List.all_map]
    exact allForm_cands hW (P := fun σ q ↦ !r σ x (fun _ ↦ toI prog s q))
      fun σ σ' q hv ↦ congrArg (!·) (hr σ σ' q hv)

theorem formH_cands {P : Segments → Column (verifierLayout prog s).stackLog → Bool} (hP : Local P) :
    FormH (viewsAt prog cands s ρ H) H fun σ h ↦ (firstCandsWith (cands s ρ) h).all (P σ) :=
  formH_firstCandsWith _ _ fun _ hW ↦ allForm_cands hW hP

theorem formH_doomed {P : Segments → Column (verifierLayout prog s).stackLog → Bool} (hP : Local P) :
    FormH (viewsAt prog cands s ρ H) H fun σ ↦ doomedB (firstCandsWith (cands s ρ)) (P σ) :=
  formH_doomedB _ rfl fun _ hW ↦ allForm_cands hW (P := fun σ q ↦ !P σ q)
    fun σ σ' q hv ↦ congrArg (!·) (hP σ σ' q hv)

/-! ## The bus phase and the table sumcheck -/

variable (input : PublicInput)

theorem stepForms (n m : ℕ) (h : m + n = (inst prog s).μBus) :
    StepForms (L := viewsAt prog cands s ρ H) (H := H) (busCl prog cands s ρ)
      (fun σ ↦ leaves σ prog s) (fun σ ↦ riders σ prog s) n m h where
  rel j x := formH_bus _ x (local_familyT n m h j x)
  child i x := formH_bus _ x (local_childRelT n m h i x)

theorem formD_gkrB (data : Bus.Data (inst prog s)) :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦ gkrB σ prog s (busCl prog cands s ρ) data := by
  unfold gkrB
  refine formD_bindB _ (formD_readB fun _ ↦ formH_bus _ data (local_afterChallenge data))
    fun shared _ ↦ ?_
  refine formD_bindB _ (formD_readB fun count h hh ↦
    ((formH_bus _ _ (local_relIn _)) h hh).const_or _) fun count _ ↦ ?_
  refine FormD.ite _ (formD_const _) ?_
  exact formD_bindB _ (formD_gkrLayersB data (stepForms) _ _ _ _) fun _ _ ↦ formD_noneB

theorem formD_tablePhaseB (layout : Verifier.Layout) (w : BusWit) :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦
      tablePhaseB σ prog s (busCl prog cands s ρ) input layout w := by
  unfold tablePhaseB tableSumcheckB
  have hrel : ∀ j x, FormH (viewsAt prog cands s ρ H) H fun σ ↦
      hdoomB (busCl prog cands s ρ) (tableRelB σ prog s j) x :=
    fun j x ↦ formH_bus _ x (local_tableRelB j x)
  refine formD_bindB _ (formD_sampleB fun ξ ↦ hrel _ _) fun ξ _ ↦ ?_
  refine formD_bindB _ ?_ fun _ _ ↦ formD_noneB
  refine formD_bindB _ (formD_wireSumcheckB _ _ hrel _ _ _ _ _ _) fun r _ ↦ ?_
  exact formD_bindB _ (formD_tableTermsB _ (formH_sumcheckPostB _ hrel _ _ _ _)) fun _ _ ↦
    formD_noneB

theorem formH_busAtB (w : BusWit) :
    FormH (viewsAt prog cands s ρ H) H fun σ ↦ busAtB σ prog s (busCl prog cands s ρ) input w :=
  fun h hh ↦ ((allForm_const _).and (formH_bus _ _ (local_busSeam _) h hh)).congr fun _ ↦ rfl

theorem formD_busTailB4 {dK : Segments → BusWit → List Ev → List Ev → Bool}
    (hK : ∀ w, FormD (viewsAt prog cands s ρ H) H fun σ ↦ dK σ w) (alphas : List E) (beta : E)
    (x : E × List E × List E) :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦
      busTailB4 σ prog s (busCl prog cands s ρ) input (dK σ) alphas beta x := by
  obtain ⟨countRoot, point, values⟩ := x
  unfold busTailB4
  have hP : FormH (viewsAt prog cands s ρ H) H fun σ h ↦
      decide (point.length = (inst prog s).μBus) && decide (values.length = 3) &&
        hdoomB (busCl prog cands s ρ) (memB (Gkr.relOut 3 (inst prog s).μBus (leaves σ prog s)
          (riders σ prog s))) (layerStmtOf (input, (toAlpha alphas, beta)) (inst prog s).μBus
            ⟨values, point⟩) h :=
    fun h hh ↦ ((allForm_const _).and (formH_bus _ _ (local_relOut _) h hh)).congr fun _ ↦ rfl
  refine formD_bindB _ formD_noneB fun _ _ ↦ ?_
  refine formD_bindB _ (formD_readNB hP _) fun memory _ ↦ ?_
  refine formD_bindB _ (formD_readB fun _ h hh ↦ ((allForm_const _).and (hP h hh)).congr
    fun _ ↦ rfl) fun mf _ ↦ ?_
  exact formD_bindB _ (formD_readB fun bf ↦ formH_busAtB input _) fun bf _ ↦ hK _

theorem formD_busTableB :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦ busTableB σ prog s (busCl prog cands s ρ) input := by
  unfold busTableB busThenB4 abB4 abB
  refine formD_bindB _ (formD_bindB _ (formD_noMoveB _ fun ab ↦ formH_bus _ _
    (local_afterChallenge _)) fun _ _ ↦ formD_noneB) fun ab _ ↦ ?_
  refine FormD.ite _ ?_ (formD_const _)
  refine formD_bindB _ (formD_gkrB _) fun x _ ↦ ?_
  exact formD_busTailB4 input (fun w ↦ FormD.ite _ (formD_tablePhaseB input _ w) (formD_const _))
    _ _ x

/-! ## The stack's root -/

theorem commitDoomB_eq (σ : Segments) (h : List Ev) :
    commitDoomB σ prog input cands (verifierLayout prog s, ρ) h =
      ((firstWord h).isSome && (firstCandsWith (cands s ρ) h).all fun q ↦
        !decide (M3Holds σ prog s input (toI prog s q))) := by
  simp only [commitDoomB, Doom.sizesOf_verifierLayout]

theorem formD_commitB :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦
      commitB σ prog input cands (verifierLayout prog s, ρ) := by
  unfold commitB
  refine formD_bindB _ formD_noneB fun config _ ↦ ?_
  rcases config with _ | ⟨c, cs⟩
  · exact formD_noneB
  · refine formD_oneB fun h hh ↦ ?_
    refine (((allForm_const (firstWord h).isSome).and (formH_cands (local_M3Holds input) h hh)).and
      (allForm_const (stackShapeB (verifierLayout prog s).stackLog ρ h))).congr fun σ ↦ ?_
    simp only [commitPostB, commitDoomB_eq]

/-! ## The public input -/

variable (cl : List Verifier.ColumnClaim)

theorem local_pubPre (p : List E) :
    Local fun σ q ↦ !(claimsHoldB σ prog s cl q &&
      decide ((leanIsaInstance prog s).PublicLinesHold input (toI prog s q)) && auxB σ prog s p q) :=
  fun σ σ' q hv ↦ by
    have e1 : claimsHoldB σ prog s cl q = claimsHoldB σ' prog s cl q := local_claimsHoldB cl σ σ' q hv
    have e2 : auxB σ prog s p q = auxB σ' prog s p q := local_auxB p σ σ' q hv
    beta_reduce
    rw [e1, e2]

theorem local_pubPost (pc : List Verifier.ColumnClaim) (p : List E) :
    Local fun σ q ↦ !(claimsHoldB σ prog s (cl ++ pc) q && auxB σ prog s p q) :=
  fun σ σ' q hv ↦ by
    have e1 : claimsHoldB σ prog s (cl ++ pc) q = claimsHoldB σ' prog s (cl ++ pc) q :=
      local_claimsHoldB (cl ++ pc) σ σ' q hv
    have e2 : auxB σ prog s p q = auxB σ' prog s p q := local_auxB p σ σ' q hv
    beta_reduce
    rw [e1, e2]

theorem formH_pubGuardB (p : List E) :
    FormH (viewsAt prog cands s ρ H) H fun σ ↦
      pubGuardB σ prog s ρ (firstCandsWith (cands s ρ)) input cl p :=
  fun h hh ↦ (((allForm_const (outLanesB s cl p)).and (formH_cands (local_pubPre input cl p) h hh)).and
    (allForm_const (stackShapeB (verifierLayout prog s).stackLog ρ h))).congr fun _ ↦ rfl

theorem formD_pubPartB (p : List E)
    {dK : Segments → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ cl', FormD (viewsAt prog cands s ρ H) H fun σ ↦ dK σ cl') :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦
      pubPartB σ prog s ρ (firstCandsWith (cands s ρ)) input cl p (dK σ) := by
  unfold pubPartB pubPhaseB pubPostB
  refine FormD.ite _ ?_ (formD_const _)
  refine formD_bindB _ (formD_frameB (formH_const _) (formD_bindB _ (formD_sampleB fun r ↦
    formH_cands (local_pubPost cl _ p)) fun _ _ ↦ formD_noneB)) fun pc _ ↦ ?_
  exact FormD.ite _ (hK _) (formD_const _)

theorem formD_restPubB {dK : Segments → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ cl', FormD (viewsAt prog cands s ρ H) H fun σ ↦ dK σ cl') :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦
      restPubB σ prog s ρ (firstCandsWith (cands s ρ)) input cl (dK σ) := by
  unfold restPubB
  rcases pubPointOf cl with _ | p₀
  · exact formD_const _
  · intro h₀ l hH
    exact ((formH_pubGuardB input cl _ h₀ ((List.prefix_append h₀ l).trans hH)).and
      (formD_pubPartB input cl _ hK h₀ l hH)).congr fun _ ↦ rfl

/-! ## The Keccak reduction -/

theorem formD_gkrKB (r : Column (verifierLayout prog s).stackLog → Bool) (inst output : List E) :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦
      gkrKB σ (firstCandsWith (cands s ρ)) r (qkOf (verifierLayout prog s)) (s.τ 5 - 4) inst
        output := by
  unfold gkrKB
  dsimp only
  have hδ : ∀ (pre acc : List E), Local fun σ q ↦
      decide (ZeroOn (startDelta σ (s.τ 5 - 4 + 4) (qkOf (verifierLayout prog s) q) inst output)
        (pre ++ acc) 6) && r q :=
    fun pre acc σ σ' q hv ↦ by
      beta_reduce
      rw [startDelta_congr hv]
  refine formD_bindB _ (formD_doomSampleNB (fun acc ↦ formH_doomed (hδ [] acc)) _ _)
    fun segment _ ↦ ?_
  refine FormD.ite _ ?_ (formD_const _)
  refine formD_bindB _ (formD_doomSampleNB (fun acc ↦ formH_doomed (hδ segment acc)) _ _)
    fun lanesPt _ ↦ ?_
  refine FormD.ite _ ?_ (formD_const _)
  refine formD_bindB _ (formD_readB fun c ↦ formH_doomed fun σ σ' q hv ↦ ?_) fun _ _ ↦
    formD_const _
  rw [claimTrueB_endStates_congr hv]

theorem formD_keccakPartB
    (dS : List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool) (cl : List ColumnClaim) :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦
      keccakPartB σ prog s ρ (firstCandsWith (cands s ρ)) dS cl := by
  unfold keccakPartB keccakPhaseKB
  dsimp only
  refine formD_bindB _ (formD_frameB (formH_const _) ?_) fun _ _ ↦ formD_const _
  refine formD_bindB _ formD_noneB fun _ _ ↦ ?_
  refine FormD.ite _ (FormD.ite _ ?_ (formD_const _)) (formD_const _)
  exact formD_bindB _ (formD_gkrKB _ _ _) fun _ _ ↦ formD_noneB

/-! ## The certificate's doom after the announced sizes -/

theorem formD_realB {dK : Segments → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ cl', FormD (viewsAt prog cands s ρ H) H fun σ ↦ dK σ cl') :
    FormD (viewsAt prog cands s ρ H) H fun σ ↦ realB σ prog input cands s ρ (dK σ) := by
  unfold realB restB
  refine formD_bindB _ (formD_commitB input) fun _ _ ↦ ?_
  refine formD_bindB _ (formD_frameB (formH_const _) (formD_busTableB input)) fun cl' _ ↦ ?_
  exact FormD.ite _ (formD_restPubB input cl' hK) (formD_const _)

end

end Recursion.Seg

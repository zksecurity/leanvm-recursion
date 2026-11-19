/-
  Recursion.Count.Doom.Pub

  The counted stack's root and public input compute their doom.
-/

module

public import RecursionStatement.Count.Doom.Pub
public import Recursion.Count.Doom.Bus
public import Recursion.Count.Rel.Pub
public import Recursion.Count.Rel.Encode

/-!
# The counted stack's root and public input's values

Each counted definition of `RecursionStatement/Count/Doom/Pub.lean` computes the function of the
same name at its parts' values (`candList_val`, …, `restPubB_val₂`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom
open Recursion.Counted

@[expose] public section

theorem listedAgreement_val {μ : ℕ} (R : ℕ) (W : Word) (q : Vector K (2 ^ μ)) :
    (Steps.listedAgreement R W q).val = Doom.listedAgreement R W q := by
  rw [Steps.listedAgreement, bind_val, priced_val, agreementC_val]
  rfl

theorem candList_val (μ R : ℕ) (W : Word) :
    (Steps.candList μ R W).val = Doom.candList μ R W := by
  simp only [Steps.candList, Doom.candList, bind_val, priced_val, filter_val, listedAgreement_val]

theorem stackCands_val (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ) (W : Word) :
    (Steps.stackCands prog s ρ W).val = Doom.stackCands prog s ρ W := by
  simp only [Steps.stackCands, Doom.stackCands, bind_val, candList_val]

theorem firstCandsWith_val {C : Type} (cl : Word → Counted (List C)) (h : List Ev) :
    (Steps.firstCandsWith cl h).val = Doom.firstCandsWith (fun W ↦ (cl W).val) h := by
  simp only [Steps.firstCandsWith, Doom.firstCandsWith, bind_val, firstWord_val]
  split <;> (rename_i heq; simp only [heq, step_val])

theorem commitDoomB_val (prog : LeanIsaProgram) (input : PublicInput) (cands : CandSource prog)
    (a : Verifier.Layout × ℕ) (h : List Ev) :
    (Steps.commitDoomB prog input cands a h).val =
      Doom.commitDoomB prog input (fun s ρ W ↦ (cands s ρ W).val) a h := by
  simp only [Steps.commitDoomB, Doom.commitDoomB, bind_val]
  split <;> (rename_i heq; simp only [heq, bind_val, firstWord_val, andThen_val, all_val, step_val,
    firstCandsWith_val, notC_val, m3HoldsLeanIsaC_val])

theorem stackShapeB_val (μ R : ℕ) (h : List Ev) :
    (Steps.stackShapeB μ R h).val = Doom.stackShapeB μ R h := rfl

theorem stackShapeB_val₁ (μ R : ℕ) : val₁ (Steps.stackShapeB μ R) = Doom.stackShapeB μ R := rfl

theorem commitPostB_val (prog : LeanIsaProgram) (input : PublicInput) (cands : CandSource prog)
    (a : Verifier.Layout × ℕ) (h : List Ev) :
    (Steps.commitPostB prog input cands a h).val =
      Doom.commitPostB prog input (fun s ρ W ↦ (cands s ρ W).val) a h := by
  simp only [Steps.commitPostB, Doom.commitPostB, andC_val, commitDoomB_val, stackShapeB_val]

theorem commitB_val₂ (prog : LeanIsaProgram) (input : PublicInput) (cands : CandSource prog)
    (a : Verifier.Layout × ℕ) :
    val₂ (Steps.commitB prog input cands a) =
      Doom.commitB prog input (fun s ρ W ↦ (cands s ρ W).val) a := by
  simp only [Steps.commitB, Doom.commitB, bindB_val₂, noneB_val₂]
  congr 1
  funext config
  cases config with
  | nil => exact noneB_val₂
  | cons _ _ =>
    simp only [oneB_val₂]
    congr 1
    funext h
    exact commitPostB_val prog input cands a h

variable (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
  (cs : List Ev → Counted (List (Column (verifierLayout prog s).stackLog)))

theorem outLanesB_val (cl : List Verifier.ColumnClaim) (p : List E) :
    (Steps.outLanesB s cl p).val = Doom.outLanesB s cl p := by
  simp only [Steps.outLanesB, Doom.outLanesB, bind_val, take_val, all_val, any_val, priced_val]
  rfl

theorem pubPreB_val (cl : List Verifier.ColumnClaim) (input : PublicInput) (p : List E)
    (h : List Ev) : (Steps.pubPreB prog s cs cl input p h).val =
      Doom.pubPreB prog s (fun h ↦ (cs h).val) cl input p h := by
  simp only [Steps.pubPreB, Doom.pubPreB, bind_val, all_val, notC_val, andC_val, stackOrderC,
    priced_val, claimsHoldC_val, pubLinesC_val, auxLeanIsaC_val]

theorem pubPostB_val (cl pc : List Verifier.ColumnClaim) (p : List E) (h : List Ev) :
    (Steps.pubPostB prog s cs cl pc p h).val =
      Doom.pubPostB prog s (fun h ↦ (cs h).val) cl pc p h := by
  simp only [Steps.pubPostB, Doom.pubPostB, bind_val, all_val, notC_val, andC_val, stackOrderC,
    priced_val, append_val, claimsHoldC_val, auxLeanIsaC_val]

theorem pubPhaseB_val₂ (input : PublicInput) (cl : List Verifier.ColumnClaim) (p : List E) :
    val₂ (Steps.pubPhaseB prog s cs input cl p) =
      Doom.pubPhaseB prog s (fun h ↦ (cs h).val) input cl p := by
  simp only [Steps.pubPhaseB, Doom.pubPhaseB, bindB_val₂, sampleB_val₂, pubPostB_val, noneB_val₂]

theorem pubPartB_val₂ (input : PublicInput) (cl : List Verifier.ColumnClaim) (p : List E)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool) :
    val₂ (Steps.pubPartB prog s ρ cs input cl p dK) =
      Doom.pubPartB prog s ρ (fun h ↦ (cs h).val) input cl p (fun cl ↦ val₂ (dK cl)) := by
  simp only [Steps.pubPartB, Doom.pubPartB, iteB_val₂, outLanesB_val, bindB_val₂, frameB_val₂,
    pubPhaseB_val₂, iteD_val₂, stackShapeB_val₁, Counted.append, val₂_priced_bind]

theorem pubPointOf_val (cl : List Verifier.ColumnClaim) :
    (Steps.pubPointOf cl).val = Doom.pubPointOf cl := by
  simp only [Steps.pubPointOf, Doom.pubPointOf, bind_val, find?_val, step_val]

theorem restPubB_val₂ (input : PublicInput) (cl : List Verifier.ColumnClaim)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool) :
    val₂ (Steps.restPubB prog s ρ cs input cl dK) =
      Doom.restPubB prog s ρ (fun h ↦ (cs h).val) input cl (fun cl ↦ val₂ (dK cl)) := by
  funext h₀ l
  simp only [val₂_apply, Steps.restPubB, Doom.restPubB, bind_val, pubPointOf_val]
  split
  · rename_i heq
    simp only [heq, bind_val, priced_val, andC_val, outLanesB_val, pubPreB_val, stackShapeB_val]
    rw [← val₂_apply, pubPartB_val₂]
  · rename_i heq
    simp only [heq, step_val]

end
end Recursion.Steps

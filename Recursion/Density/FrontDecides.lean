/-
  Recursion.Density.FrontDecides

  The computed doom's stacked opening and ring switching at a constant source of candidates decide
  the specification's parts at that candidate family.
-/

module

public import RecursionStatement.Doom
public import Recursion.Doom.Cert
public import Recursion.Doom.Ring
public import Recursion.Doom.Whir
public import Recursion.Density.FrontSpec

/-!
# The specification's parts at a candidate family, decided

At the source `fun s ρ _ ↦ L` (the same list for every word), the computed doom's phases decide the
parts of `Recursion/Density/FrontSpec.lean`, following `Recursion/Doom/Cert.lean`: the list's
family `famOf` is what the source lists at a history (`listsC_famOf`), and the stacked opening is
the batching challenge (`whirPreWithB_const_iff`) followed by doom (`decides_forever`)
(`decides_stackedFront`, `decides_ringFront`); the oracles of a list are listed by the list read on
the instance (`listsCands_oraclesOf`).
-/

namespace Recursion.Density

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom

@[expose] public section

/-! ## Sources and leaves -/

/-- **A constant source lists the list's family** at the history's first word. -/
theorem listsC_famOf {β : Type} (L : List β) : ListsC (firstCandsWith fun _ ↦ L) (famOf L) := by
  intro h q
  simp only [firstCandsWith, famOf, Set.mem_ofPred_eq]
  rcases firstWord h with _ | W <;> simp

/-- **Doomed forever, decided** by `true`. -/
theorem decides_forever {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {εmax L : ENNReal} {Dom : List Ev → Prop} :
    Decides Dom (fun _ _ ↦ true) p (Spec.forever (p := p) (Pre := Pre) (εmax := εmax) (L := L)).D :=
  fun _ _ _ _ _ ↦ iff_of_true rfl trivial

/-- **The batching challenge's postcondition, decided** on partly shaped words, at a constant
source. -/
theorem whirPreWithB_const_iff {μ R : ℕ} (hw : Whir.Admissible μ R) (L : List (Column μ))
    (w : List E → E) (t : E) {cs : List (ℕ × ℕ × Word)} (hs : ∀ x ∈ cs, PartShaped x.2.1 x.2.2) :
    whirPreWithB μ w R t (fun _ ↦ L) cs = true ↔
      ShapeOK 0 (code₀ μ R) laneBits cs ∧ ∀ q ∈ {q | q ∈ L}, ¬ StackClaim.Holds μ (w, t) q := by
  obtain ⟨level, rest, hc⟩ := Sound.exists_ladder hw
  obtain ⟨-, -, hκ, hR, -⟩ := Whir.Params.deployed_spec_hyps hw hc
  have hwd : (2 ^ laneBits : ℕ) = wdOf 0 laneBits := by simp [wdOf]
  unfold whirPreWithB
  rw [Bool.and_eq_true, show μ - laneBits + R = (code₀ μ R).κ + (code₀ μ R).R by
    rw [code₀, hκ, hR], hwd, shapeOKB_iff hs]
  simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Set.mem_ofPred_eq]

/-! ## The phases -/

section Phases

variable {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ} {Dom : List Ev → Prop}

variable (L : List (Column (verifierLayout prog s).stackLog))
  (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
  (hL : {q | q ∈ L}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax)

include hw in
/-- **`stackedFront`, decided**, from partly shaped histories. -/
theorem decides_stackedFront (cl : List ColumnClaim) (y : E × (List E → E))
    (hD : ∀ h, Dom h → ShapedHist h) :
    Decides Dom (stackedWithB (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y)
        (fun _ ↦ L) fun _ _ _ ↦ true)
      (verifyStackedOpening (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y))
      (stackedFront (ρ := ρ) L hL cl y).D := by
  unfold stackedFront stackedWithB
  exact decides_congr (decides_mono (decides_bind (decides_sampleE fun h₀ ρ' hd ↦ by
    rw [commits_sample]
    exact whirPreWithB_const_iff hw L _ _ (hD h₀ hd)) fun _ ↦ decides_forever))

/-- **`ringFront`, decided**, from partly shaped histories. -/
theorem decides_ringFront (hD : ∀ h, Dom h → ShapedHist h) (cl : List ColumnClaim)
    (pt sv : List E) :
    Decides Dom (ringPartB prog s ρ (firstCandsWith fun _ ↦ L) (fun cl y ↦
        stackedWithB (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y) (fun _ ↦ L)
          fun _ _ _ ↦ true) cl pt sv)
      ((ringSwitch pt sv).bind fun y ↦ verifyStackedOpening (verifierLayout prog s).stackLog ρ
        (ringSwitchClaim (verifierLayout prog s) y.1 y.2 ::
          cl.map (·.stackClaim (verifierLayout prog s))))
      (ringFront L hw hL cl pt sv).D := by
  unfold ringFront ringPartB
  exact decides_bind' (decides_frame (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd))
    (decides_retInv (decides_ring (listsC_famOf L) _ _ cl pt sv))) fun y ↦
    decides_stackedFront L hw hL cl y fun _ hd ↦ RetDom.shapedHist hD hd

/-- **The oracles of a list are listed** by the list read on the instance. -/
theorem listsCands_oraclesOf :
    ListsCands (fun _ ↦ L.map fun q _ ↦ toI prog s q) (fun _ ↦ oraclesOf prog s L) := by
  intro _ o
  simp only [oraclesOf, List.mem_map, Set.mem_image, Set.mem_ofPred_eq]

end Phases

end
end Recursion.Density

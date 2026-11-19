/-
  Recursion.Doom.Ring

  The executable doom of leanVM's Keccak phase and ring switching decides theirs.
-/

module

public import RecursionStatement.Doom.Ring
public import Recursion.Doom.Keccak
public import Recursion.Doom.Cert

/-!
# The Keccak phase and ring switching

`decides_keccakPhase`, `decides_ring` (over a list source holding a family of candidates),
`decides_ringPart` (on the values ring switching returns,
whose ring claim is multilinear: the branch `stackedPart` takes), `decides_keccakPart`, and
`keccakDecides`: a decider of the stacked opening (`StackedDecides`) gives one of the Keccak
reduction and what follows it (`KeccakDecides`).
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa LeanVM.Protocol.KeccakGkr

@[expose] public section

variable {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ} {Dom : List Ev → Prop}
  {cs : List Ev → List (Column (verifierLayout prog s).stackLog)}
  {C : List Ev → Set (Column (verifierLayout prog s).stackLog)}

/-- **`keccakPhaseSpec`, decided**, over a list source holding the candidates `C`. -/
theorem decides_keccakPhase (hcs : ListsC cs C) (hst : Stable C) {L₀ : ℕ}
    (hcard : ∀ h, (C h).ncard ≤ L₀) {εmax T : ENNReal} (hT : T ≤ εmax)
    (h46 : (L₀ : ENNReal) * KeccakGkr.errE 46 ≤ εmax) (claims : List ColumnClaim) :
    Decides Dom (keccakPhaseKB deployedSegments prog s cs claims)
      (keccakPhaseClaims (verifierLayout prog s) claims)
      (keccakPhaseSpec prog s C hst hcard hT h46 claims).D := by
  have := finite_column (verifierLayout prog s).stackLog
  unfold keccakPhaseSpec keccakPhaseKB
  refine decides_congr (decides_bind' decides_require fun _ ↦ ?_)
  refine decides_dite (fun _ ↦ ?_) fun _ ↦ decides_mono decides_dead
  refine decides_dite (fun _ ↦ ?_) fun _ ↦ decides_mono decides_dead
  exact decides_congr (decides_bind' (decides_retInv (decides_mono (decides_gkrK hcs
    (fun _ ↦ decide_eq_true_iff) _ _ hst hcard _ _ hT h46))) fun _ ↦ decides_mono decides_ret)

/-- **`ringSpec`, decided**, at the verifier's layout, over a list source holding the
candidates `C`. -/
theorem decides_ring (hcs : ListsC cs C) (hst : Stable C) {L₀ : ℕ}
    (hcard : ∀ h, (C h).ncard ≤ L₀) {εmax T : ENNReal} (cl : List ColumnClaim) (pt sv : List E) :
    Decides Dom (ringB prog s cs cl pt sv) (ringSwitch pt sv)
      (ringSpec (verifierLayout prog s) C cl (ringLayoutHyp_verifierLayout prog s) hst
        hcard (εmax := εmax) (T := T) pt sv).D := by
  have := finite_column (verifierLayout prog s).stackLog
  unfold ringSpec ringB
  refine decides_dite (fun hl ↦ decides_mono ?_) fun _ ↦ decides_mono decides_dead
  unfold ringSpecOf
  exact decides_congr (decides_bind' (decides_mono (decides_doomSampleN hcs hst hcard
    (fun _ _ ↦ decide_eq_true_iff) _ _ 6 [])) fun _ ↦ decides_mono decides_ret)

variable (prog s ρ) in
/-- `dS s ρ` decides the stacked opening (`stackedPart`) after the claims `cl` and ring
switching's value `y`, from partly shaped histories, when the ring claim is multilinear. -/
def StackedDecides
    (dS : Sizes → ℕ → List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool) : Prop :=
  ∀ (s : Sizes) (ρ : ℕ) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (cl : List ColumnClaim) (y : E × (List E → E)) {Dom : List Ev → Prop},
    (∀ h, Dom h → ShapedHist h) →
    IsMultilinearFn (verifierLayout prog s).stackLog
      (ringSwitchClaim (verifierLayout prog s) y.1 y.2).1 →
    Decides Dom (dS s ρ cl y)
      (verifyStackedOpening (verifierLayout prog s).stackLog ρ
        (ringSwitchClaim (verifierLayout prog s) y.1 y.2 ::
          cl.map (·.stackClaim (verifierLayout prog s))))
      (stackedPart (prog := prog) (s := s) (ρ := ρ) hw cl y).D

/-- **`ringPart`, decided**, from partly shaped histories, over a list source holding `Cs`, given a
decided stacked opening. -/
theorem decides_ringPart (hD : ∀ h, Dom h → ShapedHist h) (hcs : ListsC cs (Cs prog s ρ))
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    {dS : Sizes → ℕ → List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool}
    (hS : StackedDecides prog dS) (cl : List ColumnClaim) (pt sv : List E) :
    Decides Dom (ringPartB prog s ρ cs (dS s ρ) cl pt sv)
      ((ringSwitch pt sv).bind fun y ↦ verifyStackedOpening (verifierLayout prog s).stackLog ρ
        (ringSwitchClaim (verifierLayout prog s) y.1 y.2 ::
          cl.map (·.stackClaim (verifierLayout prog s))))
      (ringPart (prog := prog) (s := s) (ρ := ρ) hw cl pt sv).D := by
  unfold ringPart ringPartB
  refine decides_bind' (decides_frame (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd))
    (decides_retInv (decides_ring hcs _ _ cl pt sv))) fun y ↦ ?_
  intro h₀ l hd
  obtain ⟨_, l₀, _, _, ha, _⟩ := id hd
  exact hS s ρ hw cl y (fun _ hd' ↦ RetDom.shapedHist hD hd')
    (ringSwitch_ret_multilinear _ pt sv l₀ y ha) h₀ l hd

/-- **`keccakPart`, decided**, from partly shaped histories, over a list source holding `Cs`, given
a decided stacked opening. -/
theorem decides_keccakPart (hD : ∀ h, Dom h → ShapedHist h) (hcs : ListsC cs (Cs prog s ρ))
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dS : Sizes → ℕ → List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool}
    (hS : StackedDecides prog dS) (cl : List ColumnClaim) (hcl : cl.length ≤ 549) :
    Decides Dom (keccakPartB deployedSegments prog s ρ cs (dS s ρ) cl)
      (keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
      (keccakPart (prog := prog) (s := s) (ρ := ρ) hw hlb cl hcl).D := by
  unfold keccakPart keccakPartB
  refine decides_bind' (decides_frame (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd))
    (decides_retInv (decides_keccakPhase hcs _ _ _ _ cl))) fun r ↦ ?_
  exact decides_dite (fun _ ↦ decides_mono (decides_ringPart (fun _ hd ↦ RetDom.shapedHist hD hd)
    hcs hw hS _ _ _)) fun _ ↦ decides_mono decides_dead

/-- **A decided stacked opening decides the Keccak reduction and what follows it**, over a
listing source. -/
theorem keccakDecides {cands : CandSource prog} (hc : ListsStacks prog cands)
    {dS : Sizes → ℕ → List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool}
    (hS : StackedDecides prog dS) :
    KeccakDecides prog fun s ρ ↦
      keccakPartB deployedSegments prog s ρ (firstCandsWith (cands s ρ)) (dS s ρ) :=
  fun _ _ hw hlb cl hcl _ hD ↦ decides_keccakPart hD (listsC_firstCandsWith hc hw) hw hlb hS cl hcl

end
end Recursion.Doom

/-
  Recursion.Count.Doom.Keccak

  The counted Keccak reduction and ring switching compute their doom.
-/

module

public import RecursionStatement.Count.Doom.Keccak
public import Recursion.Count.Doom.Pub
public import Recursion.Count.Rel.Ring

/-!
# The counted Keccak reduction's values

Each counted definition of `RecursionStatement/Count/Doom/Keccak.lean` computes the doom of the
same name at its parts' values (`doomedB_val`, …, `keccakPartB_val₂`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open Recursion.Doom
open Recursion.Counted

@[expose] public section

section Generic

variable {β : Type} (cl : List Ev → Counted (List β))

theorem doomedB_val (a : β → Counted Bool) (h : List Ev) :
    (Steps.doomedB cl a h).val = Doom.doomedB (fun h ↦ (cl h).val) (fun q ↦ (a q).val) h := by
  simp only [Steps.doomedB, Doom.doomedB, bind_val, all_val, step_val]

theorem doomReadNB_val₂ (a : β → Counted Bool) : ∀ n,
    val₂ (Steps.doomReadNB cl a n) =
      Doom.doomReadNB (fun h ↦ (cl h).val) (fun q ↦ (a q).val) n
  | 0 => by
    simp only [Steps.doomReadNB, Doom.doomReadNB, bindB_val₂, readB_val₂, doomedB_val, noneB_val₂]
  | n + 1 => by
    simp only [Steps.doomReadNB, Doom.doomReadNB, bindB_val₂, readB_val₂, doomedB_val, noneB_val₂,
      doomReadNB_val₂ a n]

theorem kReadNB_val₂ (a : β → Counted Bool) : ∀ n,
    val₂ (Steps.kReadNB cl a n) = Doom.kReadNB (fun h ↦ (cl h).val) (fun q ↦ (a q).val) n
  | 0 => noneB_val₂
  | n + 1 => doomReadNB_val₂ cl a n

theorem roundKB_val₂ (a : β → Counted Bool) (count : ℕ) (eq : Option E) :
    val₂ (Steps.roundKB cl a count eq) =
      Doom.roundKB (fun h ↦ (cl h).val) (fun q ↦ (a q).val) count eq := by
  cases eq <;> simp only [Steps.roundKB, Doom.roundKB, bindB_val₂, readB_val₂, doomedB_val,
    noneB_val₂, kReadNB_val₂, doomReadNB_val₂]

theorem doomSampleB_val₂ (a : E → β → Counted Bool) :
    val₂ (Steps.doomSampleB cl a) =
      Doom.doomSampleB (fun h ↦ (cl h).val) (fun c q ↦ (a c q).val) := by
  simp only [Steps.doomSampleB, Doom.doomSampleB, sampleB_val₂, doomedB_val]

theorem doomSampleNB_val₂ (a : List E → β → Counted Bool) : ∀ n acc,
    val₂ (Steps.doomSampleNB cl a n acc) =
      Doom.doomSampleNB (fun h ↦ (cl h).val) (fun acc q ↦ (a acc q).val) n acc
  | 0, _ => noneB_val₂
  | n + 1, acc => by
    simp only [Steps.doomSampleNB, Doom.doomSampleNB, bindB_val₂, doomSampleB_val₂, noneB_val₂,
      doomSampleNB_val₂ a n]

variable (f : β → List E → E) (r : β → Counted Bool)

theorem sumcheckKB_val₂ (count : ℕ) : ∀ n acc claim,
    val₂ (Steps.sumcheckKB cl f r count n acc claim) =
      Doom.sumcheckKB (fun h ↦ (cl h).val) f (fun q ↦ (r q).val) count n acc claim
  | 0, _, _ => noneB_val₂
  | n + 1, acc, claim => by
    simp only [Steps.sumcheckKB, Doom.sumcheckKB, bindB_val₂, roundKB_val₂, andThen_val, iteD_val₂,
      doomSampleB_val₂, noneB_val₂, sumcheckKB_val₂ count n]

theorem packKB_val₂ : ∀ rs acc value scale,
    val₂ (Steps.packKB cl f r rs acc value scale) =
      Doom.packKB (fun h ↦ (cl h).val) f (fun q ↦ (r q).val) rs acc value scale
  | [], _, _, _ => noneB_val₂
  | rk :: rs, acc, value, scale => by
    simp only [Steps.packKB, Doom.packKB, bindB_val₂, roundKB_val₂, andThen_val, iteD_val₂,
      doomSampleB_val₂, noneB_val₂, packKB_val₂ rs]

end Generic

section Reduction

variable {β : Type} (cl : List Ev → Counted (List β)) (r : β → Counted Bool)

theorem tailKB_val₂ (tq : β → States) (P : ℕ) (claim : KeccakClaim) (s : E)
    (res : E × E × List E) (res2 : List E × E) :
    val₂ (Steps.tailKB cl r tq P claim s res res2) =
      Doom.tailKB (fun h ↦ (cl h).val) (fun q ↦ (r q).val) tq P claim s res res2 := by
  simp only [Steps.tailKB, Doom.tailKB, bindB_val₂, doomReadNB_val₂, andThen_val, noneB_val₂,
    doomSampleB_val₂]

theorem layerKB_val₂ (tq : β → States) (stp P : ℕ) (claim : KeccakClaim) :
    val₂ (Steps.layerKB cl r tq stp P claim) =
      Doom.layerKB (fun h ↦ (cl h).val) (fun q ↦ (r q).val) tq stp P claim := by
  simp only [Steps.layerKB, Doom.layerKB, bindB_val₂, doomReadNB_val₂, andThen_val, noneB_val₂,
    iteD_val₂, doomSampleB_val₂, packKB_val₂, sumcheckKB_val₂, tailKB_val₂]

variable (qk : β → ℕ → K) (P : ℕ)

theorem layersKB_val₂ : ∀ n d claim,
    val₂ (Steps.layersKB cl r qk P n d claim) =
      Doom.layersKB (fun h ↦ (cl h).val) (fun q ↦ (r q).val) qk P n d claim
  | 0, _, _ => noneB_val₂
  | n + 1, d, claim => by
    simp only [Steps.layersKB, Doom.layersKB, bindB_val₂, layerKB_val₂, iteD_val₂,
      layersKB_val₂ n (d + 1)]

theorem inputKB_val₂ (claim : KeccakClaim) :
    val₂ (Steps.inputKB cl r qk P claim) =
      Doom.inputKB (fun h ↦ (cl h).val) (fun q ↦ (r q).val) qk P claim := by
  simp only [Steps.inputKB, Doom.inputKB, bindB_val₂, sumcheckKB_val₂, iteD_val₂, noneB_val₂,
    doomReadNB_val₂, andThen_val]

theorem midKB_val₂ (inst segment lanesPt output : List E) (committed : E) :
    val₂ (Steps.midKB cl r qk P inst segment lanesPt output committed) =
      Doom.midKB (fun h ↦ (cl h).val) (fun q ↦ (r q).val) qk P inst segment lanesPt output
        committed := by
  simp only [Steps.midKB, Doom.midKB, bindB_val₂, layersKB_val₂, andThen_val, iteD_val₂,
    sumcheckKB_val₂, noneB_val₂, readB_val₂, doomedB_val, inputKB_val₂]

theorem gkrKB_val₂ (inst output : List E) :
    val₂ (Steps.gkrKB cl r qk P inst output) =
      Doom.gkrKB (fun h ↦ (cl h).val) (fun q ↦ (r q).val) qk P inst output := by
  simp only [Steps.gkrKB, Doom.gkrKB, bindB_val₂, doomSampleNB_val₂, andThen_val, iteD_val₂,
    readB_val₂, doomedB_val, midKB_val₂]

end Reduction

theorem keccakColC_val (prog : LeanIsaProgram) (s : Sizes) (claims : List ColumnClaim) :
    (fun q ↦ (do
      let cl' ← Counted.filter (fun c ↦ priced 26 (decide (c.column ∉ keccakOutputColumns))) claims
      columnClaimsHoldC (verifierLayout prog s) cl' q : Counted Bool).val) =
      fun q ↦ decide (ColumnClaimsHold (verifierLayout prog s)
        (claims.filter fun c ↦ c.column ∉ keccakOutputColumns) q) := by
  funext q
  simp only [bind_val, filter_val, priced_val]
  exact Bool.eq_iff_iff.mpr ((columnClaimsHoldC_iff _ _ _).trans decide_eq_true_iff.symm)

theorem keccakPhaseKB_val₂ (prog : LeanIsaProgram) (s : Sizes)
    (cs : List Ev → Counted (List (Column (verifierLayout prog s).stackLog)))
    (claims : List ColumnClaim) :
    val₂ (Steps.keccakPhaseKB prog s cs claims) =
      Doom.keccakPhaseKB prog s (fun h ↦ (cs h).val) claims := by
  simp only [Steps.keccakPhaseKB, Doom.keccakPhaseKB, iteD_val₂, ite_true, bindB_val₂, noneB_val₂,
    gkrKB_val₂, keccakColC_val]

variable (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
  (cs : List Ev → Counted (List (Column (verifierLayout prog s).stackLog)))

theorem ringB_val₂ (cl : List ColumnClaim) (pt sv : List E) :
    val₂ (Steps.ringB prog s cs cl pt sv) = Doom.ringB prog s (fun h ↦ (cs h).val) cl pt sv := by
  have hr : (fun acc q ↦ (ringAliveC (verifierLayout prog s) cl (s.τ 5) pt sv acc q).val) =
      fun acc q ↦ decide (RingAlive (verifierLayout prog s) cl (s.τ 5) pt sv acc q) := by
    funext acc q
    exact Bool.eq_iff_iff.mpr ((ringAliveC_iff _ _ _ _ _ _ _).trans decide_eq_true_iff.symm)
  simp only [Steps.ringB, Doom.ringB, iteD_val₂, bindB_val₂, doomSampleNB_val₂, hr, noneB_val₂]

theorem ringPartB_val₂ (dS : List ColumnClaim → E × (List E → E) → List Ev → List Ev → Counted Bool)
    (cl : List ColumnClaim) (pt sv : List E) :
    val₂ (Steps.ringPartB prog s ρ cs dS cl pt sv) =
      Doom.ringPartB prog s ρ (fun h ↦ (cs h).val) (fun cl y ↦ val₂ (dS cl y)) cl pt sv := by
  simp only [Steps.ringPartB, Doom.ringPartB, bindB_val₂, frameB_val₂, ringB_val₂]
  rfl

theorem keccakPartB_val₂
    (dS : List ColumnClaim → E × (List E → E) → List Ev → List Ev → Counted Bool)
    (cl : List ColumnClaim) :
    val₂ (Steps.keccakPartB prog s ρ cs dS cl) =
      Doom.keccakPartB prog s ρ (fun h ↦ (cs h).val) (fun cl y ↦ val₂ (dS cl y)) cl := by
  simp only [Steps.keccakPartB, Doom.keccakPartB, bindB_val₂, frameB_val₂, keccakPhaseKB_val₂,
    iteD_val₂, ringPartB_val₂]
  rfl

end
end Recursion.Steps

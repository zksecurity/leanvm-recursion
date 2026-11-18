/-
  Recursion.Seg.Agree

  At Keccak's segments, the doom at two segment functions is leanVM's.
-/

module

public import RecursionStatement.Seg.Doom
public import Recursion.Doom

/-!
# The doom at Keccak's segments

At `deployedSegments` every relation of `RecursionStatement/Seg/Relations` is leanVM's by
definition, and the executable doom `Seg.doomAt` is `leanVmDoom` (`doomAt_deployed`): phase by
phase, the Boolean tests agree where they decide a relation through a different instance
(`tableRelB_deployed`, `claimsHoldB_deployed`, `auxB_deployed`), and the first claim of the Keccak
reduction reads the same states (`claimTrueB_endStates_deployed`). On reachable histories it then
decides leanVM's doom (`doomAt_deployed_iff`).
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

variable (prog : LeanIsaProgram) (s : Sizes)

theorem tableRelB_deployed :
    tableRelB deployedSegments prog s = Doom.tableRelB (inst prog s) := by
  funext j x o
  exact congrArg₂ (· && ·) (decide_eq_decide.mpr Iff.rfl) (decide_eq_decide.mpr Iff.rfl)

theorem busTableB_deployed (cl : Word → List (∀ i, TheOracle (inst prog s) i))
    (input : PublicInput) :
    busTableB deployedSegments prog s cl input =
      Doom.busTableB prog s (some (keccakRegion prog s)) cl input := by
  unfold busTableB tablePhaseB tableSumcheckB
  rw [tableRelB_deployed]
  rfl

theorem claimsHoldB_deployed : claimsHoldB deployedSegments prog s = Doom.claimsHoldB prog s := by
  funext cl q
  simp only [claimsHoldB, Doom.claimsHoldB]
  congr 1

theorem auxB_deployed : auxB deployedSegments prog s = Doom.auxB prog s := by
  funext p q
  exact decide_eq_decide.mpr Iff.rfl

theorem restPubB_deployed (ρ : ℕ) (cs : List Ev → List (Column (verifierLayout prog s).stackLog))
    (input : PublicInput) (cl : List ColumnClaim)
    (dK : List ColumnClaim → List Ev → List Ev → Bool) :
    restPubB deployedSegments prog s ρ cs input cl dK = Doom.restPubB prog s ρ cs input cl dK := by
  unfold restPubB pubGuardB pubPartB pubPhaseB pubPostB pubPreB
  rw [claimsHoldB_deployed, auxB_deployed]
  rfl

/-- At Keccak's segments, the states twelve rounds into each segment are leanVM's at depth `0`. -/
theorem claimTrueB_endStates_deployed (h : ℕ) (col : ℕ → K) (P : ℕ) (c : KeccakClaim) :
    Doom.claimTrueB (endStates deployedSegments h col) P c =
      Doom.claimTrueB (statesAt h col 0) P c := by
  unfold Doom.claimTrueB
  rw [claimSum_congr (st := endStates deployedSegments h col) (st' := statesAt h col 0) P
    fun m x j hm _ ↦ by
      simp only [endStates, segEnd, hm, ↓reduceDIte]
      rfl]

theorem gkrKB_deployed {β : Type} (cl : List Ev → List β) (r : β → Bool) (qk : β → ℕ → K)
    (P : ℕ) (inst output : List E) :
    gkrKB deployedSegments cl r qk P inst output = Doom.gkrKB cl r qk P inst output := by
  unfold gkrKB Doom.gkrKB
  simp only [claimTrueB_endStates_deployed]
  rfl

theorem keccakPartB_deployed (ρ : ℕ) (cs : List Ev → List (Column (verifierLayout prog s).stackLog))
    (dS : List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool) :
    keccakPartB deployedSegments prog s ρ cs dS = Doom.keccakPartB prog s ρ cs dS := by
  funext cl
  unfold keccakPartB keccakPhaseKB
  simp only [gkrKB_deployed]
  rfl

theorem leanVmWith_deployed (input : PublicInput) (cands : Doom.CandSource prog)
    (tail : Doom.DoomTail prog) :
    leanVmWith deployedSegments prog input cands tail = Doom.leanVmWith prog input cands tail := by
  funext h
  unfold leanVmWith doomFrom leanVmB realB restB
  simp only [keccakPartB_deployed, restPubB_deployed, busTableB_deployed]
  rfl

/-- **At Keccak's segments, the doom at two segment functions is leanVM's doom, computed.** -/
theorem doomAt_deployed (input : PublicInput) :
    doomAt deployedSegments prog input = leanVmDoom prog input :=
  leanVmWith_deployed prog input _ _

/-- **At Keccak's segments, the doom at two segment functions decides leanVM's doom** on
reachable histories. -/
theorem doomAt_deployed_iff (input : PublicInput) {h : List Ev}
    (hr : (programOf prog input).Reachable h) :
    doomAt deployedSegments prog input h = true ↔ (Sound.leanVmCert prog input).D h := by
  rw [doomAt_deployed]
  exact leanVmDoomDecides prog input h hr

end
end Recursion.Seg

/-
  RecursionStatement.Doom.Ring

  The executable doom of leanVM's ring switching, and of the Keccak phase followed by ring
  switching, for a decided stacked opening, over a list source of candidates.
-/

module

public import RecursionStatement.Doom.Keccak

/-!
# Ring switching

* `ringB`: `ringSpec`, the six coefficients' challenges with `RingAlive` computed.
* `ringPartB dS`: `ringPart`, ring switching with the stack's shape, then `dS cl y`, the doom of
  the stacked opening from the claims and ring switching's value.
* `keccakPartB σ dS`: `keccakPart`, the Keccak phase at segment functions `σ` with the stack's
  shape, then `ringPartB dS`.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa

@[expose] public section

instance instDecidableRingAlive (layout : Verifier.Layout) (claims : List ColumnClaim) (h₅ : ℕ)
    (pt sv acc : List E) (q : Column layout.stackLog) :
    Decidable (RingAlive layout claims h₅ pt sv acc q) :=
  @instDecidableAnd _ _ (List.decidableBAll _ _) (Nat.decidableBallLT _ _)

section Ring

variable (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
  (cs : List Ev → List (Column (verifierLayout prog s).stackLog))

/-- **`ringSpec`'s doom** at the verifier's layout. -/
def ringB (cl : List ColumnClaim) (pt sv : List E) : List Ev → List Ev → Bool :=
  if pt.length = s.τ 5 + 6 ∧ sv.length = 64 then
    bindB (VerifierProgram.sampleChallenges 6)
      (doomSampleNB cs (fun acc q ↦
        decide (RingAlive (verifierLayout prog s) cl (s.τ 5) pt sv acc q)) 6 []) fun _ ↦ noneB
  else fun _ _ ↦ false

/-- **`ringPart`'s doom**: ring switching with the stack's shape, then the stacked opening's
doom `dS`. -/
def ringPartB (dS : List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool)
    (cl : List ColumnClaim) (pt sv : List E) : List Ev → List Ev → Bool :=
  bindB (ringSwitch pt sv)
    (frameB (stackShapeB (verifierLayout prog s).stackLog ρ) (ringB prog s cs cl pt sv)) fun y ↦
    dS cl y

end Ring

/-- **`keccakPart`'s doom** at segment functions `σ`: the Keccak phase with the stack's shape,
then `ringPartB dS`. -/
def keccakPartB (σ : Segments) (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
    (cs : List Ev → List (Column (verifierLayout prog s).stackLog))
    (dS : List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool) (cl : List ColumnClaim) :
    List Ev → List Ev → Bool :=
  bindB (keccakPhaseClaims (verifierLayout prog s) cl)
    (frameB (stackShapeB (verifierLayout prog s).stackLog ρ) (keccakPhaseKB σ prog s cs cl)) fun r ↦
    if r.1.length ≤ 550 then ringPartB prog s ρ cs dS r.1 r.2.1 r.2.2 else fun _ _ ↦ false

end
end Recursion.Doom

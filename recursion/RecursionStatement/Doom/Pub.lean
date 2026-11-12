/-
  RecursionStatement.Doom.Pub

  The executable doom of leanVM's public-input phase, at the table sumcheck's point read off the
  program's claims.
-/

module

public import RecursionStatement.Doom.Commit
public import RecursionStatement.Doom.Table

/-!
# The public input

* `csList prog s ρ h`: the candidates of the history's stack word, as stacks of the verifier's
  layout (`Cs`, through `candList`).
* `wireHoldsB`, `pubPreB`, `pubPostB`, `outLanesB`: `WireHolds`, `PubPre`, `PubPost` and
  `OutLanesAt`, computed, the Keccak predicate read at a prefix `p` of the table sumcheck's point.
* `pubPartB`: `pubPartAt` at a point whose low `τ_KECCAK` coordinates are `p`, followed by the
  decided doom `dK` of the Keccak reduction and what follows it.
* `pubPointOf cl`: the point of the claim on column `113` (the first `KECCAK` output lane) among
  the program's claims; `restPubB`: the doom of `Spec.exPre` over `pubPartAt`, at that point.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

variable (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)

/-- **The history's candidates, as stacks of the verifier's layout.** -/
def csList (h : List Ev) : List (Column (verifierLayout prog s).stackLog) :=
  (firstCands prog s ρ h).map (castColumn (stackLog_verifierLayout prog s).symm)

instance instDecidableStackClaimHolds (μ : ℕ) (c : StackClaim) (q : Column μ) :
    Decidable (StackClaim.Holds μ c q) :=
  inferInstanceAs (Decidable (_ = _))

instance instDecidableWireHolds (c : Verifier.ColumnClaim)
    (q : Column (verifierLayout prog s).stackLog) : Decidable (WireHolds prog s c q) := by
  unfold WireHolds
  split
  · exact inferInstanceAs (Decidable (∃ _ : c.point.length = s.τ 5, _))
  · exact inferInstance

/-- The program's claims hold of a candidate, computed. -/
def claimsHoldB (cs : List Verifier.ColumnClaim) (q : Column (verifierLayout prog s).stackLog) :
    Bool :=
  cs.all fun c ↦ decide (WireHolds prog s c q)

/-- The Keccak predicate at a point with low coordinates `p`, computed. -/
def auxB (p : List E) (q : Column (verifierLayout prog s).stackLog) : Bool :=
  decide ((leanIsaInstance prog s).auxAt p (toI prog s q))

/-- `OutLanesAt` at a point with low coordinates `p`, computed. -/
def outLanesB (cl : List Verifier.ColumnClaim) (p : List E) : Bool :=
  (List.finRange 25).all fun l ↦ cl.any fun c ↦
    decide (c.column = 113 + l.val) && decide (c.point = p.take (s.τ 5))

/-- `PubPre` at a point with low coordinates `p`, computed. -/
def pubPreB (cl : List Verifier.ColumnClaim) (input : PublicInput) (p : List E) (h : List Ev) :
    Bool :=
  (csList prog s ρ h).all fun q ↦
    !(claimsHoldB prog s cl q &&
      decide ((leanIsaInstance prog s).PublicLinesHold input (toI prog s q)) && auxB prog s p q)

/-- `PubPost` at a point with low coordinates `p`, computed. -/
def pubPostB (cl pc : List Verifier.ColumnClaim) (p : List E) (h : List Ev) : Bool :=
  (csList prog s ρ h).all fun q ↦ !(claimsHoldB prog s (cl ++ pc) q && auxB prog s p q)

/-- **`pubPhaseSpec`'s doom**, at a point with low coordinates `p`. -/
def pubPhaseB (input : PublicInput) (cl : List Verifier.ColumnClaim) (p : List E) :
    List Ev → List Ev → Bool :=
  bindB VerifierProgram.sampleChallenge
    (sampleB fun r h ↦ pubPostB prog s ρ cl
      (pubClaims (verifierLayout prog s) (publicInputDigest input) r) p h) fun _ ↦ noneB

/-- **`pubPartAt`'s doom** at a point with low coordinates `p`, followed by the doom `dK` of the
Keccak reduction from the claims. -/
def pubPartB (input : PublicInput) (cl : List Verifier.ColumnClaim) (p : List E)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  if outLanesB s cl p then
    bindB (Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input))
      (frameB (stackShapeB (verifierLayout prog s).stackLog ρ) (pubPhaseB prog s ρ input cl p))
      fun pc ↦ if pc.length ≤ 3 then dK (cl ++ pc) else fun _ _ ↦ false
  else fun _ _ ↦ false

/-- **The table sumcheck's point**, low coordinates: the point of the claim on column `113`. -/
def pubPointOf (cl : List Verifier.ColumnClaim) : Option (List E) :=
  (cl.find? fun c ↦ decide (c.column = 113)).map (·.point)

/-- **The doom after the table sumcheck** (`Spec.exPre` over `pubPartAt`), at the point read off
the claims. -/
def restPubB (input : PublicInput) (cl : List Verifier.ColumnClaim)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  match pubPointOf cl with
  | some p₀ =>
    let p := (vecOf (leanIsaInstance prog s).τmax p₀).toList.take (s.τ 5)
    fun h₀ l ↦ (outLanesB s cl p && pubPreB prog s ρ cl input p h₀ &&
      stackShapeB (verifierLayout prog s).stackLog ρ h₀) && pubPartB prog s ρ input cl p dK h₀ l
  | none => fun _ _ ↦ false

end
end Recursion.Doom

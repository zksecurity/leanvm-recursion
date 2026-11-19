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

Each definition reads the candidates of the history from a list source `cs` (`Cs`, listed), and
the claims on the output lanes and the Keccak predicate at segment functions `σ`.

* `claimsHoldB`, `auxB`, `pubPreB`, `pubPostB`, `outLanesB`: `WireHolds`, the Keccak predicate,
  `PubPre`, `PubPost` and `OutLanesAt`, computed, the Keccak predicate read at a prefix `p` of the
  table sumcheck's point.
* `pubPartB`: `pubPartAt` at a point whose low `τ_KECCAK` coordinates are `p`, followed by the
  decided doom `dK` of the Keccak reduction and what follows it.
* `pubPointOf cl`: the point of the claim on column `113` (the first `KECCAK` output lane) among
  the program's claims; `pubGuardB`: what the doom checks where the public input starts;
  `restPubB`: the doom of `Spec.exPre` over `pubPartAt`, at that point.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

variable (σ : Segments) (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
  (cs : List Ev → List (Column (verifierLayout prog s).stackLog))

/-- The program's claims hold of a candidate at `σ`, computed. -/
def claimsHoldB (cl : List Verifier.ColumnClaim) (q : Column (verifierLayout prog s).stackLog) :
    Bool :=
  cl.all fun c ↦ decide (Seg.WireHolds σ prog s c q)

/-- The Keccak predicate at `σ` at a point with low coordinates `p`, computed. -/
def auxB (p : List E) (q : Column (verifierLayout prog s).stackLog) : Bool :=
  decide (Seg.auxAt σ (Seg.inst prog s) p (toI prog s q))

/-- `OutLanesAt` at a point with low coordinates `p`, computed. -/
def outLanesB (cl : List Verifier.ColumnClaim) (p : List E) : Bool :=
  (List.finRange 25).all fun l ↦ cl.any fun c ↦
    decide (c.column = 113 + l.val) && decide (c.point = p.take (s.τ 5))

/-- `PubPre` at `σ` at a point with low coordinates `p`, computed. -/
def pubPreB (cl : List Verifier.ColumnClaim) (input : PublicInput) (p : List E) (h : List Ev) :
    Bool :=
  (cs h).all fun q ↦
    !(claimsHoldB σ prog s cl q &&
      decide ((leanIsaInstance prog s).PublicLinesHold input (toI prog s q)) && auxB σ prog s p q)

/-- `PubPost` at `σ` at a point with low coordinates `p`, computed. -/
def pubPostB (cl pc : List Verifier.ColumnClaim) (p : List E) (h : List Ev) : Bool :=
  (cs h).all fun q ↦ !(claimsHoldB σ prog s (cl ++ pc) q && auxB σ prog s p q)

/-- **`pubPhaseSpec`'s doom** at `σ`, at a point with low coordinates `p`. -/
def pubPhaseB (input : PublicInput) (cl : List Verifier.ColumnClaim) (p : List E) :
    List Ev → List Ev → Bool :=
  bindB VerifierProgram.sampleChallenge
    (sampleB fun r h ↦ pubPostB σ prog s cs cl
      (pubClaims (verifierLayout prog s) (publicInputDigest input) r) p h) fun _ ↦ noneB

/-- **`pubPartAt`'s doom** at `σ`, at a point with low coordinates `p`, followed by the doom
`dK` of the Keccak reduction from the claims. -/
def pubPartB (input : PublicInput) (cl : List Verifier.ColumnClaim) (p : List E)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  if outLanesB s cl p then
    bindB (Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input))
      (frameB (stackShapeB (verifierLayout prog s).stackLog ρ) (pubPhaseB σ prog s cs input cl p))
      fun pc ↦ if pc.length ≤ 3 then dK (cl ++ pc) else fun _ _ ↦ false
  else fun _ _ ↦ false

/-- **The table sumcheck's point**, low coordinates: the point of the claim on column `113`. -/
def pubPointOf (cl : List Verifier.ColumnClaim) : Option (List E) :=
  (cl.find? fun c ↦ decide (c.column = 113)).map (·.point)

/-- **The public-input guard** at `σ`: what the doom after the table sumcheck checks at the
history `h₀` where the public input starts, at the point with low coordinates `p`: the output
lanes are claimed at `p`, no candidate satisfies the program's claims, the public lines and the
Keccak predicate at `p`, and the stack has its shape. -/
def pubGuardB (input : PublicInput) (cl : List Verifier.ColumnClaim) (p : List E) (h₀ : List Ev) :
    Bool :=
  outLanesB s cl p && pubPreB σ prog s cs cl input p h₀ &&
    stackShapeB (verifierLayout prog s).stackLog ρ h₀

/-- **The doom after the table sumcheck** at `σ` (`Spec.exPre` over `pubPartAt`), at the point
read off the claims: the public-input guard at its start, and the doom of the public input and
what follows it. -/
def restPubB (input : PublicInput) (cl : List Verifier.ColumnClaim)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  match pubPointOf cl with
  | some p₀ =>
    let p := (vecOf (leanIsaInstance prog s).τmax p₀).toList.take (s.τ 5)
    fun h₀ l ↦ pubGuardB σ prog s ρ cs input cl p h₀ && pubPartB σ prog s ρ cs input cl p dK h₀ l
  | none => fun _ _ ↦ false

end
end Recursion.Doom

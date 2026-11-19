/-
  RecursionStatement.Doom.Cert

  The executable doom of leanVM's certificate, assembled from the phases' up to the public input,
  for a decided continuation from the Keccak reduction on.
-/

module

public import RecursionStatement.Doom.Pub
public import RecursionStatement.Check

/-!
# The certificate's doom

`leanVmCert prog input` is `leanVmSpec`'s doom from the empty history. Its executable counterpart
at segment functions `σ` follows `leanVmSpec`: the announced sizes (dead), then, at the sizes the
announced layout was built from (`sizesOf`, the choice of `bodySpec`), with the candidates of the
stack's word from a source `cands` (a `CandSource`), the stack's root (`commitB`), the bus phase
and the table sumcheck framed with the stack's shape (`busTableB`), and the public input at the
table point (`restPubB`), followed by `dK s ρ`, the doom of the Keccak reduction, ring switching
and the opening from the claims.

* `restB`, `realB`: `restSpec`, `realSpec`; `leanVmB`: `leanVmSpec`.
* `doomFrom σ cands dK h`: the certificate's doom at `σ` at the history `h`.
* `escapeGameWith cands dK`: the escape checker at `doomFrom deployedSegments cands dK`.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open LeanVM.Protocol.KeccakHash

@[expose] public section

variable (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput)

/-- **`restSpec`'s doom** at `σ`: the bus phase and the table sumcheck with the stack's shape,
then the public input at the table point, followed by `dK`. -/
def restB (cands : CandSource prog) (s : Sizes) (ρ : ℕ)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  bindB ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind
      (tablePhaseClaims (verifierLayout prog s)))
    (frameB (stackShapeB (verifierLayout prog s).stackLog ρ)
      (busTableB σ prog s (fun W ↦ (cands s ρ W).map fun q _ ↦ toI prog s q) input)) fun cl ↦
    if cl.length ≤ 545 then restPubB σ prog s ρ (firstCandsWith (cands s ρ)) input cl dK
    else fun _ _ ↦ false

/-- **`realSpec`'s doom** at `σ`: the stack's root, then `restB`. -/
def realB (cands : CandSource prog) (s : Sizes) (ρ : ℕ)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  bindB (commitStack (verifierLayout prog s).stackLog ρ)
    (commitB σ prog input cands (verifierLayout prog s, ρ)) fun _ ↦ restB σ prog input cands s ρ dK

/-- **`leanVmSpec`'s doom** at `σ`, for the doom `dK s ρ` of what follows the public input at
sizes `s` and rate `ρ`. -/
def leanVmB (cands : CandSource prog)
    (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool) :
    List Ev → List Ev → Bool :=
  bindB (verifyExecutionClaims computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
    (bindB (readAnnouncedSizes (bytecodeWords prog)) (fun _ _ ↦ false) fun a ↦
      match sizesOf a.1 with
      | some s => realB σ prog input cands s a.2 (dK s a.2)
      | none => fun _ _ ↦ false)
    fun _ ↦ noneB

/-- **The certificate's doom at `σ` at a history**, for the doom `dK` of what follows the public
input. -/
def doomFrom (cands : CandSource prog)
    (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool) (h : List Ev) : Bool :=
  leanVmB σ prog input cands dK [] h

/-- **The escape game** at the doom `doomFrom deployedSegments cands dK`: no collision among the
listed inputs, the run accepts, and a group of the listed history leaves the doom from a boundary,
opening no column or over complete words. -/
def escapeGameWith (cands : CandSource prog)
    (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool)
    (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof) : Bool :=
  escapeCheck prog input (doomFrom deployedSegments prog input cands dK) hash perm L π

end
end Recursion.Doom

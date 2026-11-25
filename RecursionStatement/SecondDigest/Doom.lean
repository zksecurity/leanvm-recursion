/-
  RecursionStatement.SecondDigest.Doom

  The executable doom of the verifier with a second public digest, with Keccak's two segments as a
  parameter.
-/

module

public import RecursionStatement.Doom
public import LeanVM.SecondDigest.Certificate
public import LeanVM.SecondDigest.Assemble

/-!
# The doom of the verifier with a second public digest, computed

`leanVmWith₂ σ prog input cands tail` computes the doom of `leanVmSpec₂` as `Doom.leanVmWith` does
leanVM's (`RecursionStatement/Doom.lean`), with Keccak's two segments as a parameter `σ`, from a
source of candidates `cands` and the doom `tail` after the stacked opening's batching challenge. It
differs from leanVM's in the phases `leanVmSpec₂` changes:

* up to the public input it reads the candidates of `cands` that hold the second digest
  (`holdingSource`): the stack's root (`commitB` at that source), the bus phase and the table
  sumcheck, and the public input's guard;
* the public input is the phase for two digests (`pubPhaseB₂`, `pubPartB₂`, `restPubB₂`): the
  layout check, the challenge, and the six claims on all candidates of `cands`;
* the Keccak reduction starts from at most `551` claims and returns at most `552`
  (`keccakPartB₂`).

The phases after the public input are leanVM's (`ringPartB`, `stackedWithB`).

`doomAt₂ σ prog input` is `leanVmWith₂ σ` at the stack's candidates (`stackCands`) and the WHIR
opening (`whirTail`). At Keccak's segments it is the doom of `leanVmCert₂` on every reachable
history (`Recursion.SecondDigest.leanVmWith₂_iff`).
-/

namespace Recursion.SecondDigest

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom

@[expose] public section

section Defs

variable (σ : Segments) (prog : LeanIsaProgram)

noncomputable instance instDecidableStackHoldsSecondDigest (s : Sizes) (second : PublicInput)
    (q : Column (leanIsaInstance prog s).μ) :
    Decidable (StackHoldsSecondDigest prog s second q) := by
  unfold StackHoldsSecondDigest
  infer_instance

/-- **The candidates of a source that hold the second digest.** -/
noncomputable def holdingSource (second : PublicInput) (cands : CandSource prog) :
    CandSource prog :=
  fun s ρ W ↦ (cands s ρ W).filter fun q ↦
    decide (StackHoldsSecondDigest prog s second (toI prog s q))

variable (s : Sizes) (ρ : ℕ) (cs : List Ev → List (Column (verifierLayout prog s).stackLog))
  (input : PublicInput₂)

/-- **`pubPhaseSpec₂`'s doom** at `σ`, at a point with low coordinates `p`: the layout check, the
challenge, and `PubPost` with the six claims. -/
noncomputable def pubPhaseB₂ (cl : List Verifier.ColumnClaim) (p : List E) :
    List Ev → List Ev → Bool :=
  bindB (VerifierProgram.require (MemoryHasFourWords (verifierLayout prog s))) noneB fun _ ↦
    bindB VerifierProgram.sampleChallenge
      (sampleB fun r h ↦ pubPostB σ prog s cs cl
        (pubClaims₂ prog s input.first input.second r) p h) fun _ ↦ noneB

/-- **`pubPartAt₂`'s doom** at `σ`, at a point with low coordinates `p`, followed by the doom
`dK` of the Keccak reduction from the claims. -/
noncomputable def pubPartB₂ (cl : List Verifier.ColumnClaim) (p : List E)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  if outLanesB s cl p then
    bindB (publicInputPhase₂ (verifierLayout prog s) (publicInputDigest input.first)
        (publicInputDigest input.second))
      (frameB (stackShapeB (verifierLayout prog s).stackLog ρ) (pubPhaseB₂ σ prog s cs input cl p))
      fun pc ↦ if pc.length ≤ 6 then dK (cl ++ pc) else fun _ _ ↦ false
  else fun _ _ ↦ false

/-- **The doom after the table sumcheck** at `σ`, at the point read off the claims: the
public-input guard on the candidates `csPre` that hold the second digest, and the doom of the
public input for two digests and what follows it. -/
noncomputable def restPubB₂ (csPre : List Ev → List (Column (verifierLayout prog s).stackLog))
    (cl : List Verifier.ColumnClaim) (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) :
    List Ev → List Ev → Bool :=
  match pubPointOf cl with
  | some p₀ =>
    let p := (vecOf (leanIsaInstance prog s).τmax p₀).toList.take (s.τ 5)
    fun h₀ l ↦ pubGuardB σ prog s ρ csPre input.first cl p h₀ &&
      pubPartB₂ σ prog s ρ cs input cl p dK h₀ l
  | none => fun _ _ ↦ false

/-- **`keccakPart₂`'s doom** at `σ`: the Keccak phase with the stack's shape, then `ringPartB dS`
for at most `552` claims. -/
noncomputable def keccakPartB₂ (dS : List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool)
    (cl : List ColumnClaim) : List Ev → List Ev → Bool :=
  bindB (keccakPhaseClaims (verifierLayout prog s) cl)
    (frameB (stackShapeB (verifierLayout prog s).stackLog ρ) (keccakPhaseKB σ prog s cs cl)) fun r ↦
    if r.1.length ≤ 552 then ringPartB prog s ρ cs dS r.1 r.2.1 r.2.2 else fun _ _ ↦ false

end Defs

section Chain

variable (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput₂)

/-- **`restSpec₂`'s doom** at `σ`: the bus phase and the table sumcheck on the candidates that
hold the second digest with the stack's shape, then the public input, followed by `dK`. -/
noncomputable def restB₂ (cands : CandSource prog) (s : Sizes) (ρ : ℕ)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  bindB ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind
      (tablePhaseClaims (verifierLayout prog s)))
    (frameB (stackShapeB (verifierLayout prog s).stackLog ρ)
      (busTableB σ prog s (fun W ↦ (holdingSource prog input.second cands s ρ W).map
        fun q _ ↦ toI prog s q) input.first)) fun cl ↦
    if cl.length ≤ 545 then
      restPubB₂ σ prog s ρ (firstCandsWith (cands s ρ)) input
        (firstCandsWith (holdingSource prog input.second cands s ρ)) cl dK
    else fun _ _ ↦ false

/-- **`realSpec₂`'s doom** at `σ`: the stack's root on the candidates that hold the second
digest, then `restB₂`. -/
noncomputable def realB₂ (cands : CandSource prog) (s : Sizes) (ρ : ℕ)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  bindB (commitStack (verifierLayout prog s).stackLog ρ)
    (commitB σ prog input.first (holdingSource prog input.second cands) (verifierLayout prog s, ρ))
    fun _ ↦ restB₂ σ prog input cands s ρ dK

/-- **`leanVmSpec₂`'s doom** at `σ`, for the doom `dK s ρ` of what follows the public input. -/
noncomputable def leanVmB₂ (cands : CandSource prog)
    (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool) :
    List Ev → List Ev → Bool :=
  bindB (verifyExecutionClaims₂ computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input.first) (publicInputDigest input.second))
    (bindB (readAnnouncedSizes (bytecodeWords prog)) (fun _ _ ↦ false) fun a ↦
      match sizesOf a.1 with
      | some s => realB₂ σ prog input cands s a.2 (dK s a.2)
      | none => fun _ _ ↦ false)
    fun _ ↦ noneB

/-- **The doom of the verifier with a second public digest, computed**, at segment functions `σ`,
with the stack's candidates from the source `cands` and the doom `tail` after the stacked
opening's batching challenge. -/
noncomputable def leanVmWith₂ (cands : CandSource prog) (tail : DoomTail prog) (h : List Ev) :
    Bool :=
  leanVmB₂ σ prog input cands (fun s ρ ↦ keccakPartB₂ σ prog s ρ
    (firstCandsWith (cands s ρ)) fun cl y ↦ stackedWithB (verifierLayout prog s).stackLog ρ
      (stackClaims prog s cl y) (cands s ρ) (tail s ρ cl y)) [] h

/-- **The doom of the verifier with a second public digest at two segment functions**: its doom
with every read of a segment's endpoint on a candidate's row taken from `σ`. -/
noncomputable def doomAt₂ (h : List Ev) : Bool :=
  leanVmWith₂ σ prog input (stackCands prog) (whirTail prog) h

end Chain

end
end Recursion.SecondDigest

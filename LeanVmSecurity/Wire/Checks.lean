/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Algebra
public import LeanVmSecurity.Wire.Proof
public import LeanVmSecurity.Pcs.Verifier
public import LeanVmSecurity.Compiled.Soundness
meta import Mathlib.Tactic.DSimpPercent

/-! Executable checks for the production parser's authenticated compiled path. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security

section

/-- Decide a finite sumcheck block using its actual round checks. -/
def roundsDecidable {E M : Type} : {n : ℕ} → (ops : Fin n → Sumcheck.MessageOps E M) →
    (polys : Fin n → M) → (challenges : Fin n → E) → (value : E) →
    Decidable (Keccak.Gkr.roundsValid ops polys challenges value)
  | 0, _, _, _, _ => isTrue trivial
  | _ + 1, ops, polys, challenges, value =>
      @instDecidableAnd ((ops 0).accept value (polys 0) = true)
        (Keccak.Gkr.roundsValid (fun i => ops i.succ) (fun i => polys i.succ)
          (fun i => challenges i.succ) ((ops 0).evaluate value (polys 0) (challenges 0)))
        inferInstance (roundsDecidable (fun i => ops i.succ) (fun i => polys i.succ)
          (fun i => challenges i.succ) ((ops 0).evaluate value (polys 0) (challenges 0)))

/-- Cache every position weight of a verifier claim. -/
def cacheClaim {p : Nat} (c : Keccak.Gkr.Claim E p) : Keccak.Gkr.Claim E p :=
  let image := Vector.ofFn c.weights
  { c with weights := fun i => image[i] }
/-- Materializing a claim preserves its exact fields. -/
theorem cacheClaim_eq {p : Nat} (c : Keccak.Gkr.Claim E p) : cacheClaim c = c := by
  simp only [cacheClaim, Fin.getElem_fin, Vector.getElem_ofFn]
/-- Decide finite sumcheck validity with its actual Boolean checks. -/
local instance roundsInstance {S M : Type} {n : Nat}
    (ops : Fin n → Sumcheck.MessageOps S M) (polys : Fin n → M)
    (challenges : Fin n → S) (value : S) :
    Decidable (Keccak.Gkr.roundsValid ops polys challenges value) :=
  roundsDecidable ops polys challenges value
/-- Decide a layer over a materialized claim. -/
@[noinline] def layerDecidableRaw {p : Nat} (d : Fin 12) (c : Keccak.Gkr.Claim E p)
    (t : Keccak.Gkr.LayerTranscript E p) : Decidable (Keccak.Gkr.layerValid d c t) := by
  unfold Keccak.Gkr.layerValid
  infer_instance
/-- Decide a layer with its position weights shared between all checks. -/
def layerDecidable {p : Nat} (d : Fin 12) (c : Keccak.Gkr.Claim E p)
    (t : Keccak.Gkr.LayerTranscript E p) : Decidable (Keccak.Gkr.layerValid d c t) := by
  letI := layerDecidableRaw d (cacheClaim c) t
  exact decidable_of_iff (Keccak.Gkr.layerValid d (cacheClaim c) t) (by rw [cacheClaim_eq])
/-- Decide terminal opening equations over a materialized claim. -/
@[noinline] def openingsDecidableRaw {p : Nat} (c : Keccak.Gkr.Claim E p)
    (t : Keccak.Gkr.Transcript E p) : Decidable (Keccak.Gkr.openingsValid c t) := by
  unfold Keccak.Gkr.openingsValid Keccak.Gkr.inputWeight
  infer_instance
/-- Decide terminal openings with shared position weights. -/
def openingsDecidable {p : Nat} (c : Keccak.Gkr.Claim E p)
    (t : Keccak.Gkr.Transcript E p) : Decidable (Keccak.Gkr.openingsValid c t) := by
  letI := openingsDecidableRaw (cacheClaim c) t
  exact decidable_of_iff (Keccak.Gkr.openingsValid (cacheClaim c) t) (by rw [cacheClaim_eq])

/-- Decide all twelve GKR layers and terminal openings with constant public output lanes. -/
def gkrDecidable {p : ℕ} (x : E) (out : Compose.TableOutput)
    (transcript : Keccak.Gkr.Transcript E p) :
    Decidable (Keccak.Gkr.Accepts x (Compose.outputTable p out) transcript) := by
  letI := fun (d : Fin 12) (c : Keccak.Gkr.Claim E p) (t : Keccak.Gkr.LayerTranscript E p) =>
    layerDecidable d c t
  letI := fun (c : Keccak.Gkr.Claim E p) (t : Keccak.Gkr.Transcript E p) =>
    openingsDecidable c t
  unfold Keccak.Gkr.Accepts Keccak.Gkr.claimAt
  simp only [Keccak.Gkr.firstClaim, Keccak.Gkr.outputClaimAt, Compose.outputTable_mle,
    Keccak.Gkr.nextClaim_code]
  infer_instance

/-- All public equations, independent of an extracted candidate. -/
def publicAccepted (prog : Semantics.Program) (layout : Layout) {p : ℕ}
    (out : Compose.TableOutput) (transcript : Keccak.Gkr.Transcript E p) : Prop :=
  (match out with
    | none => False
    | some out => out.active = true ∧ out.bus.point.length = layout.busDepth prog) ∧
    Keccak.Gkr.Accepts (ofK g) (Compose.outputTable p out) transcript

/-- Decide the outer endpoint's public checks, including all GKR equations. -/
def publicDecidable (prog : Semantics.Program) (layout : Layout) {p : ℕ}
    (out : Compose.TableOutput) (transcript : Keccak.Gkr.Transcript E p) :
    Decidable (publicAccepted prog layout out transcript) := by
  letI := gkrDecidable (ofK g) out transcript
  unfold publicAccepted
  cases out <;> infer_instance

/-- Physical columns, ring-switched bits and the packed word in their production claim order. -/
def openingClaims {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) (input : Semantics.PublicInput) (out : Compose.OuterOutput p) :
    List (Whir.Claim E M) :=
  let transcript := out.1.2
  let statement := dsimp% only [Compose.sliceStatement, Keccak.Gkr.nextClaim]
    (Compose.sliceStatement transcript)
  let ring : Whir.Claim E M := ⟨RingSwitch.ringWeightWith setup.packedLift statement out.2,
    RingSwitch.ringTarget statement out.2⟩
  let physical := ((Compose.columnPool prog setup.layout input out.1.1.1.2 (some out.1.1.2)).filter
    (fun claim => decide (¬ Compose.virtualOutput claim))).map setup.columnClaim
  let word : Whir.Claim E M := ⟨Pcs.cachedEqWeight (setup.packedLift
    (Keccak.Gkr.appendSlot transcript.instancePoint transcript.openings.outputPoint)),
      transcript.openings.outputValue⟩
  ring :: (physical ++ [word])

/-- Runtime claims coincide with the typed verifier's physical opening pool. -/
theorem openingClaims_eq {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (out : Compose.OuterOutput p) :
    openingClaims (setupData params) input out = out.claims params.stack input := by
  simp only [openingClaims, Compose.OuterOutput.claims, Compose.openingClaims,
    RingSwitch.outputClaim, Compose.wordClaim,
    Compose.physicalClaims, setupData, Pcs.cachedEqWeight_eq]
  congr 2
  funext u
  exact RingSwitch.ringWeightWith_eq _ _ _ u

/-- The runtime verifier checks the public equations and every authenticated query batch. -/
def openingAccepted {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) (input : Semantics.PublicInput)
    (proof : StandardBcs.FSProof PUnit Commit.Digest Openings (fun _ => setup.presentation.coin)) : Prop :=
  let path := setup.presentation.openedPath proof.2.1 proof.2.2
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p)
    (Whir.opening E setup.schedule) path.2
  let out := outerOutput prog setup.layout p parts.1
  publicAccepted prog setup.layout out.1.1.1.2 out.1.2 ∧
    Pcs.acceptsCached (algebraMap K E) setup.schedule (fun x u => ofK (path.1 x u))
      (openingClaims setup input out) parts.2 = true ∧
    proof.2.2.map OpeningBatch.queries = whirQueries setup.schedule parts.2 ∧
    proof.2.2.length = (setup.presentation.trees proof.2.1 proof.2.2 0).length ∧
    ∀ tree ∈ setup.presentation.trees proof.2.1 proof.2.2 0, tree.accepts

/-- Decide the opened-word verifier without constructing analysis-only parameter fields. -/
def openingDecidable {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) (input : Semantics.PublicInput)
    (proof : StandardBcs.FSProof PUnit Commit.Digest Openings (fun _ => setup.presentation.coin)) :
    Decidable (openingAccepted setup input proof) := by
  let path := setup.presentation.openedPath proof.2.1 proof.2.2
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p)
    (Whir.opening E setup.schedule) path.2
  let out := outerOutput prog setup.layout p parts.1
  letI := publicDecidable prog setup.layout out.1.1.1.2 out.1.2
  unfold openingAccepted TreeOpening.accepts
  infer_instance

/-- Runtime opening checks agree with the compiled typed predicate at certified parameters. -/
theorem openingAccepted_iff {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (proof : Compiled.Proof params) :
    openingAccepted (setupData params) input proof ↔ openingAccept params proof := by
  unfold openingAccepted openingAccept Compose.Accepts
  dsimp only
  rw [openingClaims_eq, Pcs.acceptsCached_eq]
  simp only [setupData, ← outerOutput_eq, Compose.publicAccepted, publicAccepted]
  tauto

/-- Every production algebra, authentication, setup and grinding check on the decoded body. -/
def check {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) (bytecode : ByteArray) (input : Semantics.PublicInput)
    (body : ProofBody setup) : Bool :=
  let proof := compiled setup bytecode input body
  decide (bytecode = Commit.programBytes prog) &&
    grindingCheck setup.presentation (readers setup) proof.2.1 (initialState bytecode input) &&
    @decide (openingAccepted setup input proof) (openingDecidable setup input proof)

/-- Byte-level acceptance reconstructs a transcript satisfying the typed compiled verifier. -/
theorem check_iff {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray)
    (body : ProofBody (setupData params)) :
    check (setupData params) bytecode input body = true ↔
      Compiled.verify params bytecode (compiled (setupData params) bytecode input body) := by
  have consistent := duplex_consistent params bytecode body.messages
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, grindingCheck_iff, openingAccepted_iff]
  unfold Compiled.verify StandardBcs.verify Compiled.accept
  change ((_ ∧ _) ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  tauto

end
end LeanVmSecurity.Wire

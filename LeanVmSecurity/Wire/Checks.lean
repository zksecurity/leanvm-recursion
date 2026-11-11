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
  let path := setup.presentation.openedPath Commit.hash proof.2.1 proof.2.2
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p)
    (Whir.opening E setup.schedule) path.2
  let out := outerOutput prog setup.layout p parts.1
  publicAccepted prog setup.layout out.1.1.1.2 out.1.2 ∧
    Pcs.acceptsCached (algebraMap K E) setup.schedule (Whir.mapMasked ofK path.1)
      (openingClaims setup input out) parts.2 = true ∧
    proof.2.2.map OpeningBatch.queries = whirQueries setup.schedule parts.2 ∧
    proof.2.2.length = (setup.presentation.trees proof.2.1 proof.2.2 0).length ∧
    ∀ tree ∈ setup.presentation.trees proof.2.1 proof.2.2 0, tree.accepts Commit.hash

/-- Decide the opened-word verifier without constructing analysis-only parameter fields. -/
def openingDecidable {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) (input : Semantics.PublicInput)
    (proof : StandardBcs.FSProof PUnit Commit.Digest Openings (fun _ => setup.presentation.coin)) :
    Decidable (openingAccepted setup input proof) := by
  let path := setup.presentation.openedPath Commit.hash proof.2.1 proof.2.2
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p)
    (Whir.opening E setup.schedule) path.2
  let out := outerOutput prog setup.layout p parts.1
  letI := publicDecidable prog setup.layout out.1.1.1.2 out.1.2
  unfold openingAccepted TreeOpening.accepts
  infer_instance

/-- Commitments from an offset on read only the openings at and after it. -/
theorem trees_congr {original : Protocol} (presentation : Presentation original)
    (path : (StandardBcs.compile Commit.Digest presentation.coin).tree.ExecutionPath)
    (openings other : Openings) (offset : ℕ)
    (same : ∀ index, openingAt openings (offset + index) = openingAt other (offset + index)) :
    presentation.trees path openings offset = presentation.trees path other offset := by
  induction presentation generalizing offset with
  | refine wire projection ih => exact ih path offset same
  | done => rfl
  | sender encode next ih => exact ih path.1 path.2 offset same
  | reveal encode next ih => exact ih path.2 offset same
  | merkle layout next ih =>
      change (⟨path.1, layout.height, layout.rowWords, layout.leafWords, openingAt openings offset⟩ ::
        next.trees path.2 openings (offset + 1)) =
        ⟨path.1, layout.height, layout.rowWords, layout.leafWords, openingAt other offset⟩ ::
          next.trees path.2 other (offset + 1)
      have head : openingAt openings offset = openingAt other offset := same 0
      rw [head, ih path.2 (offset + 1) fun index => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 index] using same (index + 1)]
  | announce encode valid next ih => exact ih path.1 path.2 offset same
  | grind bits next ih => exact ih path.2 offset same
  | challenge move shape draw next ih => exact ih path.2 offset same

/-- Oracle words from an offset on read only the openings at and after it. -/
theorem openedMessages_congr {original : Protocol} (presentation : Presentation original)
    (path : (StandardBcs.compile Commit.Digest presentation.coin).tree.ExecutionPath)
    (openings other : Openings) (offset : ℕ)
    (same : ∀ index, openingAt openings (offset + index) = openingAt other (offset + index)) :
    presentation.openedMessages Commit.hash path openings offset = presentation.openedMessages Commit.hash path other offset := by
  induction presentation generalizing offset with
  | refine wire projection ih => exact ih path offset same
  | done => rfl
  | sender encode next ih => exact ih path.1 path.2 offset same
  | reveal encode next ih => exact ih path.2 offset same
  | merkle layout next ih =>
      funext occurrence
      rcases occurrence with occurrence | occurrence
      · change layout.decode (TreeOpening.openedLeaves Commit.hash
            ⟨path.1, layout.height, layout.rowWords, layout.leafWords, openingAt openings offset⟩) =
          layout.decode (TreeOpening.openedLeaves Commit.hash
            ⟨path.1, layout.height, layout.rowWords, layout.leafWords, openingAt other offset⟩)
        have head : openingAt openings offset = openingAt other offset := same 0
        rw [head]
      · change next.openedMessages Commit.hash path.2 openings (offset + 1) occurrence =
          next.openedMessages Commit.hash path.2 other (offset + 1) occurrence
        rw [ih path.2 (offset + 1) fun index => by
          simpa only [Nat.add_assoc, Nat.add_comm 1 index] using same (index + 1)]
  | announce encode valid next ih => exact ih path.1 path.2 offset same
  | grind bits next ih => exact ih path.2 offset same
  | challenge move shape draw next ih => exact ih path.2 offset same

/-- Full-width restoration changes only the initial batch. -/
theorem openingAt_fullWidthOpenings (rowWords leafWords : ℕ) (openings : Openings) (index : ℕ) :
    openingAt (fullWidthOpenings rowWords leafWords openings) index =
      if index = 0 then ⟨(openingAt openings 0).queries, (openingAt openings 0).batch.fullWidth rowWords leafWords⟩
      else openingAt openings index := by
  cases openings with
  | nil =>
    cases index with
    | zero => simp only [fullWidthOpenings, openingAt, List.getElem?_nil, Option.getD_none,
        Commit.Pruned.fullWidth, List.not_mem_nil, false_imp_iff, implies_true, and_true,
        List.map_nil, ite_self, ↓reduceIte]
    | succ index => rfl
  | cons batch rest =>
    cases index with
    | zero => rfl
    | succ index => rfl

/-- Restored commitments keep every query list. -/
theorem fullWidthOpenings_queries (rowWords leafWords : ℕ) (openings : Openings) :
    (fullWidthOpenings rowWords leafWords openings).map OpeningBatch.queries = openings.map OpeningBatch.queries := by
  cases openings <;> rfl

/-- Restored commitments keep their count. -/
theorem fullWidthOpenings_length (rowWords leafWords : ℕ) (openings : Openings) :
    (fullWidthOpenings rowWords leafWords openings).length = openings.length := by
  cases openings <;> rfl

/-- Full-width restoration keeps every later opening. -/
theorem openingAt_fullWidthOpenings_succ (rowWords leafWords : ℕ) (openings : Openings) (index : ℕ) :
    openingAt (fullWidthOpenings rowWords leafWords openings) (1 + index) = openingAt openings (1 + index) := by
  rw [openingAt_fullWidthOpenings]
  simp only [show 1 + index ≠ 0 by omega, ↓reduceIte]

set_option smartUnfolding true in
/-- The full-width commitments of a restored proof authenticate exactly when the deployed ones do. -/
theorem trees_fullWidth {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (path : (StandardBcs.compile Commit.Digest (setupData params).presentation.coin).tree.ExecutionPath)
    (openings : Openings) :
    (((presentation params).trees path
        (fullWidthOpenings params.initialRowWords params.semanticRowWords openings) 0).length =
      ((setupData params).presentation.trees path openings 0).length) ∧
    ((∀ tree ∈ (presentation params).trees path
        (fullWidthOpenings params.initialRowWords params.semanticRowWords openings) 0, tree.accepts Commit.hash) ↔
      ∀ tree ∈ (setupData params).presentation.trees path openings 0, tree.accepts Commit.hash) := by
  let restored := fullWidthOpenings params.initialRowWords params.semanticRowWords openings
  let next := (outerPresentation prog params.layout p).append (whirPresentation params.schedule)
  let rest : (StandardBcs.compile Commit.Digest next.coin).tree.ExecutionPath := path.2.2
  have full : (presentation params).trees path restored 0 =
      ⟨path.2.1, (baseLayout params.schedule params.semanticRowWords).height, params.semanticRowWords,
        2 ^ params.schedule.lanes, openingAt restored 0⟩ :: next.trees rest restored 1 := rfl
  have deployed : (setupData params).presentation.trees path openings 0 =
      ⟨path.2.1, (baseLayout params.schedule params.semanticRowWords).height, params.initialRowWords,
        2 ^ params.schedule.lanes, openingAt openings 0⟩ :: next.trees rest openings 1 := rfl
  have tail : next.trees rest restored 1 = next.trees rest openings 1 :=
    trees_congr next rest restored openings 1 (openingAt_fullWidthOpenings_succ _ _ openings)
  rw [full, deployed, tail]
  simp only [List.length_cons, List.forall_mem_cons, TreeOpening.accepts, true_and, restored,
    openingAt_fullWidthOpenings, ↓reduceIte]
  rw [show params.semanticRowWords = 2 ^ params.schedule.lanes from rfl, Commit.accepts_fullWidth]

/-- An announced Merkle commitment reads the same oracle words under two layouts that decode its
initial leaves alike and agree on every later word. -/
theorem openedPath_announce_merkle {Moves : Type} [DecidableEq Moves] {Messages : Type} [DecidableEq Messages]
    {interface : OracleInterface Messages} {rest : Protocol}
    (encode : Moves → List Transcript.Event) (valid other : Moves → Prop)
    (layout relaid : LeafLayout Messages) (next : Presentation rest)
    (path : (StandardBcs.compile Commit.Digest (Presentation.announce encode valid fun _ =>
      Presentation.merkle (interface := interface) layout next).coin).tree.ExecutionPath)
    (openings restored : Openings)
    (head : relaid.decode (TreeOpening.openedLeaves Commit.hash ⟨path.2.1, relaid.height, relaid.rowWords,
        relaid.leafWords, openingAt restored 0⟩) =
      layout.decode (TreeOpening.openedLeaves Commit.hash ⟨path.2.1, layout.height, layout.rowWords,
        layout.leafWords, openingAt openings 0⟩))
    (tail : next.openedMessages Commit.hash path.2.2 restored 1 = next.openedMessages Commit.hash path.2.2 openings 1) :
    (Presentation.announce encode other fun _ =>
        Presentation.merkle (interface := interface) relaid next).openedPath Commit.hash path restored =
      (Presentation.announce encode valid fun _ =>
        Presentation.merkle (interface := interface) layout next).openedPath Commit.hash path openings := by
  have messages : (Presentation.merkle (interface := interface) relaid next).openedMessages Commit.hash path.2 restored 0 =
      (Presentation.merkle (interface := interface) layout next).openedMessages Commit.hash path.2 openings 0 := by
    funext occurrence
    rcases occurrence with occurrence | occurrence
    · exact head
    · exact congrFun tail occurrence
  unfold Presentation.openedPath
  change Presentation.originalPath _ (StandardBcs.extractedPath _ path
      ((Presentation.merkle (interface := interface) relaid next).openedMessages Commit.hash path.2 restored 0)) =
    Presentation.originalPath _ (StandardBcs.extractedPath _ path
      ((Presentation.merkle (interface := interface) layout next).openedMessages Commit.hash path.2 openings 0))
  rw [messages]

/-- The full-width oracle words of a restored proof are the deployed proof's words. -/
theorem openedPath_fullWidth {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (path : (StandardBcs.compile Commit.Digest (setupData params).presentation.coin).tree.ExecutionPath)
    (openings : Openings) :
    (presentation params).openedPath Commit.hash path
        (fullWidthOpenings params.initialRowWords params.semanticRowWords openings) =
      (setupData params).presentation.openedPath Commit.hash path openings := by
  refine openedPath_announce_merkle _ _ _ _ _ _ path _ _ ?_
    (openedMessages_congr _ _ _ openings 1 (openingAt_fullWidthOpenings_succ _ _ openings))
  simp only [openingAt_fullWidthOpenings, ↓reduceIte, TreeOpening.openedLeaves]
  rw [show params.semanticRowWords = 2 ^ params.schedule.lanes from rfl,
    show (baseLayout params.schedule (2 ^ params.schedule.lanes)).rowWords = 2 ^ params.schedule.lanes from rfl,
    show (baseLayout params.schedule (2 ^ params.schedule.lanes)).leafWords = 2 ^ params.schedule.lanes from rfl,
    Commit.expand_fullWidth]
  rfl

/-- Runtime opening checks on deployed rows agree with the compiled typed predicate on the
full-width restoration at certified parameters. -/
theorem openingAccepted_iff {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (proof : StandardBcs.FSProof PUnit Commit.Digest Openings (fun _ => (setupData params).presentation.coin)) :
    openingAccepted (setupData params) input proof ↔
      openingAccept Commit.hash params ⟨PUnit.unit, proof.2.1,
        fullWidthOpenings params.initialRowWords params.semanticRowWords proof.2.2⟩ := by
  obtain ⟨length, accepts⟩ := trees_fullWidth params proof.2.1 proof.2.2
  unfold openingAccept trees
  dsimp only
  rw [openedPath_fullWidth, fullWidthOpenings_queries, fullWidthOpenings_length, length, accepts]
  unfold openingAccepted Compose.Accepts
  dsimp only
  rw [openingClaims_eq, Pcs.acceptsCached_eq]
  simp only [setupData, ← outerOutput_eq, Compose.publicAccepted, publicAccepted]
  tauto

/-- Every production algebra, authentication, setup and grinding check on the decoded body. -/
def check {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) (bytecode : ByteArray) (input : Semantics.PublicInput)
    (body : ProofBody setup) : Bool :=
  let proof := deployed setup bytecode input body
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

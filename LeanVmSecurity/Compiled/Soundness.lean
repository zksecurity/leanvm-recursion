/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Transcript
public import LeanVmSecurity.Compiled.Count
public import LeanVmSecurity.Compiled.Acceptance
public import ArkLib.Interaction.Oracle.Security.Recursion

/-! Standard-model knowledge soundness of the typed Keccak-Merkle compilation. The exact
node and extractor-relative CI probabilities appear in the unconditional bound. Separate named
predicates express the cryptographic assumptions used to bound those probabilities. -/

set_option Elab.async false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled

open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open MixedMerkleTree.Knowledge (ExtractorMap NodeAdversary nodeFail)
open scoped ENNReal


/-- The compiled certificate retains the physical stack and every composed backward map. -/
noncomputable def certificate {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :=
  (presentation params).certificate (Compose.certificate params)

/-- The compiled executable maps pull back exactly the composed extractor. -/
def extractor {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :=
  (presentation params).extractor (Compose.extractor params)

/-- The compiled analysis certificate names the ordinary maps. -/
theorem certificate_extractor {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) : (certificate params).extractor = extractor params := by
  exact congrArg (presentation params).extractor (Compose.certificate_extractor params)

/-- The ideal execution selected by the same-coins Merkle word extractor. -/
def extractedPath {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :=
  StandardBcs.extractedPath (coin params) (A c).2.1 (messages params A X c)

/-- Closing WHIR sumcheck retains the singleton witness carrier. -/
theorem closing_witness (count : ℕ) (candidate : Whir.Table E count)
    (claim : Whir.Claim E count) (active : Bool)
    (path : (Whir.scalarRounds E count .done).tree.ExecutionPath) :
    ((Whir.closingExtractor count candidate claim active).terminalState path).Witness = PUnit := by
  induction count generalizing active with
  | zero => rfl
  | succ count ih => exact ih _ _ _ path.2.2

/-- Folding reaches a singleton suffix without inspecting its proximity predicate. -/
theorem fold_witness {vars : ℕ} (encoding : Whir.Encoding K vars)
    (nearby : (lanes : ℕ) → Whir.MaskedWord E lanes (2 ^ (vars + encoding.rate)) →
      Whir.Table E (lanes + vars) → Prop)
    (decoders : (lanes : ℕ) → Whir.ListDecoder (E := E) encoding lanes)
    {rest : Protocol}
    (finish : (word : Whir.MaskedWord E 0 (2 ^ (vars + encoding.rate))) →
      (claim : Whir.Claim E (0 + vars)) → (active : Bool) →
      RoundExtractor rest.tree (Whir.relationState (nearby 0) word [claim] active))
    (singleton : ∀ word claim active (path : rest.tree.ExecutionPath),
      ((finish word claim active).terminalState path).Witness = PUnit)
    (lanes : ℕ) (word : Whir.MaskedWord E lanes (2 ^ (vars + encoding.rate)))
    (claim : Whir.Claim E (lanes + vars)) (active : Bool)
    (path : (Whir.scalarRounds E lanes rest).tree.ExecutionPath) :
    ((Whir.foldExtractor encoding nearby decoders finish lanes word claim active).terminalState
      path).Witness = PUnit := by
  induction lanes generalizing active with
  | zero => exact singleton word claim active path
  | succ lanes ih => exact ih _ _ _ path.2.2

/-- Every encoded WHIR level ends in the singleton closing carrier. -/
theorem level_witness {n : ℕ} (schedule : Whir.Schedule K n)
    (nearby : Whir.ProximityFamily K E) (decoders : Whir.DecoderFamily (E := E) schedule)
    (word : Whir.oracleMessage E schedule) (claims : List (Whir.Claim E n)) (active : Bool)
    (path : (Whir.opening E schedule).tree.ExecutionPath) :
    ((Whir.levelExtractor (algebraMap K E) schedule nearby decoders word claims active).terminalState
      path).Witness = PUnit := by
  induction schedule generalizing nearby active with
  | last lanes tail encoding queries =>
      change ((Whir.foldExtractor encoding (nearby 0 encoding) decoders
        (Whir.lastExtractor lanes queries encoding (algebraMap K E) (nearby 0 encoding 0)
          (decoders 0)) lanes word (Whir.batch claims path.1) active).terminalState path.2).Witness = _
      apply fold_witness
      intro word claim active path
      exact closing_witness _ _ _ _ path.2.2.2
  | more lanes encoding queries rest ih =>
      change ((Whir.foldExtractor encoding (nearby 0 encoding) decoders.1
        (Whir.boundaryExtractor lanes queries encoding (algebraMap K E) (nearby 0 encoding 0)
          rest (fun level => nearby (level + 1)) (decoders.1 0) decoders.2
          (Whir.levelExtractor (algebraMap K E) rest (fun level => nearby (level + 1)) decoders.2))
        lanes word (Whir.batch claims path.1) active).terminalState path.2).Witness = _
      apply fold_witness
      intro word claim active path
      erw [RoundExtractor.terminalState.eq_3, RoundExtractor.terminalState.eq_2,
        RoundExtractor.terminalState.eq_2, RoundExtractor.terminalState.eq_2]
      exact ih _ _ _ _ _ path.2.2.2.2

/-- The composed terminal carrier is equivalent to WHIR's singleton closing carrier. -/
def originalTerminalEquiv {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (path : (Compose.protocol params).tree.ExecutionPath) :
    ((Compose.certificate params).extractor.terminalState path).Witness ≃ PUnit.{1} := by
  rw [Compose.certificate_extractor]
  exact
  let parts := Compose.executionParts params path
  let out := (Compose.outerMaps params.stack input).output parts.1
  (ListLift.appendTerminalEquiv (Compose.outerExtractor params path.1)
    (fun _ => (Whir.opening E params.schedule).tree)
    (fun outer => Compose.openingRoundExtractor params path.1 outer) path.2).trans
    ((ListLift.rebaseTerminalEquiv (target :=
      (Compose.outerExtractor params path.1).terminalState parts.1)
      (Compose.opening_ne_done params.schedule) (Compose.framedWhirExtractor params path.1 out)
      (fun q => (Compose.outerTerminalMap params path.1 parts.1).symm (q, q)) parts.2).trans
    ((ListLift.frameTerminalEquiv _
      (Whir.openingExtractor (algebraMap K E) params.schedule
        (Whir.proximityFamily (algebraMap K E) params.schedule params.security)
        (Whir.openingState (algebraMap K E) params.schedule params.security path.1
          (out.claims params.stack input)).holds params.decoders path.1
        (out.claims params.stack input) params.decoder) parts.2).trans
    ((Equiv.cast (congrArg KnowledgeState.Witness (Whir.openingExtractor_terminalState
      (algebraMap K E) params.schedule params.security params.decoders path.1 (out.claims params.stack input)
      params.decoder parts.2))).trans
    (Equiv.cast (level_witness params.schedule (Whir.proximityFamily (algebraMap K E) params.schedule params.security) params.decoders _ _ true parts.2)))))

/-- The composed terminal carrier is the singleton type by proof-only transport. -/
theorem original_terminal_witness {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : Nat} (params : Compose.Parameters prog input M p)
    (path : (Compose.protocol params).tree.ExecutionPath) :
    ((Compose.certificate params).extractor.terminalState path).Witness = PUnit.{1} := by
  rw [Compose.certificate_extractor]
  let parts := Compose.executionParts params path
  let out := (Compose.outerMaps params.stack input).output parts.1
  exact (congrArg KnowledgeState.Witness
    (ListLift.append_terminalState (Compose.outerExtractor params path.1)
      (fun _ => (Whir.opening E params.schedule).tree)
      (fun outer => Compose.openingRoundExtractor params path.1 outer) path.2)).trans
    ((ListLift.rebase_terminal_witness (target :=
      (Compose.outerExtractor params path.1).terminalState parts.1)
      (Compose.opening_ne_done params.schedule) (Compose.framedWhirExtractor params path.1 out)
      (fun q => (Compose.outerTerminalMap params path.1 parts.1).symm (q, q)) parts.2).trans
    ((ListLift.frame_terminal_witness _
      (Whir.openingExtractor (algebraMap K E) params.schedule
        (Whir.proximityFamily (algebraMap K E) params.schedule params.security)
        (Whir.openingState (algebraMap K E) params.schedule params.security path.1
          (out.claims params.stack input)).holds params.decoders path.1
        (out.claims params.stack input) params.decoder) parts.2).trans
    ((congrArg KnowledgeState.Witness (Whir.openingExtractor_terminalState
      (algebraMap K E) params.schedule params.security params.decoders path.1
      (out.claims params.stack input) params.decoder parts.2)).trans
    (level_witness params.schedule
      (Whir.proximityFamily (algebraMap K E) params.schedule params.security)
      params.decoders _ _ true parts.2))))

/-- The compiled terminal carrier is the singleton type independently of acceptance. -/
theorem terminal_witness {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p)
    (path : (presentation params).protocol.tree.ExecutionPath) :
    ((certificate params).extractor.terminalState path).Witness = PUnit.{1} := by
  rw [certificate, Presentation.certificate, Presentation.terminalState_eq]
  exact original_terminal_witness params _

/-- The composed existential terminal predicate is exactly the public verifier predicate. -/
theorem original_terminal_iff {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (path : (Compose.protocol params).tree.ExecutionPath) :
    (∃ witness, ((Compose.certificate params).extractor.terminalState path).holds witness) ↔
      Compose.Accepts params path := by
  change (∃ witness, ((Compose.committedCertificate params path.1).extractor.terminalState
    path.2).holds witness) ↔ _
  refine (ListLift.exists_append_terminal_iff (Compose.outerCertificate params path.1).extractor
    (fun _ => (Whir.opening E params.schedule).tree)
    (fun outer => (Compose.openingCertificate params path.1 outer).extractor) path.2).trans ?_
  change (∃ witness, ((Compose.openingCertificate params path.1
    (Compose.executionParts params path).1).extractor.terminalState
    (Compose.executionParts params path).2).holds witness) ↔ _
  refine (ListLift.exists_rebase_terminal_iff (Compose.opening_ne_done params.schedule)
    (Compose.framedWhir params path.1
      ((Compose.outerReduction params.stack input).output (Compose.executionParts params path).1)).extractor
    (fun q => (Compose.outerTerminalEquiv params path.1 (Compose.executionParts params path).1).symm (q, q))
    (Compose.executionParts params path).2).trans ?_
  refine (ListLift.exists_frame_terminal_iff _ _ (Compose.executionParts params path).2).trans ?_
  change (_ ∧ ∃ witness, ((Whir.openingExtractor (algebraMap K E) params.schedule
    (Whir.proximityFamily (algebraMap K E) params.schedule params.security)
    (Whir.openingState (algebraMap K E) params.schedule params.security path.1 _).holds
    params.decoders path.1 _ params.decoder).terminalState (Compose.executionParts params path).2).holds witness) ↔ _
  refine and_congr Iff.rfl ?_
  rw [Whir.openingExtractor_terminalState]
  refine (Whir.level_terminal_iff (algebraMap K E) params.schedule params.security params.decoders _ _ true _).trans ?_
  exact ⟨And.right, fun accepted => ⟨rfl, accepted⟩⟩

/-- Every terminal carrier is inhabited independently of whether the proof verifies. -/
theorem terminal_nonempty {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (path : (presentation params).protocol.tree.ExecutionPath) :
    Nonempty (((certificate params).extractor.terminalState path).Witness) := by
  rw [certificate, Presentation.certificate, Presentation.terminalState_eq]
  exact ⟨(originalTerminalEquiv params _).symm PUnit.unit⟩

/-- Every compiled terminal carrier is a singleton independently of acceptance. -/
theorem terminal_subsingleton {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (path : (presentation params).protocol.tree.ExecutionPath) :
    Subsingleton (((certificate params).extractor.terminalState path).Witness) := by
  rw [certificate, Presentation.certificate, Presentation.terminalState_eq]
  exact (originalTerminalEquiv params _).injective.subsingleton

/-- Terminal truth checks the public equations and WHIR acceptance, independently of the
terminal inhabitant; WHIR's closing carrier is a singleton. -/
theorem terminal_holds_iff {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (path : (presentation params).protocol.tree.ExecutionPath)
    (witness : ((certificate params).extractor.terminalState path).Witness) :
    ((certificate params).extractor.terminalState path).holds witness ↔
      Compose.Accepts params ((presentation params).originalPath path) := by
  let equal := (presentation params).terminalState_eq (Compose.certificate params).extractor path
  have law : ∀ (a b : KnowledgeState) (equal : a = b) (w : a.Witness),
      a.holds w ↔ b.holds (equal ▸ w) := by
    intro a b equal w
    subst b
    rfl
  refine (law _ _ equal witness).trans (Iff.trans ?_ (original_terminal_iff params _))
  constructor
  · exact fun known => ⟨_, known⟩
  · rintro ⟨other, known⟩
    have same := (originalTerminalEquiv params _).injective
      (Subsingleton.elim (originalTerminalEquiv params _ other)
        (originalTerminalEquiv params _ (equal ▸ witness)))
    exact same ▸ known

/-- Construct the singleton terminal inhabitant on a supplied compiled path. -/
def terminalForPath {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (path : (presentation params).protocol.tree.ExecutionPath) :
    ((certificate params).extractor.terminalState path).Witness :=
  cast (terminal_witness params path).symm PUnit.unit

/-- Construct the singleton terminal inhabitant independently of its knowledge predicate. -/
def terminalWitness {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    ((certificate params).extractor.terminalState (extractedPath params A X c)).Witness :=
  terminalForPath params (extractedPath params A X c)

/-- Without Merkle disagreement, the openings give exactly the extracted word's answers at
all WHIR queried columns, so its parsed composed execution accepts. -/
theorem acceptance_transfer {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins)
    (accepted : openingAccept Commit.hash params (A c)) (agreement : ¬ Disagree params A X c) :
    Compose.Accepts params ((presentation params).originalPath (extractedPath params A X c)) := by
  exact authenticated_acceptance params A X c accepted agreement

/-- The non-interactive verifier checks the statement-seeded duplex table and the authenticated
opening-based verifier predicate. -/
def verify {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray) (proof : Proof params) : Prop :=
  StandardBcs.verify (fun _ => coin params) (challengeTable params bytecode) (accept Commit.hash params bytecode) proof

/-- A verified transcript seeds the sponge with the unique canonical bytes of its semantic program. -/
theorem verify_program {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray) (proof : Proof params)
    (verified : verify params bytecode proof) : Commit.decodeProgram bytecode = some prog :=
  accept_program Commit.hash params bytecode proof verified.2

/-- The acceptance-transfer hypothesis required by StandardBcs, with its supplied terminal witness. -/
theorem transfer {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (bytecode : ByteArray) {Coins : Type}
    (A : Coins → Proof params) (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins)
    (accepted : verify params bytecode (A c)) (agreement : ¬ Disagree params A X c) :
    ((certificate params).extractor.terminalState (extractedPath params A X c)).holds
      (terminalWitness params A X c) := by
  exact (terminal_holds_iff params _ _).mpr
    (acceptance_transfer params A X c accepted.2.1 agreement)

/-- The executable rank count includes grouped bus fingerprints, OOD vectors and column-query vectors as one move each. -/
def count {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) : ℕ :=
  outerRankCount prog params.layout p + whirRankCount params.schedule

/-- Executable ranks enumerate exactly the authored analytical error rows. -/
theorem count_eq_errorTable_length {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :
    count params = (Compose.errorTable prog params.layout p params.schedule params.security Compose.openingClaimBound).length := by
  rw [count, outerRankCount_eq _ _ _ (Compose.initialListBound params.schedule params.security),
    whirRankCount_eq params.schedule params.security Compose.openingClaimBound 0,
    Compose.errorTable, List.length_append]

/-- Every normalized compiled path has at most the authored number of challenge moves. -/
theorem challenge_bound {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :
    StandardBcs.ChallengeBound (Com := Commit.Digest) (fun _ : PUnit => coin params) (count params) := by
  intro statement path
  rw [count_eq_errorTable_length]
  exact (Presentation.Counted.keys (presentation params) (presentation_counted params) path).le

/-- Reuse the fixed physical/proximity setup at any public input. -/
def paramsFor {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : Semantics.PublicInput) :
    Compose.Parameters prog publicInput M p where
  layout := params.layout
  stack := params.stack
  schedule := params.schedule
  placed := params.placed
  placed_le := params.placed_le
  johnson := params.johnson
  valid := params.valid
  initialRate_le := params.initialRate_le
  decoder := params.decoder
  correct := params.correct
  decoders := params.decoders
  familyCorrect := params.familyCorrect

/-- The wire body has a fixed shape while the statement and public input vary. -/
abbrev ProofBody {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :=
  (StandardBcs.compile Commit.Digest (coin params)).tree.ExecutionPath × Openings

/-- Retain the chosen statement in the StandardBcs statement family. -/
def toProof {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (pair : S × ProofBody params) :
    StandardBcs.FSProof S Commit.Digest Openings (fun _ => coin params) :=
  ⟨pair.1, pair.2⟩

/-- The StandardBCS wrapper retains the selected statement verbatim. -/
@[simp] theorem toProof_statement {S : Type} {prog : Semantics.Program}
    {input : Semantics.PublicInput} {M p : ℕ} (params : Compose.Parameters prog input M p)
    (pair : S × ProofBody params) : (toProof params pair).1 = pair.1 := rfl

/-- Forget only the statement when invoking the fixed-shape Merkle extractor. -/
def wireProof {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (pair : S × ProofBody params) : Proof params :=
  ⟨PUnit.unit, pair.2⟩

/-- Each statement seeds the duplex with its own public input. -/
def statementTable {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput)
    (bytecode : ByteArray) : StateRestoration.Table S PUnit
      (fun _ => StandardBcs.compiledCoin Commit.Digest (coin params)) :=
  fun key => challengeTable (paramsFor params (publicInput key.1)) bytecode ⟨PUnit.unit, key.2⟩

/-- Authenticated opening and grinding checks at the adversary's chosen public input. -/
def statementAccept {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput)
    (bytecode : ByteArray)
    (proof : StandardBcs.FSProof S Commit.Digest Openings (fun _ => coin params)) : Prop :=
  accept Commit.hash (paramsFor params (publicInput proof.1)) bytecode ⟨PUnit.unit, proof.2⟩

/-- Statement-family verification agrees with the original verifier at the selected input. -/
theorem statement_verify_iff {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : ℕ} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray) (pair : S × ProofBody params) :
    StandardBcs.verify (fun _ : S => coin params) (statementTable params publicInput bytecode)
      (statementAccept params publicInput bytecode) (toProof params pair) ↔
      verify (paramsFor params (publicInput pair.1)) bytecode (wireProof params pair) := by
  rfl

/-- Exact rank-local CI for an adversary choosing both a statement and its wire proof. -/
noncomputable def ciRel {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput)
    (bytecode : ByteArray) {Coins : Type} [SampleableType Coins]
    (A : Coins → S × ProofBody params) (X : ExtractorMap Coins (List K) Commit.Digest)
    (rank : ℕ) : ℝ≥0∞ :=
  StandardBcs.ciRel (fun _ : S => coin params)
    (fun s => Compose.inputState (paramsFor params (publicInput s)))
    (fun s => certificate (paramsFor params (publicInput s))) (fun c => toProof params (A c))
    (messages params (fun c => wireProof params (A c)) X)
    (statementTable params publicInput bytecode) rank

/-- The framed WHIR suffix has the same singleton terminal carrier. -/
theorem framed_terminal_witness {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : Nat} (params : Compose.Parameters prog input M p)
    (word : Whir.oracleMessage K params.schedule) (out : Compose.OuterOutput p)
    (path : (Whir.opening E params.schedule).tree.ExecutionPath) :
    ((Compose.framedWhirExtractor params word out).terminalState path).Witness = PUnit.{1} :=
  (ListLift.frame_terminal_witness _
    (Whir.openingExtractor (algebraMap K E) params.schedule
      (Whir.proximityFamily (algebraMap K E) params.schedule params.security)
      (Whir.openingState (algebraMap K E) params.schedule params.security word
        (out.claims params.stack input)).holds params.decoders word
      (out.claims params.stack input) params.decoder) path).trans
    ((congrArg KnowledgeState.Witness (Whir.openingExtractor_terminalState
      (algebraMap K E) params.schedule params.security params.decoders word
      (out.claims params.stack input) params.decoder path)).trans
      (level_witness params.schedule
        (Whir.proximityFamily (algebraMap K E) params.schedule params.security)
        params.decoders _ _ true path))

/-- Keep the recovered carrier opaque so compilation computes it before applying its consumer. -/
@[noinline, nospecialize] def extractOriginalWith {Result : Type}
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p)
    (path : (Compose.protocol params).tree.ExecutionPath) (finish : Whir.Table K M → Result) : Result :=
  let parts := Compose.executionParts params path
  let out := (Compose.outerMaps params.stack input).output parts.1
  finish ((Compose.framedWhirExtractor params path.1 out).extractWitness parts.2
    (cast (framed_terminal_witness params path.1 out parts.2).symm PUnit.unit))

/-- Return the fixed initial root selection without evaluating discarded suffix witnesses. -/
@[noinline, nospecialize] def extractOriginalPrepared {Result : Type}
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p)
    (path : (Compose.protocol params).tree.ExecutionPath) (finish : Whir.Table K M → Result) : Result :=
  let parts := Compose.executionParts params path
  let out := (Compose.outerMaps params.stack input).output parts.1
  Pcs.selectInitialPreparedWith (algebraMap K E) params.schedule params.decoder path.1
    (out.claims params.stack input) finish

/-- Eliminating the ignored suffix preserves the exact compiled extractor on every path. -/
@[csimp] theorem extractOriginalWith_code : @extractOriginalWith = @extractOriginalPrepared := by
  funext Result prog input M p params path finish
  simp only [extractOriginalWith, extractOriginalPrepared, Compose.framedWhirExtractor,
    ListLift.frame_extractWitness, Pcs.openingExtractor_extractWitness,
    Pcs.selectInitialPreparedWith_eq]

/-- Extract the original-path witness after cancelling inverse outer carrier transports. -/
def extractOriginal {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p)
    (path : (Compose.protocol params).tree.ExecutionPath) : Whir.Table K M :=
  extractOriginalWith params path id

/-- Outer backward maps cancel the carrier injection on every supplied terminal witness. -/
theorem extractOriginal_eq {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p)
    (path : (Compose.protocol params).tree.ExecutionPath)
    (witness : ((Compose.extractor params).terminalState path).Witness) :
    (Compose.extractor params).extractWitness path witness = extractOriginal params path := by
  rcases path with ⟨word, full⟩
  let parts := Compose.splitPath (Compose.outerProtocol prog params.layout p)
    (Whir.opening E params.schedule) full
  let out := (Compose.outerMaps params.stack input).output parts.1
  have : Subsingleton ((Compose.framedWhirExtractor params word out).terminalState parts.2).Witness := by
    rw [framed_terminal_witness]
    infer_instance
  change ((Compose.outerExtractor params word).append
    (fun _ => (Whir.opening E params.schedule).tree)
    (Compose.openingRoundExtractor params word)).extractWitness full witness = _
  rw [ListLift.append_extractWitness]
  simp only [Compose.openingRoundExtractor, ListLift.rebase_extractWitness,
    Compose.outerExtractor_extractWitness, Equiv.apply_symm_apply]
  exact congrArg ((Compose.framedWhirExtractor params word out).extractWitness parts.2)
    (Subsingleton.elim _ _)

/-- Extract from shared messages and construct the terminal singleton on that same path. -/
def extractMessages {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (proofPath : (StandardBcs.compile Commit.Digest (coin params)).tree.ExecutionPath)
    (msgs : StandardBcs.ExtractedMessages (coin params) proofPath) : Whir.Table K M :=
  let path := StandardBcs.extractedPath (coin params) proofPath msgs
  (extractor params).extractWitness path
    (cast (congrArg (fun ext => (ext.terminalState path).Witness)
      (certificate_extractor params)) (terminalForPath params path))

/-- Compute the same compiled witness without replaying candidate-indexed outer maps. -/
def extractMessagesFast {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p)
    (proofPath : (StandardBcs.compile Commit.Digest (coin params)).tree.ExecutionPath)
    (msgs : StandardBcs.ExtractedMessages (coin params) proofPath) : Whir.Table K M :=
  extractOriginal params ((presentation params).originalPath
    (StandardBcs.extractedPath (coin params) proofPath msgs))

/-- Apply a consumer once to the exact compiled witness while retaining an opaque result type. -/
@[noinline, nospecialize] def extractMessagesWith {Result : Type}
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p)
    (proofPath : (StandardBcs.compile Commit.Digest (coin params)).tree.ExecutionPath)
    (msgs : StandardBcs.ExtractedMessages (coin params) proofPath)
    (finish : Whir.Table K M → Result) : Result :=
  extractOriginalWith params ((presentation params).originalPath
    (StandardBcs.extractedPath (coin params) proofPath msgs)) finish

/-- Cancelling inverse retained transports preserves the compiled theorem's exact extractor. -/
@[csimp] theorem extractMessages_code : @extractMessages = @extractMessagesFast := by
  funext prog input M p params proofPath msgs
  exact ((presentation params).extractWitness_eq (Compose.extractor params) _ _).trans
    (extractOriginal_eq params _ _)

/-- The composite extractor retains the same physical stack for statement-varying adversaries. -/
@[macro_inline] def compositeExtractor {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput)
    {Coins : Type} (A : Coins → S × ProofBody params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) : Whir.Table K M :=
  extractMessages (paramsFor params (publicInput (A c).1)) (A c).2.1
    (messages params (fun c => wireProof params (A c)) X c)

/-- Transporting a terminal witness along extractor equality preserves its extracted value. -/
theorem extractWitness_cast {tree : Interaction.Oracle.TypeTree} {state : KnowledgeState}
    (first second : RoundExtractor tree state) (equal : first = second)
    (path : tree.ExecutionPath) (witness : (first.terminalState path).Witness) :
    second.extractWitness path
      (cast (congrArg (fun ext => (ext.terminalState path).Witness) equal) witness) =
        first.extractWitness path witness := by
  subst second
  rfl

/-- The shared-path executable is the StandardBCS composite extractor of the analysis certificate. -/
theorem compositeExtractor_eq {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : ℕ} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) {Coins : Type} (A : Coins → S × ProofBody params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    compositeExtractor params publicInput A X c =
      StandardBcs.compositeExtractor (fun _ : S => coin params)
        (fun s => Compose.inputState (paramsFor params (publicInput s)))
        (fun s => (certificate (paramsFor params (publicInput s))).extractor)
        (fun c => toProof params (A c)) (messages params (fun c => wireProof params (A c)) X)
        (fun c => terminalWitness (paramsFor params (publicInput (A c).1))
          (fun c => wireProof params (A c)) X c) c :=
  extractWitness_cast _ _ (certificate_extractor (paramsFor params (publicInput (A c).1))) _ _

/-- Unconditional statement-uniform knowledge bound, with every exact error evaluated at the
same adversary choosing the statement and proof and with a fixed setup shape. -/
theorem knowledgeSoundness {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : ℕ} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray) {Coins : Type}
    [SampleableType Coins] (A : Coins → S × ProofBody params)
    (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify (paramsFor params (publicInput (A c).1)) bytecode (wireProof params (A c)) ∧
        ¬ (Compose.inputState (paramsFor params (publicInput (A c).1))).holds
          (compositeExtractor params publicInput A X c)] ≤
      merkleError params (fun c => wireProof params (A c)) X +
        ∑ rank ∈ Finset.range (count params), ciRel params publicInput bytecode A X rank := by
  simpa only [compositeExtractor_eq, statement_verify_iff, toProof_statement, ciRel] using (StandardBcs.knowledgeSoundness (fun _ : S => coin params)
    (fun s => Compose.inputState (paramsFor params (publicInput s)))
    (fun s => certificate (paramsFor params (publicInput s))) (fun c => toProof params (A c))
    (messages params (fun c => wireProof params (A c)) X)
    (statementTable params publicInput bytecode) (statementAccept params publicInput bytecode)
    (fun c => terminalWitness (paramsFor params (publicInput (A c).1))
      (fun c => wireProof params (A c)) X c)
    (Disagree params (fun c => wireProof params (A c)) X)
    (fun c accepted agreement => transfer (paramsFor params (publicInput (A c).1)) bytecode
      (fun c => wireProof params (A c)) X c accepted agreement)
    (count params) (fun _ path => challenge_bound params PUnit.unit path)).trans
      (add_le_add (disagreement_bound params (fun c => wireProof params (A c)) X) le_rfl)

/-- The bound is small for efficient adversaries; the formal statement does not restrict which adversaries count as efficient. -/
def KeccakNodeExtractable {Coins : Type} [SampleableType Coins]
    (X : ExtractorMap Coins (List K) Commit.Digest)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞) : Prop :=
  ∀ v B, nodeFail Commit.answer B (X v B) ≤ ε B

/-- Compiled CI is uniform over adversaries choosing their statement and proof. -/
def LeanVmCIRel {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput)
    (bytecode : ByteArray) {Coins : Type} [SampleableType Coins]
    (X : ExtractorMap Coins (List K) Commit.Digest)
    (εr : (Coins → S × ProofBody params) → ℕ → ℝ≥0∞) : Prop :=
  ∀ A rank, rank < count params → ciRel params publicInput bytecode A X rank ≤ εr A rank

/-- The named assumptions bound the exact statement-uniform node and CI errors. -/
theorem knowledgeSoundness_of_assumptions {S : Type} {prog : Semantics.Program}
    {input : Semantics.PublicInput} {M p : ℕ} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray) {Coins : Type}
    [SampleableType Coins] (A : Coins → S × ProofBody params)
    (X : ExtractorMap Coins (List K) Commit.Digest)
    (ε : NodeAdversary Coins (List K) Commit.Digest → ℝ≥0∞)
    (εr : (Coins → S × ProofBody params) → ℕ → ℝ≥0∞)
    (nodes : KeccakNodeExtractable X ε) (ci : LeanVmCIRel params publicInput bytecode X εr) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify (paramsFor params (publicInput (A c).1)) bytecode (wireProof params (A c)) ∧
        ¬ (Compose.inputState (paramsFor params (publicInput (A c).1))).holds
          (compositeExtractor params publicInput A X c)] ≤
      (∑ position ∈ merklePositions params.schedule params.semanticRowWords,
        ε (nodeAdversary params (fun c => wireProof params (A c)) X position)) +
        ∑ rank ∈ Finset.range (count params), εr A rank := by
  refine (knowledgeSoundness params publicInput bytecode A X).trans (add_le_add ?_ ?_)
  · exact Finset.sum_le_sum fun position _ => nodes _ _
  · exact Finset.sum_le_sum fun rank member => ci A rank (Finset.mem_range.mp member)

/-- Valid extracted stack knowledge represents an execution at the chosen statement's input. -/
theorem extracted_execution {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : ℕ} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) (wellFormed : WellFormedBytecode prog)
    {Coins : Type} (A : Coins → S × ProofBody params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins)
    (known : (Compose.inputState (paramsFor params (publicInput (A c).1))).holds
      (compositeExtractor params publicInput A X c)) :
    let assignment := (params.stack.interpret (compositeExtractor params publicInput A X c)).execution
    ∃ result : RecoveredExecution assignment,
      recoverExecution assignment = some result ∧ result.Correct (publicInput (A c).1) := by
  exact recoverExecution_complete wellFormed (Compose.stackValid_satisfiedBy params.stack _ _
    ((Compose.inputState_iff (paramsFor params (publicInput (A c).1)) _).mp known))

/-- Accepted statements without represented executions have the same statement-uniform bound. -/
theorem executionSoundness {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : ℕ} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray)
    (wellFormed : WellFormedBytecode prog) {Coins : Type} [SampleableType Coins]
    (A : Coins → S × ProofBody params) (X : ExtractorMap Coins (List K) Commit.Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      verify (paramsFor params (publicInput (A c).1)) bytecode (wireProof params (A c)) ∧
        ¬ (let assignment := (params.stack.interpret
              (compositeExtractor params publicInput A X c)).execution
           ∃ result : RecoveredExecution assignment,
             recoverExecution assignment = some result ∧ result.Correct (publicInput (A c).1))] ≤
      merkleError params (fun c => wireProof params (A c)) X +
        ∑ rank ∈ Finset.range (count params), ciRel params publicInput bytecode A X rank := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (knowledgeSoundness params publicInput bytecode A X)
  intro c bad
  exact ⟨bad.1, fun known => bad.2 (extracted_execution params publicInput wellFormed A X c known)⟩

/-- The base recursive relation checks the chosen statement's stack and declares no children. -/
def argument {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput)
    (bytecode : ByteArray) : Recursion.RecursiveRelation S (ProofBody params) (Whir.Table K M) where
  verify statement body := verify (paramsFor params (publicInput statement)) bytecode ⟨PUnit.unit, body⟩
  localCheck statement := (Compose.inputState (paramsFor params (publicInput statement))).holds
  children _ := []

/-- With no declared children, the relation is exactly the statement's stack predicate. -/
theorem argument_knowledge_iff {S : Type} {prog : Semantics.Program}
    {input : Semantics.PublicInput} {M p : ℕ} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray) (statement : S)
    (witness : Whir.Table K M) :
    ((argument params publicInput bytecode).knowledgeState statement).holds witness ↔
      (Compose.inputState (paramsFor params (publicInput statement))).holds witness := by
  change (_ ∧ ∀ child ∈ ([] : List (S × ProofBody params)),
    (argument params publicInput bytecode).verify child.1 child.2) ↔ _
  simp only [List.not_mem_nil, false_implies, implies_true, and_true]
  rfl

/-- The certificate expressed on the recursive relation at the chosen statement's input. -/
noncomputable def recursionCertificate {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : ℕ} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray) (statement : S) :=
  (certificate (paramsFor params (publicInput statement))).changeInputState
    ((argument params publicInput bytecode).knowledgeState statement)
    (Equiv.refl _) (argument_knowledge_iff params publicInput bytecode statement)

/-- Transport the same terminal witness across the statement's recursive input-state identification. -/
def recursionTerminalWitness {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : ℕ} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray) {Coins : Type}
    (A : Coins → S × ProofBody params) (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    ((recursionCertificate params publicInput bytecode (A c).1).extractor.terminalState
      (extractedPath params (fun c => wireProof params (A c)) X c)).Witness := by
  unfold recursionCertificate
  dsimp only [KnowledgeCertificate.changeInputState]
  rw [certificate_extractor]
  exact ((extractor (paramsFor params (publicInput (A c).1))).terminalWitnessEquiv
    ((argument params publicInput bytecode).knowledgeState (A c).1) (Equiv.refl _)
      (extractedPath params (fun c => wireProof params (A c)) X c)).symm
        (cast (congrArg (fun ext => (ext.terminalState
          (extractedPath params (fun c => wireProof params (A c)) X c)).Witness)
          (certificate_extractor (paramsFor params (publicInput (A c).1))))
          (terminalWitness (paramsFor params (publicInput (A c).1))
          (fun c => wireProof params (A c)) X c))

/-- Recursive input-state transport preserves the unique compiled terminal inhabitant. -/
theorem recursionTerminalWitness_eq {S : Type} {prog : Semantics.Program}
    {input : Semantics.PublicInput} {M p : ℕ} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray) {Coins : Type}
    (A : Coins → S × ProofBody params) (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    (certificate (paramsFor params (publicInput (A c).1))).extractor.terminalWitnessEquiv
      ((argument params publicInput bytecode).knowledgeState (A c).1) (Equiv.refl _)
      (extractedPath params (fun c => wireProof params (A c)) X c)
      (recursionTerminalWitness params publicInput bytecode A X c) =
        terminalWitness (paramsFor params (publicInput (A c).1))
          (fun c => wireProof params (A c)) X c := by
  let := terminal_subsingleton (paramsFor params (publicInput (A c).1))
    (extractedPath params (fun c => wireProof params (A c)) X c)
  exact Subsingleton.elim _ _

/-- Uniform ordinary extraction for the compiled relation with no declared children. -/
@[macro_inline] def recursionExtractors {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput)
    (X : {Coins : Type} → ExtractorMap Coins (List K) Commit.Digest) :
    Recursion.ExtractorFamily S (ProofBody params) (Whir.Table K M) :=
  fun A c => compositeExtractor params publicInput A X c

/-- Uniform compiled extraction supplies a bound at every statement/proof adversary and coin
carrier. Its error is disagreement probability plus the statement-uniform rank-local CI sum. -/
noncomputable def knowledgeBound {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput)
    (bytecode : ByteArray)
    (X : {Coins : Type} → ExtractorMap Coins (List K) Commit.Digest) :
    Recursion.KnowledgeBound (argument params publicInput bytecode)
      (recursionExtractors params publicInput X) :=
  Recursion.KnowledgeBound.of_standardBcs (argument params publicInput bytecode)
    (fun _ : S => coin params) (recursionExtractors params publicInput X)
    (recursionCertificate params publicInput bytecode)
    (statementTable params publicInput bytecode) (statementAccept params publicInput bytecode)
    (toProof params) (fun _ => rfl) (fun _ => Iff.rfl)
    (fun A c => messages params (fun c => wireProof params (A c)) X c)
    (fun A c => recursionTerminalWitness params publicInput bytecode A X c)
    (by
      intro Coins _ A
      funext c
      rw [recursionExtractors, compositeExtractor_eq]
      change (certificate (paramsFor params (publicInput (A c).1))).extractor.extractWitness
        (extractedPath params (fun c => wireProof params (A c)) X c)
        (terminalWitness (paramsFor params (publicInput (A c).1))
          (fun c => wireProof params (A c)) X c) = _
      exact ((RoundExtractor.extractWitness_changeInputState
        (certificate (paramsFor params (publicInput (A c).1))).extractor
        ((argument params publicInput bytecode).knowledgeState (A c).1) (Equiv.refl _)
        (extractedPath params (fun c => wireProof params (A c)) X c)
        (recursionTerminalWitness params publicInput bytecode A X c)).trans
        (congrArg ((certificate (paramsFor params (publicInput (A c).1))).extractor.extractWitness
          (extractedPath params (fun c => wireProof params (A c)) X c))
          (recursionTerminalWitness_eq params publicInput bytecode A X c))).symm)
    (fun A c => Disagree params (fun c => wireProof params (A c)) X c)
    (by
      intro Coins _ A c accepted agreement
      apply ((certificate (paramsFor params (publicInput (A c).1))).extractor.terminalKnowledge_changeInputState
        ((argument params publicInput bytecode).knowledgeState (A c).1) (Equiv.refl _)
        (argument_knowledge_iff params publicInput bytecode (A c).1) _ _).mpr
      exact (recursionTerminalWitness_eq params publicInput bytecode A X c).symm ▸
        transfer (paramsFor params (publicInput (A c).1)) bytecode
            (fun c => wireProof params (A c)) X c accepted agreement)
    (count params) (fun _ path => challenge_bound params PUnit.unit path)

end LeanVmSecurity.Compiled

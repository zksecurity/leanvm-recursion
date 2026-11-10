/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.ClaimCount
public import LeanVmSecurity.Compose.Accounting
public import LeanVmSecurity.Pcs.Parameters
public import LeanVmSecurity.Pcs.Extraction
public import LeanVmSecurity.Arithmetization.Recovery

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option autoImplicit false

/-! One-level ideal-oracle knowledge extraction. The first message fixes the received RS word and its proximity list. Every outer challenge pays the initial-list union bound. The actual WHIR certificate supplies the terminal witness and its own level-local list-lifting errors. -/

@[expose] public section

namespace LeanVmSecurity.Compose

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp

attribute [local irreducible] outerReduction


/-- The prefix-fixed initial list, read from exactly the decoder used by WHIR. -/
def candidates : {vars : ℕ} → (schedule : Whir.Schedule K vars) → Whir.InitialDecoder schedule →
    Whir.oracleMessage K schedule → Finset (Whir.Table K vars)
  | _, .last _ _ _ _, decoder, word => (decoder.decode word).toFinset
  | _, .more _ _ _ _, decoder, word => (decoder.decode word).toFinset

/-- The initial inverse-rate exponent announced before commitment. -/
def initialRate : {vars : ℕ} → Whir.Schedule K vars → ℕ
  | _, .last _ _ encoding _ => encoding.rate
  | _, .more _ encoding _ _ => encoding.rate

/-- Decoder correctness bounds the finite candidate set by the exact real Johnson expression. -/
theorem candidates_card_le {vars : ℕ} (schedule : Whir.Schedule K vars)
    (security : Whir.SecurityParameters schedule) (decoder : Whir.InitialDecoder schedule)
    (correct : Whir.InitialDecoder.Correct decoder security) (word : Whir.oracleMessage K schedule) :
    ((candidates schedule decoder word).card : ℝ) ≤ initialListBound schedule security := by
  cases schedule with
  | last lanes tail encoding queries =>
      have card_le : (((decoder.decode word).toFinset).card : ℝ) ≤
          ((decoder.decode word).length : ℝ) := by
        exact_mod_cast List.toFinset_card_le (decoder.decode word)
      exact card_le.trans (correct.length_le word)
  | more lanes encoding queries rest =>
      have card_le : (((decoder.decode word).toFinset).card : ℝ) ≤
          ((decoder.decode word).length : ℝ) := by
        exact_mod_cast List.toFinset_card_le (decoder.decode word)
      exact card_le.trans (correct.length_le word)

/-- Decoder coverage identifies proximity without assuming a unique committed polynomial. -/
theorem candidates_mem_iff {vars : ℕ} (schedule : Whir.Schedule K vars)
    (security : Whir.SecurityParameters schedule) (decoder : Whir.InitialDecoder schedule)
    (correct : Whir.InitialDecoder.Correct decoder security) (word : Whir.oracleMessage K schedule)
    (claims : List (Whir.Claim E vars)) (q : Whir.Table K vars) :
    (Whir.openingState (algebraMap K E) schedule security word claims).holds q ↔
      q ∈ candidates schedule decoder word ∧
        ∀ claim ∈ claims, claim.Holds (fun u => ofK (q u)) := by
  cases schedule with
  | last lanes tail encoding queries =>
      exact and_congr ((correct.mem_iff word q).symm.trans List.mem_toFinset.symm) Iff.rfl
  | more lanes encoding queries rest =>
      exact and_congr ((correct.mem_iff word q).symm.trans List.mem_toFinset.symm) Iff.rfl

/-- The initial Johnson bound is nonnegative for valid encoded schedules. -/
theorem initialListBound_nonneg {vars : ℕ} (schedule : Whir.Schedule K vars)
    (security : Whir.SecurityParameters schedule) (valid : schedule.Valid (algebraMap K E) security) :
    0 ≤ initialListBound schedule security := by
  cases schedule with
  | last lanes tail encoding queries => exact (Whir.listBound_pos valid.2.1).le
  | more lanes encoding queries rest => exact (Whir.listBound_pos valid.2.1).le

/-- A genuinely fresh full-stack point separates an arbitrary list at the exact pair-union cost. The answer may be chosen after the point, so no distinguished reference candidate is available. -/
theorem fullStack_pairCollision_le (vars : ℕ) (list : Finset (Whir.Table K vars)) :
    Pr{let point ← ($ᵗ (Fin vars → E))}[
      ListLift.PairCollision list (fun q point => Whir.mle (fun u => ofK (q u)) point) point] ≤
      ((Nat.choose list.card 2 * vars : ℕ) : ENNReal) / Fintype.card E := by
  change Pr{let point ← ($ᵗ (Fin vars → E))}[
    ∃ f ∈ list, ∃ g ∈ list, f ≠ g ∧
      Whir.mle (fun u => ofK (f u)) point = Whir.mle (fun u => ofK (g u)) point] ≤ _
  have bound := Whir.prob_pair_collision_le ($ᵗ (Fin vars → E)) list
    (fun q point => Whir.mle (fun u => ofK (q u)) point)
    ((vars : ENNReal) / Fintype.card E) (fun f _ g _ different =>
      Whir.prob_mle_collision_le _ _ (fun equal => different
        (funext fun u => ofK_injective (congrFun equal u))))
  simpa only [Nat.cast_mul, mul_div_assoc] using bound

/-- The outer protocol starts with the bus fingerprint draw. -/
theorem outer_ne_done (prog : Program) (layout : Layout) (packs : ℕ) :
    (outerProtocol prog layout packs).tree ≠ .done := by
  intro equal
  cases equal

/-- WHIR starts with the one batching draw of the outer claim pool. -/
theorem opening_ne_done {vars : ℕ} (schedule : Whir.Schedule K vars) :
    (Whir.opening E schedule).tree ≠ .done := by
  cases schedule <;> intro equal <;> cases equal

/-- Parameters for one fixed public setup; rate/layout cap checks precede the commitment. Structural stack integration and decoder correctness are explicit premises. -/
structure Parameters (prog : Program) (input : PublicInput) (vars packs : ℕ) where
  /-- Announced and checked memory/row layout. -/
  layout : Layout
  /-- Physical stack and Keccak layout, including selector correctness. -/
  stack : StackLayout prog layout vars packs
  /-- The nonempty encoded-level schedule followed by plaintext closing rounds. -/
  schedule : Whir.Schedule K vars
  /-- Number of live base-field words placed in the initial stacked table. -/
  placed : ℕ
  /-- Every live word fits in the indexed stack dimension. -/
  placed_le : placed ≤ 2 ^ vars
  /-- Integer Johnson choices, one per level. -/
  johnson : Pcs.JohnsonParameters schedule
  /-- Encoding contracts and positive folding dimensions for the actual field embedding. -/
  valid : schedule.Valid (algebraMap K E) (Pcs.johnsonSecurity schedule johnson)
  /-- The setup's initial inverse-rate exponent is at most four; positivity is included in `valid`. -/
  initialRate_le : initialRate schedule ≤ 4
  /-- The named initial decoder. Its complexity is not bounded by this interface. -/
  decoder : Whir.InitialDecoder schedule
  /-- Exact initial list coverage, no duplicates, and the real list bound. -/
  correct : Whir.InitialDecoder.Correct decoder (Pcs.johnsonSecurity schedule johnson)
  /-- Extension-field decoders at every encoded level and intermediate row count. -/
  decoders : Whir.DecoderFamily (E := E) schedule
  /-- Exact coverage and list bounds for every suffix decoder. -/
  familyCorrect : Whir.DecoderFamily.Correct (algebraMap K E) schedule decoders
    (Pcs.johnsonSecurity schedule johnson)

/-- Analytical security computed from the operational integer parameters. -/
noncomputable def Parameters.security {prog : Program} {input : PublicInput} {vars packs : ℕ}
    (params : Parameters prog input vars packs) : Whir.SecurityParameters params.schedule :=
  Pcs.johnsonSecurity params.schedule params.johnson

/-- The initial interleaved leaf transmits only rows intersecting the live stack prefix. -/
def Parameters.initialRowWords {prog : Program} {input : PublicInput} {vars packs : ℕ}
    (params : Parameters prog input vars packs) : ℕ :=
  (params.placed + 2 ^ (vars - params.schedule.lanes) - 1) /
    2 ^ (vars - params.schedule.lanes)

/-- Semantic child proofs authenticate every limb, including the wire's omitted prefix. -/
def Parameters.semanticRowWords {prog : Program} {input : PublicInput} {vars packs : ℕ}
    (params : Parameters prog input vars packs) : ℕ :=
  2 ^ params.schedule.lanes

/-- The checked live prefix requires at most the full folding row width. -/
theorem Parameters.initialRowWords_le {prog : Program} {input : PublicInput} {vars packs : ℕ}
    (params : Parameters prog input vars packs) :
    params.initialRowWords ≤ 2 ^ params.schedule.lanes := by
  have lanes : params.schedule.lanes ≤ vars := by cases params.schedule <;> dsimp [Whir.Schedule.lanes] <;> omega
  have bound := params.placed_le
  have factor : 2 ^ vars = 2 ^ params.schedule.lanes * 2 ^ (vars - params.schedule.lanes) := by
    rw [← pow_add, Nat.add_sub_of_le lanes]
  rw [factor] at bound
  have positive := Nat.two_pow_pos (vars - params.schedule.lanes)
  unfold Parameters.initialRowWords
  apply (Nat.div_le_iff_le_mul positive).mpr
  exact Nat.sub_le_sub_right (Nat.add_le_add_right bound _) 1

/-- The union of the composed fixed-candidate certificates, preserving each candidate's backward maps. -/
noncomputable def taggedOuter {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule) :=
  ListLift.certificate (candidates params.schedule params.decoder word)
    (initialListBound params.schedule params.security)
    (candidates_card_le params.schedule params.security params.decoder params.correct word)
    (outerReduction params.stack input).certificate (outerReduction params.stack input).challenges
    (outerReduction params.stack input).schedule_eq

/-- After the commitment, the root asserts that this member of the fixed proximity list satisfies the entire stack obligation. -/
def committedState {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule) :
    KnowledgeState :=
  ⟨Whir.Table K M, fun q => q ∈ candidates params.schedule params.decoder word ∧
    (outerReduction params.stack input).input q⟩

/-- Erase only the redundant root tag; the candidate tag is retained inside the outer backward maps. -/
noncomputable def outerCertificate {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule) :
    KnowledgeCertificate (outerProtocol prog params.layout p).tree
      (outerProtocol prog params.layout p).roles (committedState params word) :=
  ListLift.rebase (taggedOuter params word) (outer_ne_done prog params.layout p)
    (committedState params word) (fun witness => witness.2) (by
      rintro ⟨fixed, witness⟩ ⟨member, bound, good⟩
      exact ⟨bound ▸ member, good⟩)

/-- The tagged outer endpoint contains the candidate index and that same physical witness; no new witness is chosen after a challenge. -/
noncomputable def outerTerminalEquiv {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule)
    (path : (outerProtocol prog params.layout p).tree.ExecutionPath) :
    ((outerCertificate params word).extractor.terminalState path).Witness ≃
      (Whir.Table K M × Whir.Table K M) :=
  (ListLift.rebaseTerminalEquiv (target := committedState params word)
    (outer_ne_done prog params.layout p) (taggedOuter params word).extractor
    (fun witness => witness.2) path).trans
    ((ListLift.terminalEquiv (candidates params.schedule params.decoder word)
      (fun fixed => ((outerReduction params.stack input).certificate fixed).extractor) path).trans
      (Equiv.sigmaEquivProdOfEquiv fun fixed =>
        ((outerReduction params.stack input).terminal fixed).witnessEquiv path))

/-- The outer terminal tag names the same physical witness and the exact parsed opening claims. -/
theorem outer_terminal_iff {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule)
    (path : (outerProtocol prog params.layout p).tree.ExecutionPath)
    (witness : ((outerCertificate params word).extractor.terminalState path).Witness) :
    ((outerCertificate params word).extractor.terminalState path).holds witness ↔
      (outerTerminalEquiv params word path witness).1 ∈ candidates params.schedule params.decoder word ∧
      (outerTerminalEquiv params word path witness).2 = (outerTerminalEquiv params word path witness).1 ∧
      (outerReduction params.stack input).relation ((outerReduction params.stack input).output path)
        (outerTerminalEquiv params word path witness).2 := by
  exact (ListLift.rebase_terminal_holds (target := committedState params word) (outer_ne_done prog params.layout p)
    (taggedOuter params word).extractor (fun witness => witness.2) path witness).trans
      ((ListLift.terminal_holds (candidates params.schedule params.decoder word)
        (fun fixed => ((outerReduction params.stack input).certificate fixed).extractor) path _).trans
          (and_congr_right fun _ =>
            ((outerReduction params.stack input).terminal _).knowledge_iff path _))

/-- Outer extraction keeps the physical witness identified by the endpoint carrier. -/
theorem outer_extractWitness {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule)
    (path : (outerProtocol prog params.layout p).tree.ExecutionPath)
    (witness : ((outerCertificate params word).extractor.terminalState path).Witness) :
    (outerCertificate params word).extractor.extractWitness path witness =
      (outerTerminalEquiv params word path witness).2 := by
  let tagged := ListLift.rebaseTerminalEquiv (target := committedState params word)
    (outer_ne_done prog params.layout p) (taggedOuter params word).extractor
    (fun witness => witness.2) path witness
  have erase := ListLift.rebase_extractWitness (target := committedState params word)
    (outer_ne_done prog params.layout p) (taggedOuter params word).extractor
    (fun witness => witness.2) path witness
  have union := ListLift.extractWitness_eq (candidates params.schedule params.decoder word)
    (fun fixed => ((outerReduction params.stack input).certificate fixed).extractor) path tagged
  exact erase.trans ((congrArg (fun witness => witness.2) union).trans
    ((outerReduction params.stack input).extract_eq _ path _))

/-- The actual WHIR certificate, framed by the public outer verifier checks. Its own first lambda is the stacking batch. -/
noncomputable def framedWhir {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule)
    (out : OuterOutput p) :
    KnowledgeCertificate (Whir.opening E params.schedule).tree (Whir.opening E params.schedule).roles
      (ListLift.frameState (publicAccepted params.stack out.1.1.1.2 out.1.2)
        (Whir.openingState (algebraMap K E) params.schedule params.security word
          (out.claims params.stack input))) :=
  ListLift.frame
    (Whir.certificate (algebraMap K E) params.schedule params.security
      params.decoders params.familyCorrect params.valid word
      (out.claims params.stack input) params.decoder params.correct)
    (publicAccepted params.stack out.1.1.1.2 out.1.2)


/-- The extracted WHIR polynomial lifts to its own index in the same prefix-fixed outer list, including the empty-list/rejection cases through a total map. -/
noncomputable def openingCertificate {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule)
    (path : (outerProtocol prog params.layout p).tree.ExecutionPath) :
    KnowledgeCertificate (Whir.opening E params.schedule).tree (Whir.opening E params.schedule).roles
      ((outerCertificate params word).extractor.terminalState path) :=
  ListLift.rebase
    (framedWhir params word ((outerReduction params.stack input).output path))
    (opening_ne_done params.schedule) ((outerCertificate params word).extractor.terminalState path)
    (fun q => (outerTerminalEquiv params word path).symm (q, q)) (by
      intro q known
      apply (outer_terminal_iff params word path _).mpr
      rw [Equiv.apply_symm_apply]
      exact ⟨((candidates_mem_iff params.schedule params.security params.decoder params.correct word
        _ q).mp known.2).1, rfl,
        (outer_endpoint_iff params.stack input _ q).mpr
          ⟨known.1, ((candidates_mem_iff params.schedule params.security params.decoder params.correct word
            _ q).mp known.2).2⟩⟩)


/-- Real WHIR opening appended to the list-lifted outer certificate at its actual endpoint. -/
noncomputable def committedCertificate {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule) :
    KnowledgeCertificate
      (appendProtocol (outerProtocol prog params.layout p) (Whir.opening E params.schedule)).tree
      (appendProtocol (outerProtocol prog params.layout p) (Whir.opening E params.schedule)).roles
      (committedState params word) :=
  (outerCertificate params word).append (fun _ => (Whir.opening E params.schedule).tree)
    (fun _ => (Whir.opening E params.schedule).roles) (openingCertificate params word)

/-- The full §8 ideal-oracle protocol: initial base-field RS oracle, all outer reductions, then WHIR. The statement and setup are parameters fixed before this tree. -/
def protocol {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) : Protocol :=
  .oracle (Whir.oracleMessage K params.schedule)
    (appendProtocol (outerProtocol prog params.layout p) (Whir.opening E params.schedule))

/-- Before commitment, a witness is the physical stack whose interpreted assignment the reductions certify. -/
def inputState {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) : KnowledgeState :=
  ⟨Whir.Table K M, (outerReduction params.stack input).input⟩

/-- The composed input predicate is the full semantic stack obligation, including the public boundary and both Keccak segments. -/
theorem inputState_iff {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (q : Whir.Table K M) :
    (inputState params).holds q ↔ StackValid params.stack input q := by
  unfold inputState
  unfold outerReduction
  exact Iff.rfl

/-- One named one-level certificate, with total backward maps and the actual public-coin schedule. -/
noncomputable def certificate {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) :
    KnowledgeCertificate (protocol params).tree (protocol params).roles (inputState params) where
  extractor word := ⟨committedState params word, id, (committedCertificate params word).extractor⟩
  challenges word := (committedCertificate params word).challenges
  prover_preserving :=
    ⟨fun _ _ good => good.2, fun word => (committedCertificate params word).prover_preserving⟩
  local_bound := fun word => (committedCertificate params word).local_bound


/-- Candidate-tagged outer maps with no probability schedule. -/
def taggedOuterExtractor {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule) :=
  ListLift.extractor (candidates params.schedule params.decoder word)
    (outerMaps params.stack input).extractor

/-- The root erases only the redundant candidate tag. -/
def outerExtractor {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule) :
    RoundExtractor (outerProtocol prog params.layout p).tree (committedState params word) :=
  ListLift.rebaseExtractor (outer_ne_done prog params.layout p)
    (taggedOuterExtractor params word) (fun witness => witness.2)

/-- Explicit endpoint identification for the executable candidate-tagged outer maps. -/
def outerTerminalMap {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule)
    (path : (outerProtocol prog params.layout p).tree.ExecutionPath) :
    ((outerExtractor params word).terminalState path).Witness ≃
      (Whir.Table K M × Whir.Table K M) :=
  (ListLift.rebaseTerminalEquiv (target := committedState params word)
    (outer_ne_done prog params.layout p) (taggedOuterExtractor params word)
    (fun witness => witness.2) path).trans
    ((ListLift.terminalEquiv (candidates params.schedule params.decoder word)
      (outerMaps params.stack input).extractor path).trans
      (Equiv.sigmaEquivProdOfEquiv fun fixed =>
        ((outerMaps params.stack input).terminal fixed).witnessEquiv path))

/-- Complete outer extraction is the second component of its exact terminal identification. -/
theorem outerExtractor_extractWitness {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule)
    (path : (outerProtocol prog params.layout p).tree.ExecutionPath)
    (witness : ((outerExtractor params word).terminalState path).Witness) :
    (outerExtractor params word).extractWitness path witness =
      (outerTerminalMap params word path witness).2 := by
  let tagged := ListLift.rebaseTerminalEquiv (target := committedState params word)
    (outer_ne_done prog params.layout p) (taggedOuterExtractor params word)
    (fun witness => witness.2) path witness
  have erase := ListLift.rebase_extractWitness (target := committedState params word)
    (outer_ne_done prog params.layout p) (taggedOuterExtractor params word)
    (fun witness => witness.2) path witness
  have union := ListLift.extractWitness_eq (candidates params.schedule params.decoder word)
    (outerMaps params.stack input).extractor path tagged
  exact erase.trans ((congrArg (fun witness => witness.2) union).trans
    ((outerMaps params.stack input).extract_eq _ path _))

/-- WHIR backward maps framed by the public outer checks. -/
def framedWhirExtractor {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule)
    (out : OuterOutput p) :=
  ListLift.frameExtractor (publicAccepted params.stack out.1.1.1.2 out.1.2)
    (Whir.openingExtractor (algebraMap K E) params.schedule
      (Whir.proximityFamily (algebraMap K E) params.schedule params.security)
      (Whir.openingState (algebraMap K E) params.schedule params.security word
        (out.claims params.stack input)).holds
      params.decoders word (out.claims params.stack input) params.decoder)

/-- WHIR framing with the equal sparse initial candidate selector. -/
def framedWhirExtractorFast {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule)
    (out : OuterOutput p) :=
  ListLift.frameExtractor (publicAccepted params.stack out.1.1.1.2 out.1.2)
    (Pcs.openingExtractorCached (algebraMap K E) params.schedule
      (Whir.proximityFamily (algebraMap K E) params.schedule params.security)
      (Whir.openingState (algebraMap K E) params.schedule params.security word
        (out.claims params.stack input)).holds
      params.decoders word (out.claims params.stack input) params.decoder)

/-- Compiled framing uses the exact sparse selector and preserves the complete suffix. -/
@[csimp] theorem framedWhirExtractor_code : @framedWhirExtractor = @framedWhirExtractorFast := by
  funext prog input M p params word out
  unfold framedWhirExtractor framedWhirExtractorFast
  rw [Pcs.openingExtractorCached_eq]

/-- A decoded WHIR table supplies its own fixed outer index. -/
def openingRoundExtractor {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule)
    (path : (outerProtocol prog params.layout p).tree.ExecutionPath) :
    RoundExtractor (Whir.opening E params.schedule).tree
      ((outerExtractor params word).terminalState path) :=
  ListLift.rebaseExtractor (opening_ne_done params.schedule)
    (framedWhirExtractor params word ((outerMaps params.stack input).output path))
    (fun q => (outerTerminalMap params word path).symm (q, q))

/-- The executable maps after the initial commitment, including every WHIR level. -/
def committedExtractor {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (word : Whir.oracleMessage K params.schedule) :=
  (outerExtractor params word).append (fun _ => (Whir.opening E params.schedule).tree)
    (openingRoundExtractor params word)

/-- The complete ideal-oracle extractor with operational decoders and total backward maps. -/
def extractor {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) : RoundExtractor (protocol params).tree (inputState params) :=
  fun word => ⟨committedState params word, id, committedExtractor params word⟩

/-- The analytical certificate names exactly the executable extractor. -/
theorem certificate_extractor {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) : (certificate params).extractor = extractor params := by
  unfold extractor committedExtractor openingRoundExtractor framedWhirExtractor
    outerTerminalMap outerExtractor taggedOuterExtractor
  rw [outerMaps_eq]
  rfl

/-- The entire authored schedule, independently expanded into the scaled outer schedule and WHIR's own level-local schedule. -/
noncomputable def challenges {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) :
    RoundExtractor.ChallengeSchedule (protocol params).tree (protocol params).roles :=
  fun _word => RoundExtractor.appendSchedule
    (fun _ => (Whir.opening E params.schedule).tree)
    (outerProtocol prog params.layout p).roles (fun _ => (Whir.opening E params.schedule).roles)
    (ListLift.scale (outerProtocol prog params.layout p).roles
      (initialListBound params.schedule params.security) (outerReduction params.stack input).challenges)
    (fun path => Whir.challenges (E := E) params.schedule params.security
      (((outerReduction params.stack input).output path).claims params.stack input).length)

/-- The named certificate samples exactly the explicit outer-plus-WHIR challenge schedule. -/
theorem certificate_challenges {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) : (certificate params).challenges = challenges params := rfl

/-- Concrete path parser for the outer endpoint and the WHIR suffix, after the initial oracle word. -/
def executionParts {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (path : (protocol params).tree.ExecutionPath) :=
  splitPath (outerProtocol prog params.layout p) (Whir.opening E params.schedule) path.2

/-- Acceptance checks only the actual public verifier equations and the real oracle-opening predicate. -/
def Accepts {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (path : (protocol params).tree.ExecutionPath) : Prop :=
  let parts := executionParts params path
  let out := (outerReduction params.stack input).output parts.1
  publicAccepted params.stack out.1.1.1.2 out.1.2 ∧
    Whir.accepts (algebraMap K E) params.schedule (Whir.mapMasked ofK path.1)
      (out.claims params.stack input) parts.2 = true

/-- Every actual claim pool is bounded by the fixed layout-independent logical column count. -/
theorem openingClaims_length_le {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (path : (outerProtocol prog params.layout p).tree.ExecutionPath) :
    (((outerReduction params.stack input).output path).claims params.stack input).length ≤
      openingClaimBound :=
  outer_openingClaims_length_le params.stack input path

/-- The authored schedule spends the exact error-table budget on every adaptive continuation. -/
theorem challenges_budget {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) :
    Retained.Budget (protocol params).roles (challenges params)
      (totalError prog params.layout p params.schedule params.security openingClaimBound) := by
  intro word
  rw [totalError_eq_budgets]
  exact budget_append (outerProtocol prog params.layout p).roles
    (fun _ => (Whir.opening E params.schedule).tree)
    (fun _ => (Whir.opening E params.schedule).roles)
    (ListLift.scale (outerProtocol prog params.layout p).roles
      (initialListBound params.schedule params.security) (outerReduction params.stack input).challenges)
    (fun path => Whir.challenges params.schedule params.security
      (((outerReduction params.stack input).output path).claims params.stack input).length)
    _ _ (budget_scale _ _ _ _ (outer_budget params.stack input))
    (fun path => budget_mono _ _ (whir_budget params.schedule params.security _)
      (whirBudget_mono params.schedule params.security (openingClaims_length_le params path)))

/-- The authored challenge schedule realizes the full error table, with no second initial-list multiplier on WHIR's internal errors. -/
theorem knowledgeSoundness {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p)
    (prover : Retained.Strategy (protocol params).tree (protocol params).roles) :
    Pr{let path ← Retained.play (protocol params).roles (certificate params).challenges prover}[
      Retained.Failure (certificate params).extractor path] ≤
      totalError prog params.layout p params.schedule params.security openingClaimBound := by
  apply Retained.failure_le (certificate params).extractor (protocol params).roles
    (certificate params).challenges (certificate params).prover_preserving
    (certificate params).local_bound _ _ prover
  rw [certificate_challenges]
  exact challenges_budget params

/-- Acceptance supplies terminal knowledge through WHIR; it does not select a stack satisfying the earlier reductions. -/
theorem accepts_terminal {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (path : (protocol params).tree.ExecutionPath)
    (accepted : Accepts params path) :
    ∃ witness, ((certificate params).extractor.terminalState path).holds witness := by
  change ∃ witness, ((committedCertificate params path.1).extractor.terminalState path.2).holds witness
  apply (ListLift.exists_append_terminal_iff (outerCertificate params path.1).extractor
    (fun _ => (Whir.opening E params.schedule).tree)
    (fun outer => (openingCertificate params path.1 outer).extractor) path.2).mpr
  change ∃ witness, ((openingCertificate params path.1 (executionParts params path).1).extractor.terminalState
    (executionParts params path).2).holds witness
  apply (ListLift.exists_rebase_terminal_iff (opening_ne_done params.schedule)
    (framedWhir params path.1 ((outerReduction params.stack input).output (executionParts params path).1)).extractor
    (fun q => (outerTerminalEquiv params path.1 (executionParts params path).1).symm (q, q))
    (executionParts params path).2).mpr
  apply (ListLift.exists_frame_terminal_iff _ _ (executionParts params path).2).mpr
  exact ⟨accepted.1, Whir.accepts_terminal (algebraMap K E) params.schedule params.security
      params.decoders params.familyCorrect params.valid
    path.1 _ params.decoder params.correct (executionParts params path).2 accepted.2⟩

/-- The complete backward extractor recovers exactly the physical polynomial selected by the WHIR opening, with its outer candidate tag erased. -/
theorem extract_eq_whir {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (path : (protocol params).tree.ExecutionPath)
    (witness : ((certificate params).extractor.terminalState path).Witness) :
    ∃ terminal : ((framedWhir params path.1
      ((outerReduction params.stack input).output (executionParts params path).1)).extractor.terminalState
        (executionParts params path).2).Witness,
      (certificate params).extractor.extractWitness path witness =
        (framedWhir params path.1
          ((outerReduction params.stack input).output (executionParts params path).1)).extractor.extractWitness
            (executionParts params path).2 terminal := by
  let parts := executionParts params path
  let suffixWitness := ListLift.appendTerminalEquiv (outerCertificate params path.1).extractor
    (fun _ => (Whir.opening E params.schedule).tree)
    (fun outer => (openingCertificate params path.1 outer).extractor) path.2 witness
  let terminal := ListLift.rebaseTerminalEquiv
    (target := (outerCertificate params path.1).extractor.terminalState parts.1)
    (opening_ne_done params.schedule)
    (framedWhir params path.1 ((outerReduction params.stack input).output parts.1)).extractor
    (fun q => (outerTerminalEquiv params path.1 parts.1).symm (q, q)) parts.2 suffixWitness
  refine ⟨terminal, ?_⟩
  have joined := ListLift.append_extractWitness (outerCertificate params path.1).extractor
    (fun _ => (Whir.opening E params.schedule).tree)
    (fun outer => (openingCertificate params path.1 outer).extractor) path.2 witness
  refine joined.trans ?_
  have suffix := ListLift.rebase_extractWitness
    (target := (outerCertificate params path.1).extractor.terminalState parts.1)
    (opening_ne_done params.schedule)
    (framedWhir params path.1 ((outerReduction params.stack input).output parts.1)).extractor
    (fun q => (outerTerminalEquiv params path.1 parts.1).symm (q, q)) parts.2 suffixWitness
  change (outerCertificate params path.1).extractor.extractWitness parts.1
    ((openingCertificate params path.1 parts.1).extractor.extractWitness parts.2 suffixWitness) = _
  refine (congrArg ((outerCertificate params path.1).extractor.extractWitness parts.1) suffix).trans ?_
  exact (outer_extractWitness params path.1 parts.1 _).trans
    (congrArg Prod.snd ((outerTerminalEquiv params path.1 parts.1).apply_symm_apply _))

/-- Known terminal witnesses with no extraction-path bad challenge yield the arithmetization relation on that exact extracted stack. -/
theorem extracted_satisfiedBy {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (path : (protocol params).tree.ExecutionPath)
    (witness : ((certificate params).extractor.terminalState path).Witness)
    (terminal : ((certificate params).extractor.terminalState path).holds witness)
    (good : ¬ (certificate params).extractor.BadChallengeOnPath (protocol params).roles path witness) :
    SatisfiedBy prog input
      (params.stack.interpret ((certificate params).extractor.extractWitness path witness)).execution := by
  have known : (inputState params).holds ((certificate params).extractor.extractWitness path witness) := by
    by_contra unknown
    exact good ((certificate params).extractor.extraction_failure_implies_bad_challenge
      (protocol params).roles (certificate params).prover_preserving path witness terminal unknown)
  exact stackValid_satisfiedBy params.stack input _ ((inputState_iff params _).mp known)

/-- The ideal-oracle extraction recovers the concrete trace, ordered registers, and occurrence map of the same assignment. -/
theorem extracted_execution {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Parameters prog input M p) (bytecode : WellFormedBytecode prog)
    (path : (protocol params).tree.ExecutionPath)
    (witness : ((certificate params).extractor.terminalState path).Witness)
    (terminal : ((certificate params).extractor.terminalState path).holds witness)
    (good : ¬ (certificate params).extractor.BadChallengeOnPath (protocol params).roles path witness) :
    let assignment := (params.stack.interpret
      ((certificate params).extractor.extractWitness path witness)).execution
    ∃ result : RecoveredExecution assignment,
      recoverExecution assignment = some result ∧ result.Correct input :=
  recoverExecution_complete bytecode (extracted_satisfiedBy params path witness terminal good)

end LeanVmSecurity.Compose

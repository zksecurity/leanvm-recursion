/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Soundness
public import LeanVmSecurity.Compiled.OuterRefinement
public import LeanVmSecurity.Compiled.WhirRefinement
public import LeanVmSecurity.Compiled.RefinementListLift
public import LeanVmSecurity.Compiled.WitnessAuthentication

/-! The composed witness refinement reads the initial mask at its actual commitment node. -/

set_option Elab.async false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Semantics
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs
attribute [local instance 3000] RingSwitch.sampleableE RingSwitch.sampleableK

/-- The initial candidate union uses the operational decoder's actual list. -/
def initialCandidates : {n : ℕ} → (schedule : Whir.Schedule K n) → Whir.InitialDecoder schedule →
    Whir.oracleMessage K schedule → List (Whir.Table K n)
  | _, .last _ _ _ _, decoder, word => decoder.decode word
  | _, .more _ _ _ _, decoder, word => decoder.decode word

/-- The executable list and authored finite candidate set contain exactly the same polynomials. -/
theorem initialCandidates_toFinset {n : ℕ} (schedule : Whir.Schedule K n)
    (decoder : Whir.InitialDecoder schedule) (word : Whir.oracleMessage K schedule) :
    (initialCandidates schedule decoder word).toFinset = Compose.candidates schedule decoder word := by
  cases schedule <;> rfl

/-- The actual decoder list satisfies the original real Johnson list bound. -/
theorem initialCandidates_length_le {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (word : Whir.oracleMessage K params.schedule) :
    ((initialCandidates params.schedule params.decoder word).length : ℝ) ≤
      Compose.initialListBound params.schedule params.security := by
  obtain ⟨layout, stack, schedule, placed, placed_le, johnson, valid, rate, decoder, correct, decoders, familyCorrect⟩ := params
  cases schedule <;> exact correct.length_le word

/-- The outer schemas pay the certified list bound on the candidate list fixed by the initial mask. -/
def liftedOuterSchemas {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) : BadSchemas (outerPresentation prog params.layout p).coin :=
  BadSchemas.listUnion (Erased.mk (Compose.initialListBound params.schedule params.security))
    (outerPresentation prog params.layout p).coin (outerSchemas params.stack)

/-- Each physical candidate is annotated before unioning over the initial masked decoder list. -/
def liftedOuterAnnotation {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (word : Whir.oracleMessage K params.schedule) :
    BadAnnotation (outerPresentation prog params.layout p).coin (liftedOuterSchemas params)
      ((outerPresentation prog params.layout p).extractor (Compose.outerExtractor params word)) := by
  refine (outerPresentation prog params.layout p).rebaseAnnotation
    (target := Compose.committedState params word)
    (Compose.outer_ne_done prog params.layout p) (Compose.taggedOuterExtractor params word)
    (fun witness => witness.2) ?_ (liftedOuterSchemas params) ?_
  · rintro ⟨fixed, witness⟩ ⟨member, bound, good⟩
    exact ⟨bound ▸ member, good⟩
  · have annotation := (outerPresentation prog params.layout p).listUnionAnnotation
      (outerPresentation_structural _ _ _) (initialCandidates params.schedule params.decoder word)
      (Erased.mk (Compose.initialListBound params.schedule params.security))
      (by simpa only [Erased.out_mk] using initialCandidates_length_le params word) (outerSchemas params.stack)
      (Compose.outerMaps params.stack input).extractor (outerAnnotation params.stack input)
    rw [initialCandidates_toFinset] at annotation
    exact annotation

/-- The executable outer endpoint retains its candidate tag and exact parsed opening obligations. -/
theorem outerTerminalMap_holds {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (word : Whir.oracleMessage K params.schedule)
    (path : (Compose.outerProtocol prog params.layout p).tree.ExecutionPath)
    (witness : ((Compose.outerExtractor params word).terminalState path).Witness) :
    ((Compose.outerExtractor params word).terminalState path).holds witness ↔
      (Compose.outerTerminalMap params word path witness).1 ∈ Compose.candidates params.schedule params.decoder word ∧
      (Compose.outerTerminalMap params word path witness).2 = (Compose.outerTerminalMap params word path witness).1 ∧
      (Compose.outerMaps params.stack input).relation ((Compose.outerMaps params.stack input).output path)
        (Compose.outerTerminalMap params word path witness).2 := by
  exact (ListLift.rebase_terminal_holds (target := Compose.committedState params word)
    (Compose.outer_ne_done prog params.layout p) (Compose.taggedOuterExtractor params word)
    (fun witness => witness.2) path witness).trans
      ((ListLift.terminal_holds (Compose.candidates params.schedule params.decoder word)
        (Compose.outerMaps params.stack input).extractor path _).trans
          (and_congr_right fun _ => ((Compose.outerMaps params.stack input).terminal _).knowledge_iff path _))

/-- Opening schemas use a fixed claim cap while reading their initial word from the earlier commitment. -/
def composedOpeningSchemas {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) : BadSchemas (whirPresentation params.schedule).coin :=
  whirSchemas (algebraMap K E) params.schedule (Erased.mk params.security) params.decoders
    (by simpa only [Erased.out_mk, Compose.Parameters.security] using params.familyCorrect)
    (by simpa only [Erased.out_mk, Compose.Parameters.security] using params.valid) Compose.openingClaimBound

/-- The suffix annotation is indexed by the actual masked word and actual extracted outer prefix. -/
def composedOpeningAnnotation {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (word : Whir.oracleMessage K params.schedule)
    (path : (Compose.outerProtocol prog params.layout p).tree.ExecutionPath) :
    BadAnnotation (whirPresentation params.schedule).coin (composedOpeningSchemas params)
      ((whirPresentation params.schedule).extractor (Compose.openingRoundExtractor params word path)) := by
  refine (whirPresentation params.schedule).rebaseAnnotation
    (target := (Compose.outerExtractor params word).terminalState path)
    (Compose.opening_ne_done params.schedule)
    (Compose.framedWhirExtractor params word ((Compose.outerMaps params.stack input).output path))
    (fun q => (Compose.outerTerminalMap params word path).symm (q, q)) ?_
    (composedOpeningSchemas params) ?_
  · intro q known
    apply (outerTerminalMap_holds params word path _).mpr
    rw [Equiv.apply_symm_apply]
    refine ⟨((Compose.candidates_mem_iff params.schedule params.security params.decoder params.correct word _ q).mp known.2).1,
      rfl, ?_⟩
    have endpoint := Compose.outer_endpoint_iff params.stack input
      ((Compose.outerMaps params.stack input).output path) q
    change (Compose.outerReduction params.stack input).maps.relation
      ((Compose.outerMaps params.stack input).output path) q ↔ _ at endpoint
    rw [← Compose.outerMaps_eq] at endpoint
    exact endpoint.mpr
      ⟨known.1, ((Compose.candidates_mem_iff params.schedule params.security params.decoder params.correct word _ q).mp known.2).2⟩
  · refine (whirPresentation params.schedule).frameAnnotation
      (Compose.publicAccepted params.stack
        ((Compose.outerMaps params.stack input).output path).1.1.1.2
        ((Compose.outerMaps params.stack input).output path).1.2)
      (Whir.openingExtractor (algebraMap K E) params.schedule
        (Whir.proximityFamily (algebraMap K E) params.schedule params.security)
        (Whir.openingState (algebraMap K E) params.schedule params.security word
          (((Compose.outerMaps params.stack input).output path).claims params.stack input)).holds
        params.decoders word
        (((Compose.outerMaps params.stack input).output path).claims params.stack input) params.decoder)
      (composedOpeningSchemas params) ?_
    have length := Compose.openingClaims_length_le params path
    change (((Compose.outerReduction params.stack input).maps.output path).claims params.stack input).length ≤
      Compose.openingClaimBound at length
    rw [← Compose.outerMaps_eq] at length
    have annotation := whirAnnotation (algebraMap K E) params.schedule (Erased.mk params.security) params.decoders
      (by simpa only [Erased.out_mk, Compose.Parameters.security] using params.familyCorrect)
      (by simpa only [Erased.out_mk, Compose.Parameters.security] using params.valid) word
      (((Compose.outerMaps params.stack input).output path).claims params.stack input)
      params.decoder (by simpa only [Erased.out_mk, Compose.Parameters.security] using params.correct) Compose.openingClaimBound length
    have state_eq := congrArg (fun sec =>
      (show Whir.Table K M → Prop from (Whir.openingState (algebraMap K E) params.schedule sec word
        (((Compose.outerMaps params.stack input).output path).claims params.stack input)).holds))
      (Erased.out_mk params.security)
    dsimp only at state_eq
    rw [state_eq] at annotation
    simpa only [Erased.out_mk, composedOpeningSchemas] using annotation

/-- Composed schemas classify all outer draws algebraic and only WHIR column draws as queries. -/
def composedSchemas {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) : BadSchemas (presentation params).coin :=
  fun _ => Presentation.appendSchemas (whirPresentation params.schedule) (composedOpeningSchemas params)
    (outerPresentation prog params.layout p) (outerPresentation_structural _ _ _) (liftedOuterSchemas params)

/-- The full executable annotation reads the initial masked message at its retained Merkle node. -/
def composedAnnotation {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :
    BadAnnotation (presentation params).coin (composedSchemas params)
      ((presentation params).extractor (Compose.extractor params)) :=
  fun _ word => (outerPresentation prog params.layout p).appendAnnotation (whirPresentation params.schedule)
    (outerPresentation_structural _ _ _) (liftedOuterSchemas params) (composedOpeningSchemas params)
    (Compose.outerExtractor params word) (liftedOuterAnnotation params word)
    (Compose.openingRoundExtractor params word) (composedOpeningAnnotation params word)

/-- The concrete witness certificate authenticates the entire strict prefix with root-only Keccak trees. -/
def witnessCertificate {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :
    WitnessKnowledgeCertificate (Com := Commit.Digest) (fun _ : PUnit => coin params)
      (fun _ => Compose.inputState params) (fun _ => certificate params) where
  toWitnessCIRelation := BadAnnotation.relation (fun _ => coin params) (fun _ => Compose.inputState params)
    (fun _ => extractor params) (fun _ => composedSchemas params) (fun _ => composedAnnotation params)
    (fun key => (presentation params).PrefixAuthentication key.2)
    (fun key words auth => (presentation params).authenticatePrefix Commit.hash key.2 words auth)
  escape_subset _ path messages table rank selected hs escape := by
    rw [certificate_extractor] at escape
    exact annotated_escape_subset (coin params) (composedSchemas params) _ (composedAnnotation params)
      path messages table rank selected hs escape

end LeanVmSecurity.Compiled

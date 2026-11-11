/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Whir
public import LeanVmSecurity.Compiled.RefinementNormalization
public import ArkLib.ProofSystem.Whir.WitnessCertificate

/-! Executable WHIR refinements retain production lookaheads and grinding messages. -/

set_option Elab.async false
set_option smartUnfolding true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs
attribute [local instance 3000] RingSwitch.sampleableE RingSwitch.sampleableK

/-- Public coins for the production opening before transcript normalization. -/
def whirWireCoin : {n : ℕ} → (schedule : Whir.Schedule K n) → PublicCoin (whirWireProtocol schedule)
  | _, .last lanes tail _ _ => .challenge (Whir.scalarRoundsPublicCoin lanes
      (.sender fun _ => .sender fun _ => .challenge (.challenge (Whir.scalarRoundsPublicCoin tail .done))))
  | _, .more lanes _ _ rest => .challenge (Whir.scalarRoundsPublicCoin lanes
      (.sender fun _ => .oracle (.challenge (.sender fun _ => .sender fun _ =>
        .challenge (whirWireCoin rest)))))
termination_by structural _ schedule => schedule

/-- Public coins at the boundary following the production residual lookahead. -/
def whirBoundaryCoin : {n : ℕ} → (schedule : Whir.Schedule K n) → PublicCoin (whirWireTransition schedule)
  | _, .last _ tail _ _ => .sender fun _ => .challenge (.challenge (Whir.scalarRoundsPublicCoin tail .done))
  | _, .more _ _ _ rest => .oracle (.challenge (.sender fun _ => .sender fun _ => .challenge (whirWireCoin rest)))

/-- Production schemas retain residual and OOD intros as public context. -/
def whirWireSchemas (ι : K →+* E) : {n : ℕ} → (s : Whir.Schedule K n) →
    (sec : Erased (Whir.SecurityParameters s)) → (decoders : Whir.DecoderFamily (E := E) s) →
    Whir.DecoderFamily.Correct ι s decoders sec.out → s.Valid ι sec.out → ℕ → BadSchemas (whirWireCoin s)
  | _, .last lanes tail enc queries, sec, decoders, correct, valid, count =>
      ⟨Whir.batchSchema enc ι sec (decoders lanes) (correct lanes) count,
        Whir.foldSchemas enc ι sec valid.2.2.2 valid.2.1 decoders correct
          (.sender fun _ => whirBoundaryCoin (.last lanes tail enc queries))
          (fun _ => fun _ => ⟨Whir.lastQuerySchema queries enc ι sec valid.2.1 (decoders 0) (correct 0),
            ⟨Whir.finalBatchSchema tail (2 ^ (tail + enc.rate)) queries,
              Whir.closingSchemas tail (2 ^ (tail + enc.rate)) queries tail⟩⟩) lanes⟩
  | _, .more lanes enc queries rest, sec, decoders, correct, valid, count =>
      ⟨Whir.batchSchema enc ι (Erased.mk sec.out.1) (decoders.1 lanes)
          (by simpa only [Erased.out_mk] using correct.1 lanes) count,
        Whir.foldSchemas enc ι (Erased.mk sec.out.1) valid.2.2.2.1
          (by simpa only [Erased.out_mk] using valid.2.1) decoders.1
          (by simpa only [Erased.out_mk] using correct.1)
          (.sender fun _ => whirBoundaryCoin (.more lanes enc queries rest))
          (fun _ => ⟨Whir.enteringOodSchema ι rest (Erased.mk sec.out.2) decoders.2
              (by simpa only [Erased.out_mk] using correct.2)
              (by simpa only [Erased.out_mk] using valid.2.2.2.2),
            fun _ => fun _ => ⟨Whir.boundaryQuerySchema queries enc ι (Erased.mk sec.out.1)
                (by simpa only [Erased.out_mk] using valid.2.1) (decoders.1 0)
                (by simpa only [Erased.out_mk] using correct.1 0) rest (Erased.mk sec.out.2) decoders.2
                (by simpa only [Erased.out_mk] using correct.2),
              whirWireSchemas ι rest (Erased.mk sec.out.2) decoders.2
                (by simpa only [Erased.out_mk] using correct.2)
                (by simpa only [Erased.out_mk] using valid.2.2.2.2) (queries + 2)⟩⟩) lanes⟩
termination_by structural _ schedule => schedule

/-- Fold projection preserves each scalar schema while retaining the residual intro at its boundary. -/
def foldProjectionMap {vars : ℕ} (enc : Whir.Encoding K vars) (ι : K →+* E)
    (sec : Erased Whir.LevelSecurity) (contract : Whir.EncodingContract enc ι) (valid : sec.out.Valid enc)
    (decoders : (lanes : ℕ) → Whir.ListDecoder (E := E) enc lanes)
    (correct : ∀ lanes, (decoders lanes).Correct ι (Whir.radius enc sec.out) (Whir.listBound enc sec.out))
    {source target : Protocol} (sourceCoin : PublicCoin source) (targetCoin : PublicCoin target)
    (sourceSchemas : BadSchemas sourceCoin) (targetSchemas : BadSchemas targetCoin)
    (first : Whir.Quadratic E → Whir.Quadratic E) (next : Whir.Quadratic E → Projection source target)
    (maps : ∀ residual, (next residual).AnnotationMap sourceCoin targetCoin sourceSchemas targetSchemas) :
    (lanes : ℕ) → (foldProjection first next lanes).AnnotationMap
      (Whir.scalarRoundsPublicCoin lanes (.sender fun _ => sourceCoin))
      (Whir.scalarRoundsPublicCoin lanes targetCoin)
      (Whir.foldSchemas enc ι sec contract valid decoders correct (.sender fun _ => sourceCoin)
        (fun _ => sourceSchemas) lanes)
      (Whir.foldSchemas enc ι sec contract valid decoders correct targetCoin targetSchemas lanes)
  | 0 => .read maps
  | lanes + 1 => by
      simp only [foldProjection, Whir.foldSchemas]
      exact .sender fun _ => .challenge
        (.refl (Whir.foldSchema (lanes := lanes) enc ι sec contract valid decoders correct)) fun _ =>
        foldProjectionMap enc ι sec contract valid decoders correct sourceCoin targetCoin sourceSchemas targetSchemas
        id next maps lanes
termination_by structural lanes => lanes

/-- Closing projection changes public quadratics while retaining each guarded root schema. -/
def closingProjectionMap (n columns queries : ℕ) (first : Whir.Quadratic E → Whir.Quadratic E) :
    (count : ℕ) → (scalarProjection first count).AnnotationMap
      (Whir.scalarRoundsPublicCoin count .done) (Whir.scalarRoundsPublicCoin count .done)
      (Whir.closingSchemas n columns queries count) (Whir.closingSchemas n columns queries count)
  | 0 => .refl ⟨rfl, HEq.rfl⟩
  | count + 1 => by
      simp only [scalarProjection, Whir.closingSchemas]
      exact .sender fun _ => .challenge (.refl (Whir.closingSchema n columns queries count)) fun _ =>
        closingProjectionMap n columns queries id count
termination_by structural count => count

/-- The causal production projection retains the exact ideal WHIR bad events. -/
def whirProjectionMap (ι : K →+* E) : {n : ℕ} → (s : Whir.Schedule K n) →
    (sec : Erased (Whir.SecurityParameters s)) → (decoders : Whir.DecoderFamily (E := E) s) →
    (correct : Whir.DecoderFamily.Correct ι s decoders sec.out) → (valid : s.Valid ι sec.out) →
    (count : ℕ) → (combine : E → Whir.Quadratic E → Whir.Quadratic E) →
    (whirProjection s combine).AnnotationMap (whirWireCoin s) (Whir.openingPublicCoin s)
      (whirWireSchemas ι s sec decoders correct valid count)
      (Whir.openingSchemas ι s sec decoders correct valid count)
  | _, .last lanes tail enc queries, sec, decoders, correct, valid, count, combine => by
      simp only [whirProjection, whirWireCoin, whirWireSchemas, Whir.openingSchemas, Whir.openingPublicCoin]
      refine .challenge (.refl _) fun lam => ?_
      refine foldProjectionMap enc ι sec valid.2.2.2 valid.2.1 decoders correct _ _ _ _ (combine lam) _ ?_ lanes
      intro residual
      exact .sender fun _ => .challenge (.refl _) fun _ =>
            .challenge (.refl _) fun finalLam =>
              closingProjectionMap tail (2 ^ (tail + enc.rate)) queries
                (fun query => combineLastQuadratic residual query finalLam) tail
  | _, .more lanes enc queries rest, sec, decoders, correct, valid, count, combine => by
      simp only [whirProjection, whirWireCoin, whirWireSchemas, Whir.openingSchemas, Whir.openingPublicCoin]
      refine .challenge (.refl _) fun lam => ?_
      refine foldProjectionMap enc ι (Erased.mk sec.out.1) valid.2.2.2.1
          (by simpa only [Erased.out_mk] using valid.2.1) decoders.1
          (by simpa only [Erased.out_mk] using correct.1) _ _ _ _ (combine lam) _ ?_ lanes
      intro residual
      exact .oracle (.challenge (.refl _) fun _ => .sender fun _ =>
            .read fun ood => .challenge (.refl _) fun _ =>
              whirProjectionMap ι rest (Erased.mk sec.out.2) decoders.2
                (by simpa only [Erased.out_mk] using correct.2)
                (by simpa only [Erased.out_mk] using valid.2.2.2.2) (queries + 2)
                (fun nextLam query => combineQuadratic residual ood query nextLam))
termination_by structural _ schedule => schedule

/-- Scalar fold normalization retains the exact encoded-fold event at each public draw. -/
def normalizedFolds {vars : ℕ} (enc : Whir.Encoding K vars) (ι : K →+* E)
    (sec : Erased Whir.LevelSecurity) (contract : Whir.EncodingContract enc ι) (valid : sec.out.Valid enc)
    (decoders : (lanes : ℕ) → Whir.ListDecoder (E := E) enc lanes)
    (correct : ∀ lanes, (decoders lanes).Correct ι (Whir.radius enc sec.out) (Whir.listBound enc sec.out))
    {rest : Protocol} {suffix : Presentation rest} {coin : PublicCoin rest} {schemas : BadSchemas coin}
    (after : NormalizedSchemas suffix coin schemas) : (lanes : ℕ) →
    NormalizedSchemas (whirRounds suffix lanes) (Whir.scalarRoundsPublicCoin lanes coin)
      (Whir.foldSchemas enc ι sec contract valid decoders correct coin schemas lanes)
  | 0 => after
  | lanes + 1 => by
      simp only [whirRounds, Whir.scalarRoundsPublicCoin, Whir.foldSchemas]
      exact .sender _ fun _ => .challenge scalarDraw
        (Whir.foldSchema (lanes := lanes) enc ι sec contract valid decoders correct)
        (normalizedFolds enc ι sec contract valid decoders correct after lanes)
termination_by structural lanes => lanes

/-- Closing normalization retains the masked query guard through all scalar rounds. -/
def normalizedClosing (n columns queries : ℕ) : (count : ℕ) →
    NormalizedSchemas (whirRounds .done count) (Whir.scalarRoundsPublicCoin count .done)
      (Whir.closingSchemas n columns queries count)
  | 0 => .done
  | count + 1 => by
      simp only [whirRounds, Whir.scalarRoundsPublicCoin, Whir.closingSchemas]
      exact .sender _ fun _ => .challenge scalarDraw
        (Whir.closingSchema n columns queries count) (normalizedClosing n columns queries count)
termination_by structural count => count

/-- Production normalization inserts grinding reads and authenticates each retained Merkle oracle. -/
def normalizedWhir (ι : K →+* E) : {n : ℕ} → (s : Whir.Schedule K n) →
    (sec : Erased (Whir.SecurityParameters s)) → (decoders : Whir.DecoderFamily (E := E) s) →
    (correct : Whir.DecoderFamily.Correct ι s decoders sec.out) → (valid : s.Valid ι sec.out) →
    (count : ℕ) → NormalizedSchemas (whirWirePresentation s) (whirWireCoin s)
      (whirWireSchemas ι s sec decoders correct valid count)
  | _, .last lanes tail enc queries, sec, decoders, correct, valid, count => by
      simp only [whirWirePresentation, whirWireCoin, whirWireSchemas]
      apply NormalizedSchemas.challenge scalarDraw (Whir.batchSchema enc ι sec (decoders lanes) (correct lanes) count)
      refine normalizedFolds enc ι sec valid.2.2.2 valid.2.1 decoders correct ?_ lanes
      exact .sender quadraticEvents fun _ => .sender _ fun _ => .grind 17
            (.challenge (queryDraw queries (tail + enc.rate)) (Whir.lastQuerySchema queries enc ι sec valid.2.1 (decoders 0) (correct 0))
              (.challenge scalarDraw (Whir.finalBatchSchema tail (2 ^ (tail + enc.rate)) queries)
                (normalizedClosing tail (2 ^ (tail + enc.rate)) queries tail)))
  | _, .more lanes enc queries rest, sec, decoders, correct, valid, count => by
      simp only [whirWirePresentation, whirWireCoin, whirWireSchemas]
      apply NormalizedSchemas.challenge scalarDraw (Whir.batchSchema enc ι (Erased.mk sec.out.1) (decoders.1 lanes)
        (by simpa only [Erased.out_mk] using correct.1 lanes) count)
      refine normalizedFolds enc ι (Erased.mk sec.out.1) valid.2.2.2.1
          (by simpa only [Erased.out_mk] using valid.2.1) decoders.1
          (by simpa only [Erased.out_mk] using correct.1) ?_ lanes
      exact .sender quadraticEvents fun _ => .merkle (extensionLayout rest)
            (.challenge (vectorDraw _) (Whir.enteringOodSchema ι rest (Erased.mk sec.out.2) decoders.2
              (by simpa only [Erased.out_mk] using correct.2)
              (by simpa only [Erased.out_mk] using valid.2.2.2.2))
              (.sender _ fun _ => .sender quadraticEvents fun _ => .grind 17
                (.challenge (queryDraw queries _) (Whir.boundaryQuerySchema queries enc ι (Erased.mk sec.out.1)
                (by simpa only [Erased.out_mk] using valid.2.1) (decoders.1 0)
                (by simpa only [Erased.out_mk] using correct.1 0) rest (Erased.mk sec.out.2) decoders.2
                (by simpa only [Erased.out_mk] using correct.2))
                  (normalizedWhir ι rest (Erased.mk sec.out.2) decoders.2
                    (by simpa only [Erased.out_mk] using correct.2)
                    (by simpa only [Erased.out_mk] using valid.2.2.2.2) (queries + 2)))))
termination_by structural _ schedule => schedule

/-- The concrete opening schemas follow the production messages and scalar challenge schedule. -/
def whirSchemas (ι : K →+* E) {n : ℕ} (s : Whir.Schedule K n)
    (sec : Erased (Whir.SecurityParameters s)) (decoders : Whir.DecoderFamily (E := E) s)
    (correct : Whir.DecoderFamily.Correct ι s decoders sec.out) (valid : s.Valid ι sec.out) (count : ℕ) :
    BadSchemas (whirPresentation s).coin :=
  (normalizedWhir ι s sec decoders correct valid count).schemas

/-- The opening's fixed word is read from the earlier authenticated commitment by the append caller. -/
def whirAnnotation (ι : K →+* E) {n : ℕ} (s : Whir.Schedule K n)
    (sec : Erased (Whir.SecurityParameters s)) (decoders : Whir.DecoderFamily (E := E) s)
    (correct : Whir.DecoderFamily.Correct ι s decoders sec.out) (valid : s.Valid ι sec.out)
    (word : Whir.oracleMessage K s) (claims : List (Whir.Claim E n)) (decoder : Whir.InitialDecoder s)
    (decoderCorrect : Whir.InitialDecoder.Correct decoder sec.out)
    (count : ℕ) (length : claims.length ≤ count) :
    BadAnnotation (whirPresentation s).coin
      (whirSchemas ι s sec decoders correct valid count)
      ((whirPresentation s).extractor
        (Whir.openingExtractor ι s (Whir.proximityFamily ι s sec.out)
          (Whir.openingState ι s sec.out word claims).holds decoders word claims decoder)) :=
  (normalizedWhir ι s sec decoders correct valid count).map.annotation ((whirProjection s (fun _ => id)).extractor
      (Whir.openingExtractor ι s (Whir.proximityFamily ι s sec.out)
        (Whir.openingState ι s sec.out word claims).holds decoders word claims decoder))
    ((whirProjectionMap ι s sec decoders correct valid count (fun _ => id)).annotation
      (Whir.openingExtractor ι s (Whir.proximityFamily ι s sec.out)
        (Whir.openingState ι s sec.out word claims).holds decoders word claims decoder)
      (Whir.openingAnnotation ι s sec decoders correct valid word claims decoder decoderCorrect count length))

end LeanVmSecurity.Compiled

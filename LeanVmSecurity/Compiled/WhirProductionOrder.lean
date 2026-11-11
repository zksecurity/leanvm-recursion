/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.WhirWitnessOrder
public import LeanVmSecurity.Compiled.RefinementOrder

/-! Mask order through WHIR's production projection and transcript normalization. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs
open WhirOrder
attribute [local instance 3000] RingSwitch.sampleableE RingSwitch.sampleableK

/-- Production wire reads retain each later commitment's column-revealing order. -/
def whirWireOrders : {n : ℕ} → (s : Whir.Schedule K n) → MessageOrders (whirWireCoin s)
  | _, .last lanes tail _ _ => scalarOrders _
      (fun _ _ => scalarOrders .done PUnit.unit tail) lanes
  | _, .more lanes _ _ rest => scalarOrders _
      (fun _ => (oracleOrder rest, fun _ _ => whirWireOrders rest)) lanes

/-- Folding projection preserves message orders through its public residual lookahead. -/
theorem foldProjection_ordered {vars : ℕ} (enc : Whir.Encoding K vars) (ι : K →+* E)
    (sec : Erased Whir.LevelSecurity) (contract : Whir.EncodingContract enc ι) (valid : sec.out.Valid enc)
    (decoders : (lanes : ℕ) → Whir.ListDecoder (E := E) enc lanes)
    (correct : ∀ lanes, (decoders lanes).Correct ι (Whir.radius enc sec.out) (Whir.listBound enc sec.out))
    {source target : Protocol} (sourceCoin : PublicCoin source) (targetCoin : PublicCoin target)
    (sourceSchemas : BadSchemas sourceCoin) (targetSchemas : BadSchemas targetCoin)
    (first : Whir.Quadratic E → Whir.Quadratic E) (next : Whir.Quadratic E → Projection source target)
    (maps : ∀ residual, (next residual).AnnotationMap sourceCoin targetCoin sourceSchemas targetSchemas)
    (sourceOrders : MessageOrders sourceCoin) (targetOrders : MessageOrders targetCoin)
    (ordered : ∀ residual, (maps residual).Ordered sourceOrders targetOrders) (lanes : ℕ) :
    (foldProjectionMap enc ι sec contract valid decoders correct sourceCoin targetCoin sourceSchemas targetSchemas
      first next maps lanes).Ordered
      (scalarOrders (.sender fun _ => sourceCoin) (fun _ => sourceOrders) lanes)
      (scalarOrders targetCoin targetOrders lanes) := by
  induction lanes generalizing first with
  | zero => exact Projection.AnnotationMap.ordered_read maps (fun _ => sourceOrders) targetOrders ordered
  | succ lanes ih =>
      apply Projection.AnnotationMap.ordered_sender
      intro q
      apply Projection.AnnotationMap.ordered_challenge
      · exact fun _ _ h => h
      · intro r
        exact ih id

/-- Public quadratic substitutions preserve the closing schema's exact inputs and history. -/
theorem closingProjection_ordered (n columns queries : ℕ)
    (first : Whir.Quadratic E → Whir.Quadratic E) (count : ℕ) :
    (closingProjectionMap n columns queries first count).Ordered
      (scalarOrders .done PUnit.unit count) (scalarOrders .done PUnit.unit count) := by
  induction count generalizing first with
  | zero => exact Projection.AnnotationMap.ordered_refl .done PUnit.unit PUnit.unit
  | succ count ih =>
      apply Projection.AnnotationMap.ordered_sender
      intro q
      apply Projection.AnnotationMap.ordered_challenge
      · exact fun _ _ h => h
      · intro r
        exact ih id

/-- The exact production projection preserves every authenticated masked input order. -/
theorem whirProjection_ordered (ι : K →+* E) {n : ℕ} (s : Whir.Schedule K n)
    (sec : Erased (Whir.SecurityParameters s)) (decoders : Whir.DecoderFamily (E := E) s)
    (correct : Whir.DecoderFamily.Correct ι s decoders sec.out) (valid : s.Valid ι sec.out)
    (count : ℕ) (combine : E → Whir.Quadratic E → Whir.Quadratic E) :
    (whirProjectionMap ι s sec decoders correct valid count combine).Ordered
      (whirWireOrders s) (openingOrders s) := by
  induction s generalizing count combine with
  | last lanes tail enc queries =>
      apply Projection.AnnotationMap.ordered_challenge
      · exact fun _ _ h => h
      · intro lam
        apply foldProjection_ordered
        intro residual
        apply Projection.AnnotationMap.ordered_sender
        intro candidate
        apply Projection.AnnotationMap.ordered_challenge
        · exact fun _ _ h => h
        · intro xs
          apply Projection.AnnotationMap.ordered_challenge
          · exact fun _ _ h => h
          · intro r
            exact closingProjection_ordered tail (2 ^ (tail + enc.rate)) queries _ tail
  | more lanes enc queries rest ih =>
      apply Projection.AnnotationMap.ordered_challenge
      · exact fun _ _ h => h
      · intro lam
        apply foldProjection_ordered
        intro residual
        apply Projection.AnnotationMap.ordered_oracle
        apply Projection.AnnotationMap.ordered_challenge
        · exact fun _ _ h => h
        · intro z
          apply Projection.AnnotationMap.ordered_sender
          intro answer
          apply Projection.AnnotationMap.ordered_read
          intro ood
          apply Projection.AnnotationMap.ordered_challenge
          · exact fun _ _ h => h
          · intro xs
            exact ih _ _ _ _ _ _

/-- Normalized scalar rounds preserve the suffix's typed message relations. -/
def roundOrders {rest : Protocol} (suffix : Presentation rest) (orders : MessageOrders suffix.coin) :
    (count : ℕ) → MessageOrders (whirRounds suffix count).coin
  | 0 => orders
  | count + 1 => fun _ => roundOrders suffix orders count

/-- Production's normalized opening retains each Merkle mask and every public nonce. -/
def whirOrders : {n : ℕ} → (s : Whir.Schedule K n) → MessageOrders (whirPresentation s).coin
  | _, .last lanes tail _ _ => roundOrders _
      (fun _ _ _ => roundOrders .done PUnit.unit tail) lanes
  | _, @Whir.Schedule.more _ tail lanes encoding queries rest =>
      roundOrders (.sender quadraticEvents fun _ => .merkle (extensionLayout rest)
        (.challenge id (fun _ => rfl) (vectorDraw tail)
          (.sender (fun value => fieldEvents ![value]) (fun _ =>
            .sender quadraticEvents fun _ =>
              .grind 17 (.challenge id (fun _ => rfl) (queryDraw queries (tail + encoding.rate))
                (whirWirePresentation rest))))))
        (fun _ => (oracleOrder rest, fun _ _ _ => whirOrders rest)) lanes

/-- Encoded fold normalization preserves the actual suffix order under every public quadratic. -/
theorem normalizedFolds_ordered {vars : ℕ} (enc : Whir.Encoding K vars) (ι : K →+* E)
    (sec : Erased Whir.LevelSecurity) (contract : Whir.EncodingContract enc ι) (valid : sec.out.Valid enc)
    (decoders : (lanes : ℕ) → Whir.ListDecoder (E := E) enc lanes)
    (correct : ∀ lanes, (decoders lanes).Correct ι (Whir.radius enc sec.out) (Whir.listBound enc sec.out))
    {rest : Protocol} {suffix : Presentation rest} {coin : PublicCoin rest} {schemas : BadSchemas coin}
    (after : NormalizedSchemas suffix coin schemas)
    (sourceOrders : MessageOrders suffix.coin) (targetOrders : MessageOrders coin)
    (ordered : after.map.Ordered sourceOrders targetOrders) (lanes : ℕ) :
    (normalizedFolds enc ι sec contract valid decoders correct after lanes).map.Ordered
      (roundOrders suffix sourceOrders lanes) (scalarOrders coin targetOrders lanes) := by
  induction lanes with
  | zero => exact ordered
  | succ lanes ih =>
      apply NormalizationMap.ordered_sender
      intro q
      exact NormalizationMap.ordered_challenge _ _ _ _ ih

/-- Normalized closing rounds preserve their accumulated authenticated history. -/
theorem normalizedClosing_ordered (n columns queries count : ℕ) :
    (normalizedClosing n columns queries count).map.Ordered
      (roundOrders .done PUnit.unit count) (scalarOrders .done PUnit.unit count) := by
  induction count with
  | zero => exact NormalizationMap.ordered_done
  | succ count ih =>
      apply NormalizationMap.ordered_sender
      intro q
      exact NormalizationMap.ordered_challenge _ _ _ _ ih

/-- Grinding reads and retained Merkle messages preserve the wire opening's mask order. -/
theorem normalizedWhir_ordered (ι : K →+* E) {n : ℕ} (s : Whir.Schedule K n)
    (sec : Erased (Whir.SecurityParameters s)) (decoders : Whir.DecoderFamily (E := E) s)
    (correct : Whir.DecoderFamily.Correct ι s decoders sec.out) (valid : s.Valid ι sec.out)
    (count : ℕ) :
    (normalizedWhir ι s sec decoders correct valid count).map.Ordered (whirOrders s) (whirWireOrders s) := by
  induction s generalizing count with
  | last lanes tail enc queries =>
      apply NormalizationMap.ordered_challenge
      apply normalizedFolds_ordered
      apply NormalizationMap.ordered_sender
      intro residual
      apply NormalizationMap.ordered_sender
      intro candidate
      apply NormalizationMap.ordered_grind
      apply NormalizationMap.ordered_challenge
      apply NormalizationMap.ordered_challenge
      exact normalizedClosing_ordered tail (2 ^ (tail + enc.rate)) queries tail
  | more lanes enc queries rest ih =>
      apply NormalizationMap.ordered_challenge
      apply normalizedFolds_ordered
      apply NormalizationMap.ordered_sender
      intro residual
      apply NormalizationMap.ordered_merkle
      apply NormalizationMap.ordered_challenge
      apply NormalizationMap.ordered_sender
      intro answer
      apply NormalizationMap.ordered_sender
      intro ood
      apply NormalizationMap.ordered_grind
      apply NormalizationMap.ordered_challenge
      exact ih _ _ _ _ _

/-- The exact production opening annotation preserves every consistent revealed-column extension. -/
theorem whirAnnotation_ordered (ι : K →+* E) {n : ℕ} (s : Whir.Schedule K n)
    (sec : Erased (Whir.SecurityParameters s)) (decoders : Whir.DecoderFamily (E := E) s)
    (correct : Whir.DecoderFamily.Correct ι s decoders sec.out) (valid : s.Valid ι sec.out)
    (small large : Whir.oracleMessage K s) (masks : oracleOrder s small large)
    (claims : List (Whir.Claim E n)) (decoder : Whir.InitialDecoder s)
    (decoderCorrect : Whir.InitialDecoder.Correct decoder sec.out)
    (count : ℕ) (length : claims.length ≤ count) :
    BadAnnotation.Ordered (whirPresentation s).coin (whirSchemas ι s sec decoders correct valid count)
      (whirOrders s) _ _
      (whirAnnotation ι s sec decoders correct valid small claims decoder decoderCorrect count length)
      (whirAnnotation ι s sec decoders correct valid large claims decoder decoderCorrect count length) := by
  have ideal := opening_ordered ι s sec decoders correct valid small large masks claims decoder decoderCorrect count length
  have wire := Projection.AnnotationMap.Ordered.annotation
    (whirProjectionMap ι s sec decoders correct valid count (fun _ => id))
    (whirWireOrders s) (openingOrders s)
    (whirProjection_ordered ι s sec decoders correct valid count (fun _ => id))
    _ _ _ _ ideal
  have normalized := NormalizationMap.Ordered.annotation
    (normalizedWhir ι s sec decoders correct valid count).map
    (whirOrders s) (whirWireOrders s)
    (normalizedWhir_ordered ι s sec decoders correct valid count) _ _ _ _ wire
  exact normalized

end LeanVmSecurity.Compiled

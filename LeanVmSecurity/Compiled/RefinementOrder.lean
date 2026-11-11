/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.RefinementNormalization
public import LeanVmSecurity.Compose.WitnessOrder

/-! Order preservation for the executable projection and normalization maps. -/

set_option smartUnfolding true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- A projection map preserves the given oracle-message orders on its actual annotations. -/
def Projection.AnnotationMap.Ordered {source target : Protocol}
    {projection : Projection source target} {sourceCoin : PublicCoin source} {targetCoin : PublicCoin target}
    {sourceSchemas : BadSchemas sourceCoin} {targetSchemas : BadSchemas targetCoin}
    (map : Projection.AnnotationMap projection sourceCoin targetCoin sourceSchemas targetSchemas)
    (sourceOrders : MessageOrders sourceCoin) (targetOrders : MessageOrders targetCoin) : Prop :=
  ∀ (left right : Erased ((state : KnowledgeState) × RoundExtractor target.tree state))
    (small : BadAnnotation targetCoin targetSchemas left.out.2)
    (large : BadAnnotation targetCoin targetSchemas right.out.2),
    BadAnnotation.Ordered targetCoin targetSchemas targetOrders left.out.2 right.out.2 small large →
      BadAnnotation.Ordered sourceCoin sourceSchemas sourceOrders _ _
        (map.erasedAnnotation left small) (map.erasedAnnotation right large)

/-- Order preservation also holds for the concrete extractor-facing projection API. -/
theorem Projection.AnnotationMap.Ordered.annotation {source target : Protocol}
    {projection : Projection source target} {sourceCoin : PublicCoin source} {targetCoin : PublicCoin target}
    {sourceSchemas : BadSchemas sourceCoin} {targetSchemas : BadSchemas targetCoin}
    (map : Projection.AnnotationMap projection sourceCoin targetCoin sourceSchemas targetSchemas)
    (sourceOrders : MessageOrders sourceCoin) (targetOrders : MessageOrders targetCoin)
    (preserves : map.Ordered sourceOrders targetOrders)
    {leftState rightState : KnowledgeState}
    (left : RoundExtractor target.tree leftState) (right : RoundExtractor target.tree rightState)
    (small : BadAnnotation targetCoin targetSchemas left) (large : BadAnnotation targetCoin targetSchemas right)
    (ordered : BadAnnotation.Ordered targetCoin targetSchemas targetOrders left right small large) :
    BadAnnotation.Ordered sourceCoin sourceSchemas sourceOrders _ _
      (map.annotation left small) (map.annotation right large) := by
  let l : Erased ((state : KnowledgeState) × RoundExtractor target.tree state) := Erased.mk ⟨leftState, left⟩
  let r : Erased ((state : KnowledgeState) × RoundExtractor target.tree state) := Erased.mk ⟨rightState, right⟩
  have indexed := BadAnnotation.Ordered.cast targetCoin targetSchemas targetOrders
    ⟨leftState, left⟩ ⟨rightState, right⟩ _ _ (Erased.out_mk _).symm (Erased.out_mk _).symm
    small large ordered
  have result := preserves (Erased.mk ⟨leftState, left⟩) (Erased.mk ⟨rightState, right⟩) _ _ indexed
  exact BadAnnotation.Ordered.cast sourceCoin sourceSchemas sourceOrders
    ⟨l.out.1, projection.extractor l.out.2⟩
    ⟨r.out.1, projection.extractor r.out.2⟩
    ⟨leftState, projection.extractor left⟩ ⟨rightState, projection.extractor right⟩
    (congrArg (fun pair : (state : KnowledgeState) × RoundExtractor target.tree state =>
      (⟨pair.1, projection.extractor pair.2⟩ : (state : KnowledgeState) × RoundExtractor source.tree state)) (Erased.out_mk _))
    (congrArg (fun pair : (state : KnowledgeState) × RoundExtractor target.tree state =>
      (⟨pair.1, projection.extractor pair.2⟩ : (state : KnowledgeState) × RoundExtractor source.tree state)) (Erased.out_mk _)) _ _ result


/-- Identity schema transport preserves every oracle-message order. -/
theorem Projection.AnnotationMap.ordered_refl {protocol : Protocol}
    (coin : PublicCoin protocol) (schemas : BadSchemas coin) (orders : MessageOrders coin) :
    (Projection.AnnotationMap.refl (firstSchemas := schemas) ⟨rfl, HEq.rfl⟩).Ordered orders orders := by
  intro left right small large ordered
  exact ordered

/-- Public reads preserve the order proved for each continuation. -/
theorem Projection.AnnotationMap.ordered_read {Moves : Type} [DecidableEq Moves]
    {source : Moves → Protocol} {target : Protocol}
    {next : (move : Moves) → Projection (source move) target}
    {sourceCoin : (move : Moves) → PublicCoin (source move)} {targetCoin : PublicCoin target}
    {sourceSchemas : (move : Moves) → BadSchemas (sourceCoin move)} {targetSchemas : BadSchemas targetCoin}
    (maps : ∀ move, Projection.AnnotationMap (next move) (sourceCoin move) targetCoin
      (sourceSchemas move) targetSchemas)
    (sourceOrders : ∀ move, MessageOrders (sourceCoin move)) (targetOrders : MessageOrders targetCoin)
    (ordered : ∀ move, (maps move).Ordered (sourceOrders move) targetOrders) :
    (Projection.AnnotationMap.read maps).Ordered sourceOrders targetOrders := by
  intro left right small large relation move
  exact ordered move left right small large relation

/-- A shared public message map selects ordered continuations on both sides. -/
theorem Projection.AnnotationMap.ordered_sender {Wire Moves : Type} [DecidableEq Wire] [DecidableEq Moves]
    {source : Wire → Protocol} {target : Moves → Protocol}
    {map : Wire → Moves} {next : (wire : Wire) → Projection (source wire) (target (map wire))}
    {sourceCoin : (wire : Wire) → PublicCoin (source wire)} {targetCoin : (move : Moves) → PublicCoin (target move)}
    {sourceSchemas : (wire : Wire) → BadSchemas (sourceCoin wire)}
    {targetSchemas : (move : Moves) → BadSchemas (targetCoin move)}
    (maps : ∀ wire, Projection.AnnotationMap (next wire) (sourceCoin wire) (targetCoin (map wire))
      (sourceSchemas wire) (targetSchemas (map wire)))
    (sourceOrders : ∀ wire, MessageOrders (sourceCoin wire))
    (targetOrders : ∀ move, MessageOrders (targetCoin move))
    (ordered : ∀ wire, (maps wire).Ordered (sourceOrders wire) (targetOrders (map wire))) :
    (Projection.AnnotationMap.sender maps).Ordered sourceOrders targetOrders := by
  intro left right small large relation wire
  exact Projection.AnnotationMap.Ordered.annotation _ _ _ (ordered wire)
    (left.out.2 (map wire)).2.2 (right.out.2 (map wire)).2.2
    (small (map wire)) (large (map wire)) (relation (map wire))

/-- Shared draws preserve local input order and continue at the same answer. -/
theorem Projection.AnnotationMap.ordered_challenge {Challenge : Type} [sampler : SampleableType Challenge]
    {source target : Protocol} {next : (r : Challenge) → Projection source target}
    {sourceCoin : PublicCoin source} {targetCoin : PublicCoin target}
    {sourceSchema : @BadSchema Challenge sampler} {targetSchema : @BadSchema Challenge sampler}
    {sourceSchemas : BadSchemas sourceCoin} {targetSchemas : BadSchemas targetCoin}
    (schemaMap : SchemaMap sourceSchema targetSchema)
    (maps : ∀ r, Projection.AnnotationMap (next r) sourceCoin targetCoin sourceSchemas targetSchemas)
    (sourceOrders : MessageOrders sourceCoin) (targetOrders : MessageOrders targetCoin)
    (inputOrdered : ∀ small large, targetSchema.MaskLE small large →
      sourceSchema.MaskLE (schemaMap.input small) (schemaMap.input large))
    (ordered : ∀ r, (maps r).Ordered sourceOrders targetOrders) :
    (Projection.AnnotationMap.challenge schemaMap maps).Ordered sourceOrders targetOrders := by
  intro left right small large relation
  constructor
  · exact inputOrdered _ _ relation.1
  · intro r
    exact Projection.AnnotationMap.Ordered.annotation _ _ _ (ordered r)
      (left.out.2 r).2.2 (right.out.2 r).2.2 (small.2.2 r) (large.2.2 r) (relation.2 r)

/-- Oracle projection retains any message relation respected by the suffix. -/
theorem Projection.AnnotationMap.ordered_oracle {Messages : Type} [DecidableEq Messages]
    {interface : OracleInterface Messages} {source target : Protocol} {next : Projection source target}
    {sourceCoin : PublicCoin source} {targetCoin : PublicCoin target}
    {sourceSchemas : BadSchemas sourceCoin} {targetSchemas : BadSchemas targetCoin}
    (map : Projection.AnnotationMap next sourceCoin targetCoin sourceSchemas targetSchemas)
    (relation : Messages → Messages → Prop)
    (sourceOrders : MessageOrders sourceCoin) (targetOrders : MessageOrders targetCoin)
    (ordered : map.Ordered sourceOrders targetOrders) :
    (Projection.AnnotationMap.oracle (interface := interface) map).Ordered
      (relation, sourceOrders) (relation, targetOrders) := by
  intro left right small large related a b words
  exact Projection.AnnotationMap.Ordered.annotation _ _ _ ordered
    (left.out.2 a).2.2 (right.out.2 b).2.2 (small a) (large b) (related a b words)

/-- Normalization preserves message orders on the executable annotation data. -/
def NormalizationMap.Ordered {original : Protocol} {presentation : Presentation original}
    {coin : PublicCoin original} {schemas : BadSchemas presentation.coin} {target : BadSchemas coin}
    (map : NormalizationMap presentation coin schemas target)
    (sourceOrders : MessageOrders presentation.coin) (targetOrders : MessageOrders coin) : Prop :=
  ∀ (left right : Erased ((state : KnowledgeState) × RoundExtractor original.tree state))
    (small : BadAnnotation coin target left.out.2) (large : BadAnnotation coin target right.out.2),
    BadAnnotation.Ordered coin target targetOrders left.out.2 right.out.2 small large →
      BadAnnotation.Ordered presentation.coin schemas sourceOrders _ _
        (map.erasedAnnotation left small) (map.erasedAnnotation right large)

/-- The extractor-facing normalization API preserves the proved input orders. -/
theorem NormalizationMap.Ordered.annotation {original : Protocol} {presentation : Presentation original}
    {coin : PublicCoin original} {schemas : BadSchemas presentation.coin} {target : BadSchemas coin}
    (map : NormalizationMap presentation coin schemas target)
    (sourceOrders : MessageOrders presentation.coin) (targetOrders : MessageOrders coin)
    (preserves : map.Ordered sourceOrders targetOrders)
    {leftState rightState : KnowledgeState}
    (left : RoundExtractor original.tree leftState) (right : RoundExtractor original.tree rightState)
    (small : BadAnnotation coin target left) (large : BadAnnotation coin target right)
    (ordered : BadAnnotation.Ordered coin target targetOrders left right small large) :
    BadAnnotation.Ordered presentation.coin schemas sourceOrders _ _
      (map.annotation left small) (map.annotation right large) := by
  let l : Erased ((state : KnowledgeState) × RoundExtractor original.tree state) := Erased.mk ⟨leftState, left⟩
  let r : Erased ((state : KnowledgeState) × RoundExtractor original.tree state) := Erased.mk ⟨rightState, right⟩
  have indexed := BadAnnotation.Ordered.cast coin target targetOrders
    ⟨leftState, left⟩ ⟨rightState, right⟩ _ _ (Erased.out_mk _).symm (Erased.out_mk _).symm
    small large ordered
  have result := preserves (Erased.mk ⟨leftState, left⟩) (Erased.mk ⟨rightState, right⟩) _ _ indexed
  exact BadAnnotation.Ordered.cast presentation.coin schemas sourceOrders
    ⟨l.out.1, presentation.extractor l.out.2⟩
    ⟨r.out.1, presentation.extractor r.out.2⟩
    ⟨leftState, presentation.extractor left⟩ ⟨rightState, presentation.extractor right⟩
    (congrArg (fun pair : (state : KnowledgeState) × RoundExtractor original.tree state =>
      (⟨pair.1, presentation.extractor pair.2⟩ : (state : KnowledgeState) × RoundExtractor presentation.protocol.tree state)) (Erased.out_mk _))
    (congrArg (fun pair : (state : KnowledgeState) × RoundExtractor original.tree state =>
      (⟨pair.1, presentation.extractor pair.2⟩ : (state : KnowledgeState) × RoundExtractor presentation.protocol.tree state)) (Erased.out_mk _)) _ _ result


/-- Empty normalization has no input orders to check. -/
theorem NormalizationMap.ordered_done : NormalizationMap.done.Ordered PUnit.unit PUnit.unit := by
  intro left right small large ordered
  trivial

/-- Public messages preserve normalization order in each selected continuation. -/
theorem NormalizationMap.ordered_sender {Moves : Type} [DecidableEq Moves] {rest : Moves → Protocol}
    {next : (move : Moves) → Presentation (rest move)} {coin : (move : Moves) → PublicCoin (rest move)}
    (encode : Moves → List Transcript.Event)
    {schemas : (move : Moves) → BadSchemas (next move).coin}
    {target : (move : Moves) → BadSchemas (coin move)}
    (maps : ∀ move, NormalizationMap (next move) (coin move) (schemas move) (target move))
    (sourceOrders : ∀ move, MessageOrders (next move).coin) (targetOrders : ∀ move, MessageOrders (coin move))
    (ordered : ∀ move, (maps move).Ordered (sourceOrders move) (targetOrders move)) :
    (NormalizationMap.sender encode maps).Ordered sourceOrders targetOrders := by
  intro left right small large relation move
  exact NormalizationMap.Ordered.annotation _ _ _ (ordered move)
    (left.out.2 move).2.2 (right.out.2 move).2.2 (small move) (large move) (relation move)

/-- Retaining a Merkle oracle preserves its relation on typed masked messages. -/
theorem NormalizationMap.ordered_merkle {Messages : Type} [DecidableEq Messages]
    {interface : OracleInterface Messages} {rest : Protocol} {next : Presentation rest}
    {coin : PublicCoin rest} (layout : LeafLayout Messages) {schemas : BadSchemas next.coin}
    {target : BadSchemas coin} (map : NormalizationMap next coin schemas target)
    (relation : Messages → Messages → Prop)
    (sourceOrders : MessageOrders next.coin) (targetOrders : MessageOrders coin)
    (ordered : map.Ordered sourceOrders targetOrders) :
    (NormalizationMap.merkle (interface := interface) layout map).Ordered
      (relation, sourceOrders) (relation, targetOrders) := by
  intro left right small large related a b words
  exact NormalizationMap.Ordered.annotation _ _ _ ordered
    (left.out.2 a).2.2 (right.out.2 b).2.2 (small a) (large b) (related a b words)

/-- Grinding adds a shared public nonce without changing annotation inputs. -/
theorem NormalizationMap.ordered_grind {rest : Protocol} {next : Presentation rest}
    {coin : PublicCoin rest} (bits : ℕ) {schemas : BadSchemas next.coin} {target : BadSchemas coin}
    (map : NormalizationMap next coin schemas target)
    (sourceOrders : MessageOrders next.coin) (targetOrders : MessageOrders coin)
    (ordered : map.Ordered sourceOrders targetOrders) :
    (NormalizationMap.grind bits map).Ordered (fun _ => sourceOrders) targetOrders := by
  intro left right small large related nonce
  exact ordered left right small large related

set_option smartUnfolding false in
/-- Identity challenge normalization preserves ordered local inputs and common answers. -/
theorem NormalizationMap.ordered_challenge {Challenge : Type} [sampler : SampleableType Challenge]
    {rest : Protocol} {next : Presentation rest} {coin : PublicCoin rest} (draw : Draw Challenge)
    {schema : @BadSchema Challenge sampler} {schemas : BadSchemas next.coin} {target : BadSchemas coin}
    (map : NormalizationMap next coin schemas target)
    (sourceOrders : MessageOrders next.coin) (targetOrders : MessageOrders coin)
    (ordered : map.Ordered sourceOrders targetOrders) :
    NormalizationMap.Ordered (presentation := @Presentation.challenge Challenge Challenge sampler (fun _ => rest) rest
      id (fun _ => rfl) draw next)
      (coin := .challenge coin) (schemas := (schema, schemas)) (target := (schema, target))
      (NormalizationMap.challenge draw (SchemaMap.refl schema) map)
      sourceOrders targetOrders := by
  intro left right small large related
  constructor
  · exact related.1
  · intro r
    exact NormalizationMap.Ordered.annotation _ _ _ ordered
      (left.out.2 r).2.2 (right.out.2 r).2.2 (small.2.2 r) (large.2.2 r) (related.2 r)

end LeanVmSecurity.Compiled

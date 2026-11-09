/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.RefinementProjection

/-! Executable annotations through identity-challenge normalization. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- A structural normalization computes local inputs after inserting only public reads. -/
structure NormalizationMap {original : Protocol} (presentation : Presentation original)
    (coin : PublicCoin original) (schemas : BadSchemas presentation.coin) (target : BadSchemas coin) where
  /-- The authored annotation computes the normalized inputs and escape containments. -/
  erasedAnnotation : (extractor : Erased ((state : KnowledgeState) × RoundExtractor original.tree state)) →
    BadAnnotation coin target extractor.out.2 →
    BadAnnotation presentation.coin schemas (presentation.extractor extractor.out.2)

/-- Normalization transports data with the extractor confined to an erased index. -/
@[macro_inline] def NormalizationMap.annotation {original : Protocol} {presentation : Presentation original}
    {coin : PublicCoin original} {schemas : BadSchemas presentation.coin} {target : BadSchemas coin}
    (map : NormalizationMap presentation coin schemas target)
    {state : KnowledgeState} (extractor : RoundExtractor original.tree state)
    (annotation : BadAnnotation coin target extractor) :
    BadAnnotation presentation.coin schemas (presentation.extractor extractor) := by
  have result := map.erasedAnnotation (Erased.mk ⟨state, extractor⟩)
    (by rw [Erased.out_mk]; exact annotation)
  rw [Erased.out_mk] at result
  exact result

/-- Empty protocols retain the empty annotation. -/
def NormalizationMap.done : NormalizationMap .done .done PUnit.unit PUnit.unit :=
  ⟨fun _ _ => PUnit.unit⟩
/-- Public messages retain their typed data. -/
def NormalizationMap.sender {Moves : Type} [DecidableEq Moves] {rest : Moves → Protocol}
      {next : (move : Moves) → Presentation (rest move)} {coin : (move : Moves) → PublicCoin (rest move)}
      (encode : Moves → List Transcript.Event)
      {schemas : (move : Moves) → BadSchemas (next move).coin}
      {target : (move : Moves) → BadSchemas (coin move)}
      (maps : ∀ move, NormalizationMap (next move) (coin move) (schemas move) (target move)) :
      NormalizationMap (.sender encode next) (.sender coin) schemas target :=
  ⟨fun extractor annotation move => by
    have result := (maps move).erasedAnnotation
      (Erased.mk ⟨(extractor.out.2 move).1, (extractor.out.2 move).2.2⟩)
      (by rw [Erased.out_mk]; exact annotation move)
    rw [Erased.out_mk] at result
    exact result⟩
/-- Retained Merkle words remain authenticated oracle messages. -/
def NormalizationMap.merkle {Messages : Type} [DecidableEq Messages] {interface : OracleInterface Messages}
      {rest : Protocol} {next : Presentation rest} {coin : PublicCoin rest}
      (layout : LeafLayout Messages) {schemas : BadSchemas next.coin} {target : BadSchemas coin}
      (map : NormalizationMap next coin schemas target) :
      NormalizationMap (.merkle (interface := interface) layout next) (.oracle coin) schemas target :=
  ⟨fun extractor annotation word => by
    have result := map.erasedAnnotation
      (Erased.mk ⟨(extractor.out.2 word).1, (extractor.out.2 word).2.2⟩)
      (by rw [Erased.out_mk]; exact annotation word)
    rw [Erased.out_mk] at result
    exact result⟩
/-- Grinding introduces a public read before the same annotation. -/
def NormalizationMap.grind {rest : Protocol} {next : Presentation rest} {coin : PublicCoin rest} (bits : ℕ)
      {schemas : BadSchemas next.coin} {target : BadSchemas coin}
      (map : NormalizationMap next coin schemas target) :
      NormalizationMap (.grind bits next) coin (fun _ => schemas) target :=
  ⟨fun extractor annotation _ => map.erasedAnnotation extractor annotation⟩
/-- Shared scalar or vector draws preserve the authored bad event. -/
def NormalizationMap.challenge {Challenge : Type} [sampler : SampleableType Challenge] {rest : Protocol} {next : Presentation rest}
      {coin : PublicCoin rest} (draw : Draw Challenge)
      {schema : @BadSchema Challenge sampler} {targetSchema : @BadSchema Challenge sampler}
      {schemas : BadSchemas next.coin} {target : BadSchemas coin}
      (schemaMap : SchemaMap schema targetSchema)
      (map : NormalizationMap next coin schemas target) :
      NormalizationMap (@Presentation.challenge Challenge Challenge sampler (fun _ => rest) rest
        id (fun _ => rfl) draw next) (@PublicCoin.challenge Challenge sampler rest coin)
        (schema, schemas) (targetSchema, target) :=
  ⟨fun extractor annotation =>
    ⟨schemaMap.input annotation.1,
      (fun r algebraic escape => schemaMap.contains annotation.1 r
        (annotation.2.1 r (schemaMap.algebraic algebraic) escape)),
      fun r => by
        have result := map.erasedAnnotation
          (Erased.mk ⟨(extractor.out.2 r).1, (extractor.out.2 r).2.2⟩)
          (by rw [Erased.out_mk]; exact annotation.2.2 r)
        rw [Erased.out_mk] at result
        exact result⟩⟩

/-- Normalized schemas carry their executable transport from authored local events. -/
structure NormalizedSchemas {original : Protocol} (presentation : Presentation original)
    (coin : PublicCoin original) (target : BadSchemas coin) where
  /-- Schemas for the actual normalized public syntax. -/
  schemas : BadSchemas presentation.coin
  /-- The authored annotation computes the normalized local inputs. -/
  map : NormalizationMap presentation coin schemas target

/-- An empty suffix has an empty schema tree. -/
def NormalizedSchemas.done : NormalizedSchemas .done .done PUnit.unit := ⟨PUnit.unit, .done⟩

/-- Public prover data select the matching schema continuation. -/
def NormalizedSchemas.sender {Moves : Type} [DecidableEq Moves] {rest : Moves → Protocol}
    {next : (move : Moves) → Presentation (rest move)} {coin : (move : Moves) → PublicCoin (rest move)}
    (encode : Moves → List Transcript.Event) {target : (move : Moves) → BadSchemas (coin move)}
    (after : ∀ move, NormalizedSchemas (next move) (coin move) (target move)) :
    NormalizedSchemas (.sender encode next) (.sender coin) target :=
  ⟨fun move => (after move).schemas, .sender encode fun move => (after move).map⟩

/-- Keccak commitments retain the authored oracle's masked messages. -/
def NormalizedSchemas.merkle {Messages : Type} [DecidableEq Messages]
    {interface : OracleInterface Messages} {rest : Protocol} {next : Presentation rest}
    {coin : PublicCoin rest} (layout : LeafLayout Messages) {target : BadSchemas coin}
    (after : NormalizedSchemas next coin target) :
    NormalizedSchemas (.merkle (interface := interface) layout next) (.oracle coin) target :=
  ⟨after.schemas, .merkle layout after.map⟩

/-- Grinding contributes no algebraic challenge. -/
def NormalizedSchemas.grind {rest : Protocol} {next : Presentation rest} {coin : PublicCoin rest}
    (bits : ℕ) {target : BadSchemas coin} (after : NormalizedSchemas next coin target) :
    NormalizedSchemas (.grind bits next) coin target := ⟨fun _ => after.schemas, .grind bits after.map⟩

/-- Typed identity challenges retain the same schema and fixed continuation. -/
def NormalizedSchemas.challenge {Challenge : Type} [SampleableType Challenge]
    {rest : Protocol} {next : Presentation rest} {coin : PublicCoin rest}
    (draw : Draw Challenge) (schema : BadSchema Challenge) {target : BadSchemas coin}
    (after : NormalizedSchemas next coin target) :
    NormalizedSchemas (.challenge id (fun _ => rfl) draw next) (.challenge coin) (schema, target) :=
  ⟨(schema, after.schemas), .challenge draw (.refl schema) after.map⟩

end LeanVmSecurity.Compiled

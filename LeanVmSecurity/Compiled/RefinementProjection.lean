/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.RefinementAppend

/-! Executable refinement maps along causal public-coin projections. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- A schema map transports the actual runtime input and contains the target's algebraic event. -/
structure SchemaMap {Challenge : Type} [SampleableType Challenge]
    (source : BadSchema Challenge) (target : BadSchema Challenge) where
  /-- Runtime input transport. -/
  input : target.Input → source.Input
  /-- Algebraic source keys are algebraic target keys. -/
  algebraic : source.isQuery = false → target.isQuery = false
  /-- The source checker contains the transported target event. -/
  contains : ∀ data r, target.Bad data r → source.Bad (input data) r

/-- A schema retains its input, classifier and exact event under identity transport. -/
def SchemaMap.refl {Challenge : Type} [SampleableType Challenge] (schema : BadSchema Challenge) :
    SchemaMap schema schema := ⟨id, id, fun _ _ bad => bad⟩

/-- Equal public syntax and schemas need only proof transport of their annotations. -/
structure CoinSchemaEq {protocol : Protocol} (first second : PublicCoin protocol)
    (firstSchemas : BadSchemas first) (secondSchemas : BadSchemas second) : Type where
  /-- Public-coin syntax agrees, including the uniform samplers. -/
  coin : first = second
  /-- The typed schema trees agree. -/
  schemas : HEq firstSchemas secondSchemas

/-- A projection transport computes local inputs and proves every retained escape containment. -/
structure Projection.AnnotationMap {source target : Protocol} (projection : Projection source target)
    (sourceCoin : PublicCoin source) (targetCoin : PublicCoin target)
    (sourceSchemas : BadSchemas sourceCoin) (targetSchemas : BadSchemas targetCoin) where
  /-- Pull an executable target annotation back to the source prefix. -/
  erasedAnnotation : (extractor : Erased ((state : KnowledgeState) × RoundExtractor target.tree state)) →
    BadAnnotation targetCoin targetSchemas extractor.out.2 →
    BadAnnotation sourceCoin sourceSchemas (projection.extractor extractor.out.2)

/-- Projection maps transport data with the extractor confined to an erased index. -/
@[macro_inline] def Projection.AnnotationMap.annotation {source target : Protocol}
    {projection : Projection source target} {sourceCoin : PublicCoin source} {targetCoin : PublicCoin target}
    {sourceSchemas : BadSchemas sourceCoin} {targetSchemas : BadSchemas targetCoin}
    (map : Projection.AnnotationMap projection sourceCoin targetCoin sourceSchemas targetSchemas)
    {state : KnowledgeState} (extractor : RoundExtractor target.tree state)
    (annotation : BadAnnotation targetCoin targetSchemas extractor) :
    BadAnnotation sourceCoin sourceSchemas (projection.extractor extractor) := by
  have result := map.erasedAnnotation (Erased.mk ⟨state, extractor⟩)
    (by rw [Erased.out_mk]; exact annotation)
  rw [Erased.out_mk] at result
  exact result

/-- Equal typed schema trees transport the same executable annotation. -/
@[macro_inline] def CoinSchemaEq.annotation {protocol : Protocol} {first second : PublicCoin protocol}
    {firstSchemas : BadSchemas first} {secondSchemas : BadSchemas second}
    (same : CoinSchemaEq first second firstSchemas secondSchemas)
    {state : KnowledgeState} (extractor : RoundExtractor protocol.tree state)
    (annotation : BadAnnotation second secondSchemas extractor) : BadAnnotation first firstSchemas extractor := by
  obtain ⟨coin, schemas⟩ := same
  cases coin
  cases eq_of_heq schemas
  exact annotation

/-- Identity projections retain the exact schema tree. -/
def Projection.AnnotationMap.refl {protocol : Protocol} {first second : PublicCoin protocol}
      {firstSchemas : BadSchemas first} {secondSchemas : BadSchemas second}
      (same : CoinSchemaEq first second firstSchemas secondSchemas) :
      Projection.AnnotationMap (.refl protocol) first second firstSchemas secondSchemas :=
  ⟨fun extractor annotation => same.annotation extractor.out.2 annotation⟩
/-- Extra public reads retain their parsed continuation. -/
def Projection.AnnotationMap.read {Moves : Type} [DecidableEq Moves] {source : Moves → Protocol} {target : Protocol}
      {next : (move : Moves) → Projection (source move) target}
      {sourceCoin : (move : Moves) → PublicCoin (source move)} {targetCoin : PublicCoin target}
      {sourceSchemas : (move : Moves) → BadSchemas (sourceCoin move)} {targetSchemas : BadSchemas targetCoin}
      (maps : ∀ move, Projection.AnnotationMap (next move) (sourceCoin move) targetCoin (sourceSchemas move) targetSchemas) :
      Projection.AnnotationMap (.read next) (.sender sourceCoin) targetCoin sourceSchemas targetSchemas :=
  ⟨fun extractor annotation move => (maps move).erasedAnnotation extractor annotation⟩
/-- Mapped public messages select the target annotation. -/
def Projection.AnnotationMap.sender {Wire Moves : Type} [DecidableEq Wire] [DecidableEq Moves] {source : Wire → Protocol} {target : Moves → Protocol}
      {map : Wire → Moves} {next : (wire : Wire) → Projection (source wire) (target (map wire))}
      {sourceCoin : (wire : Wire) → PublicCoin (source wire)} {targetCoin : (move : Moves) → PublicCoin (target move)}
      {sourceSchemas : (wire : Wire) → BadSchemas (sourceCoin wire)}
      {targetSchemas : (move : Moves) → BadSchemas (targetCoin move)}
      (maps : ∀ wire, Projection.AnnotationMap (next wire) (sourceCoin wire) (targetCoin (map wire))
        (sourceSchemas wire) (targetSchemas (map wire))) :
      Projection.AnnotationMap (.sender map next) (.sender sourceCoin) (.sender targetCoin) sourceSchemas targetSchemas :=
  ⟨fun extractor annotation move => by
    have result := (maps move).erasedAnnotation
      (Erased.mk ⟨(extractor.out.2 (map move)).1, (extractor.out.2 (map move)).2.2⟩)
      (by rw [Erased.out_mk]; exact annotation (map move))
    rw [Erased.out_mk] at result
    exact result⟩
/-- Shared verifier draws map local inputs and continue causally. -/
def Projection.AnnotationMap.challenge {Challenge : Type} [sampler : SampleableType Challenge] {source target : Protocol}
      {next : (r : Challenge) → Projection source target}
      {sourceCoin : PublicCoin source} {targetCoin : PublicCoin target}
      {sourceSchema : @BadSchema Challenge sampler} {targetSchema : @BadSchema Challenge sampler}
      {sourceSchemas : BadSchemas sourceCoin} {targetSchemas : BadSchemas targetCoin}
      (schemaMap : SchemaMap sourceSchema targetSchema)
      (maps : ∀ r, Projection.AnnotationMap (next r) sourceCoin targetCoin sourceSchemas targetSchemas) :
      Projection.AnnotationMap (.challenge next) (@PublicCoin.challenge Challenge sampler source sourceCoin)
        (@PublicCoin.challenge Challenge sampler target targetCoin)
        (sourceSchema, sourceSchemas) (targetSchema, targetSchemas) :=
  ⟨fun extractor annotation =>
    ⟨schemaMap.input annotation.1,
      (fun r algebraic escape => schemaMap.contains annotation.1 r
        (annotation.2.1 r (schemaMap.algebraic algebraic) escape)),
      fun r => by
        have result := (maps r).erasedAnnotation
          (Erased.mk ⟨(extractor.out.2 r).1, (extractor.out.2 r).2.2⟩)
          (by rw [Erased.out_mk]; exact annotation.2.2 r)
        rw [Erased.out_mk] at result
        exact result⟩⟩
/-- Oracle words retain their masks and interfaces. -/
def Projection.AnnotationMap.oracle {Messages : Type} [DecidableEq Messages] {interface : OracleInterface Messages} {source target : Protocol}
      {next : Projection source target} {sourceCoin : PublicCoin source} {targetCoin : PublicCoin target}
      {sourceSchemas : BadSchemas sourceCoin} {targetSchemas : BadSchemas targetCoin}
      (map : Projection.AnnotationMap next sourceCoin targetCoin sourceSchemas targetSchemas) :
      Projection.AnnotationMap (.oracle (interface := interface) next) (.oracle sourceCoin) (.oracle targetCoin)
        sourceSchemas targetSchemas :=
  ⟨fun extractor annotation word => by
    have result := map.erasedAnnotation
      (Erased.mk ⟨(extractor.out.2 word).1, (extractor.out.2 word).2.2⟩)
      (by rw [Erased.out_mk]; exact annotation word)
    rw [Erased.out_mk] at result
    exact result⟩


end LeanVmSecurity.Compiled

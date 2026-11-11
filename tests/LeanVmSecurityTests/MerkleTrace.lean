/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.AuthenticatedRandomOracle
public import LeanVmSecurityTests.WitnessHistory
public import LeanVmSecurity.Compiled.ComposedWitnessOrder
public import LeanVmSecurity.Compiled.RefinementOrder
public import VCVio.OracleComp.Constructions.SampleableType.Measure
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Chronological authentication regressions, including untagged leaf/pair overlap. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurityTests.MerkleTrace
open LeanVmSecurity LeanVmSecurity.Field Commit.RandomOracleTrace
open OracleComp OracleSpec Interaction.Oracle.Security
open scoped ENNReal

/-- One raw input type and one challenge type with small digest answers. -/
abbrev Toy := spec Nat (Fin 256) (fun _ : Unit => Fin 8)

/-- The challenge references digest seven; raw inputs carry no child digests. -/
def roots : References Nat Unit (Fin 256)
  | .inl _ => []
  | .inr _ => [7]

/-- A root fixed before its first preimage is charged as a late-preimage event. -/
theorem guessed_root_detected : Bad roots
    ([⟨.inl 10, (7 : Fin 256)⟩, ⟨.inr (), (3 : Fin 8)⟩] : QueryLog Toy) := by
  simp [Bad, Hit, roots, targets, returnedDigest]

/-- Two distinct hash inputs with the same response are charged as a collision. -/
theorem repeated_digest_detected : Bad roots
    ([⟨.inl 11, (7 : Fin 256)⟩, ⟨.inl 10, (7 : Fin 256)⟩] : QueryLog Toy) := by
  simp [Bad, Hit, roots, targets, returnedDigest]

/-- A preimage queried before its root is announced incurs no chronological failure. -/
theorem preimage_before_root_good : ¬ Bad roots
    ([⟨.inr (), (3 : Fin 8)⟩, ⟨.inl 10, (7 : Fin 256)⟩] : QueryLog Toy) := by
  simp [Bad, Hit, roots, targets, returnedDigest]

/-- Cached repeats leave the fresh trace unchanged rather than counting a false collision. -/
theorem cached_repeat : (handler (.inl 10 : Nat ⊕ Unit)).run
    ([⟨.inl 10, (7 : Fin 256)⟩] : QueryLog Toy) = pure ((7 : Fin 256), [⟨.inl 10, (7 : Fin 256)⟩]) := by
  simp only [handler, StateT.run_mk, Bcs.cacheOf_cons, QueryCache.cacheQuery_self]

/-- The reverse lookup is executable and ignores the challenge answer. -/
theorem recovers_preimage : lookup ([⟨.inr (), (3 : Fin 8)⟩, ⟨.inl 10, (7 : Fin 256)⟩] : QueryLog Toy) 7 = some 10 := rfl

/-- A query-bound theorem applies to arbitrary adaptive clients, not only fixed transcripts. -/
theorem adaptive_exception_bound {α : Type} (program : OracleComp Toy α) (queries : ℕ)
    (budget : IsTotalQueryBound program queries) :
    Pr{let result ← (simulateQ handler program).run []}[Bad roots result.2] ≤
      (2 * queries * queries : ℕ) / (256 : ℝ≥0∞) := by
  have width : ∀ query, (roots query).length ≤ 1 := by
    intro query
    cases query <;> simp only [roots, List.length_nil, List.length_cons] <;> omega
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat] using
    bad_probability_le roots 1 width program queries budget

/-- A zero digest supplies a concrete 32-byte test vector without hashing. -/
def zeroDigest : Commit.Digest := Vector.replicate 32 0

/-- Eight zero field words share the exact raw input of a pair of zero digests. -/
theorem untagged_overlap : Commit.leafBytes (List.replicate 8 (0 : K)) =
    Commit.operationBytes (.inr (zeroDigest, zeroDigest)) := by decide

/-- Even a query presented as a leaf contributes both possible child digests. -/
theorem leaf_input_records_children : Wire.merkleReferences
    (Commit.leafBytes (List.replicate 8 (0 : K))) = [zeroDigest, zeroDigest] := by
  rw [untagged_overlap, Wire.merkleReferences_pair]

/-- The same bytes are decoded as a leaf at a leaf stage. -/
theorem overlapping_leaf_decodes : Wire.decodeOperationInput .leaf
    (Commit.operationBytes (.inr (zeroDigest, zeroDigest))) =
      some (.inl (List.replicate 8 (0 : K))) := by
  rw [← untagged_overlap]
  exact Wire.decodeOperationInput_encode ⟨0, 0, .leaf⟩ (.inl _) rfl

/-- The same bytes are decoded as a child pair at a compression stage. -/
theorem overlapping_pair_decodes : Wire.decodeOperationInput .children
    (Commit.leafBytes (List.replicate 8 (0 : K))) = some (.inr (zeroDigest, zeroDigest)) := by
  rw [untagged_overlap]
  exact Wire.decodeOperationInput_encode ⟨0, 0, .children⟩ (.inr _) rfl

end LeanVmSecurityTests.MerkleTrace

open Lean Elab Command in
run_cmd do
  for (name, _) in (← getEnv).constants.toList do
    if ["LeanVmSecurity.Commit.RandomOracleTrace.",
        "LeanVmSecurity.Compiled.MerkleTrace.", "LeanVmSecurity.Compiled.ChallengeSnapshot.",
        "LeanVmSecurity.Compiled.JointWitnessOracle.", "LeanVmSecurity.Compiled.OracleAuthentication.",
        "LeanVmSecurity.Compiled.Presentation.snapshotMessages", "LeanVmSecurity.Compiled.Presentation.DecodingOrdered",
        "LeanVmSecurity.Compiled.Presentation.prefixRoots", "LeanVmSecurity.Compiled.Presentation.authenticated_first_snapshot",
        "LeanVmSecurity.Compiled.Presentation.append_decodingOrdered", "LeanVmSecurity.Compiled.Presentation.appendOrders_equality",
        "LeanVmSecurity.Compiled.Presentation.equalityDecoding_append",
        "LeanVmSecurity.Compiled.WhirOrder.",
        "LeanVmSecurity.Compiled.Projection.AnnotationMap.Ordered",
        "LeanVmSecurity.Compiled.Projection.AnnotationMap.ordered_",
        "LeanVmSecurity.Compiled.NormalizationMap.Ordered",
        "LeanVmSecurity.Compiled.NormalizationMap.ordered_",
        "Interaction.Oracle.Security.StandardBcs.BadAnnotation.Ordered",
        "Interaction.Oracle.Security.StandardBcs.MessageOrders",
        "Interaction.Oracle.Security.StandardBcs.PrefixRelated",
        "Interaction.Oracle.Security.StandardBcs.annotatedInput_ordered",
        "LeanVmSecurityTests.WitnessHistory.", "LeanVmSecurityTests.MerkleTrace."].any
        (fun namespaceName => name.toString.startsWith namespaceName) ||
        ["LeanVmSecurity.Wire.decodeLeafInput_encode", "LeanVmSecurity.Wire.decodePairInput_encode",
         "LeanVmSecurity.Wire.decodeOperationInput_encode", "LeanVmSecurity.Compiled.initialCandidates_mono",
         "LeanVmSecurity.Compiled.composed_authenticated_first_snapshot", "LeanVmSecurity.Compiled.leafMaskNat_mono",
         "LeanVmSecurity.Compiled.composed_decodingOrdered", "LeanVmSecurity.Compiled.whirPresentation_decodingOrdered",
         "LeanVmSecurity.Compiled.whirRounds_decodingOrdered", "LeanVmSecurity.Compiled.baseLayout_decodingOrdered",
         "LeanVmSecurity.Compiled.outerPresentation_decodingOrdered", "LeanVmSecurity.Compiled.busPresentation_decodingOrdered",
         "LeanVmSecurity.Compiled.tableRounds_decodingOrdered", "LeanVmSecurity.Compiled.gkrPresentation_decodingOrdered",
         "LeanVmSecurity.Compiled.ringPresentation_decodingOrdered", "LeanVmSecurity.Compiled.grandProduct_decodingOrdered",
         "LeanVmSecurity.Compiled.interpolation_decodingOrdered", "LeanVmSecurity.Compiled.grandRounds_decodingOrdered",
         "LeanVmSecurity.Compiled.composed_input_ordered", "LeanVmSecurity.Compiled.composedAnnotation_ordered",
         "LeanVmSecurity.Compiled.liftedOuterAnnotation_ordered", "LeanVmSecurity.Compiled.composedOpeningAnnotation_ordered",
         "LeanVmSecurity.Compiled.append_ordered", "LeanVmSecurity.Compiled.transport_ordered",
         "LeanVmSecurity.Compiled.whirAnnotation_ordered", "LeanVmSecurity.Compiled.whirProjection_ordered",
         "LeanVmSecurity.Compiled.normalizedWhir_ordered", "LeanVmSecurity.Compiled.queriesKnown_extend", "LeanVmSecurity.Compiled.nextClaims_mask_eq",
         "LeanVmSecurity.Compiled.mapMasked_mono", "LeanVmSecurity.Compiled.baseLayout_mask_mono", "LeanVmSecurity.Compiled.extensionLayout_mask_mono"].contains
          name.toString then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Soundness

/-! Exact specialization of same-coins extraction to node maps depending only on their target.
The honest private-tree dictionary is one such map. No opening or candidate is manufactured. -/

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field
open Interaction Interaction.Oracle Interaction.Oracle.Security
open MixedMerkleTree.Knowledge

/-- A node extractor that looks up only the same-coins target digest. -/
def targetMap (predict : Commit.Digest → Op (List K) Commit.Digest) {Coins : Type} :
    ExtractorMap Coins (List K) Commit.Digest := fun A c => predict (A c).1

/-- Follow the exact VCVio ancestor targets without computing unused revealed operations. -/
def targetAt (predict : Commit.Digest → Op (List K) Commit.Digest)
    (cap : List Commit.Digest) (h : Nat) (inj : Nat → Bool) (v : MixedMerkleTree.Knowledge.Position) : Commit.Digest :=
  match _hp : v.parent h inj with
  | none => cap.getD v.index (Commit.hashLeaf [])
  | some (u, right) =>
    let children := opChildren (Commit.hashLeaf []) (predict (targetAt predict cap h inj u))
    if right then children.2 else children.1
termination_by v.rank
decreasing_by exact Position.parent_rank_lt h inj _ _ _ _hp

/-- Target-only traversal computes the original derived adversary's target on identical coins. -/
theorem targetAt_eq_derived {Coins : Type}
    (predict : Commit.Digest → Op (List K) Commit.Digest) (height h : Nat) (inj : Nat → Bool)
    (A : MerkleAdversary Coins (List K) Commit.Digest) (v : MixedMerkleTree.Knowledge.Position) (c : Coins) :
    targetAt predict (A c).1 h inj v =
      (derivedAdversary Commit.hashLeaf Commit.compress [] height h inj A (targetMap predict) v c).1 := by
  rw [targetAt, derivedAdversary]
  cases hp : v.parent h inj with
  | none => rfl
  | some pair =>
    rcases pair with ⟨u, right⟩
    simp only [targetMap]
    rw [targetAt_eq_derived predict height h inj A u c]
termination_by v.rank
decreasing_by exact Position.parent_rank_lt h inj _ _ _ hp

/-- One hash-consistent leaf mask from the same-coins target-only ancestor traversal. -/
def targetLeaf {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (slot : Fin (treeShapes params.schedule params.semanticRowWords).length) (c : Coins)
    (index : Nat) : Option (List K) :=
  let shape := (treeShapes params.schedule params.semanticRowWords)[slot]
  let cap := [(merkleAdversary params A slot c).1]
  let ops := fun v => predict (targetAt predict cap 0 (fun _ => false) v)
  if index < 2 ^ shape.1 then
    if checkPositionPath Commit.hashLeaf Commit.compress [] shape.1 0 (fun _ => false)
        cap ops ⟨shape.1, index, .leaf⟩ then
      some (opPayload [] (ops ⟨shape.1, index, .leaf⟩))
    else none
  else none

/-- Materialized masked leaf data for one occurrence. -/
def targetImage {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (slot : Fin (treeShapes params.schedule params.semanticRowWords).length) (c : Coins) :
    Array (Option (List K)) :=
  Array.ofFn fun i : Fin (2 ^ (treeShapes params.schedule params.semanticRowWords)[slot].1) =>
    targetLeaf params A predict slot c i.val

/-- Materialize masks after resolving the commitment shape and root once. -/
@[noinline, nospecialize] def targetImagePrepared {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (slot : Fin (treeShapes params.schedule params.semanticRowWords).length) (c : Coins) :
    Array (Option (List K)) :=
  let shape := (treeShapes params.schedule params.semanticRowWords)[slot]
  let cap := [(merkleAdversary params A slot c).1]
  let ops := fun v => predict (targetAt predict cap 0 (fun _ => false) v)
  Array.ofFn fun i : Fin (2 ^ shape.1) =>
    if i.val < 2 ^ shape.1 then
      if checkPositionPath Commit.hashLeaf Commit.compress [] shape.1 0 (fun _ => false)
          cap ops ⟨shape.1, i.val, .leaf⟩ then
        some (opPayload [] (ops ⟨shape.1, i.val, .leaf⟩))
      else none
    else none

/-- Sharing the public shape and root preserves the exact leaf mask. -/
@[csimp] theorem targetImage_code : @targetImage = @targetImagePrepared := by
  rfl

/-- Read a materialized mask, hiding positions outside the image. -/
@[macro_inline] def targetRead (image : Array (Option (List K))) (index : Nat) : Option (List K) :=
  image[index]?.getD none

/-- Share the extracted leaf mask for a target-only node extractor. -/
@[macro_inline] def targetLeaves {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (slot : Fin (treeShapes params.schedule params.semanticRowWords).length) (c : Coins) :
    Nat → Option (List K) :=
  targetRead (targetImage params A predict slot c)

/-- Target-only prediction computes every operation used by the VCVio path checker. -/
theorem targetOperation_eq {Coins : Type}
    (predict : Commit.Digest → Op (List K) Commit.Digest) (height h : Nat) (inj : Nat → Bool)
    (A : MerkleAdversary Coins (List K) Commit.Digest) (v : MixedMerkleTree.Knowledge.Position) (c : Coins) :
    predict (targetAt predict (A c).1 h inj v) =
      extractedOp Commit.hashLeaf Commit.compress [] height h inj A (targetMap predict) v c := by
  rw [targetAt_eq_derived predict height h inj A v c]
  rfl

/-- Target-only mask extraction agrees exactly with VCVio, including failed path checks. -/
theorem targetLeaf_eq {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (slot : Fin (treeShapes params.schedule params.semanticRowWords).length) (c : Coins) :
    targetLeaf params A predict slot c =
      Commit.maskedLeaves (treeShapes params.schedule params.semanticRowWords)[slot].1
        (treeShapes params.schedule params.semanticRowWords)[slot].2.1
        (treeShapes params.schedule params.semanticRowWords)[slot].2.2
        (merkleAdversary params A slot) (targetMap predict) c := by
  funext i
  unfold targetLeaf Commit.maskedLeaves
  simp only [extractedMask, extractedLeaves, pathConsistent, positionConsistent]
  simp only [← targetOperation_eq predict, Commit.mixedAdversary]
  split_ifs <;> rfl

/-- Materialized target masks preserve every VCVio-revealed and hidden leaf. -/
theorem targetLeaves_eq {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (slot : Fin (treeShapes params.schedule params.semanticRowWords).length) (c : Coins) :
    targetLeaves params A predict slot c = merkleLeaves params A (targetMap predict) slot c := by
  rw [merkleLeaves_eq]
  funext i
  simp only [targetLeaves, targetRead, targetImage, Array.getElem?_ofFn]
  split_ifs with bound
  · simp only [Option.getD_some]
    rw [targetLeaf_eq]
    simp only [Commit.maskedLeaves, dite_eq_left bound]
  · simp only [Option.getD_none]

/-- Reading the materialized target image preserves the full original leaf function. -/
theorem targetRead_image_eq {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (slot : Fin (treeShapes params.schedule params.semanticRowWords).length) (c : Coins) :
    targetRead (targetImage params A predict slot c) =
      merkleLeaves params A (targetMap predict) slot c :=
  targetLeaves_eq params A predict slot c

/-- The original presentation decodes the specialized exact leaf images. -/
@[macro_inline] def targetMessages {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins) :
    StandardBcs.ExtractedMessages (coin params) (A c).2.1 :=
  let images := Vector.ofFn fun slot : Fin (treeShapes params.schedule params.semanticRowWords).length =>
    targetImage params A predict slot c
  (presentation params).messages (A c).2.1 (fun index =>
    if bound : index < (treeShapes params.schedule params.semanticRowWords).length then
      targetRead images[index] else fun _ => none) 0

/-- Target-only messages are precisely the original VCVio message extraction. -/
theorem targetMessages_eq {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins) :
    targetMessages params A predict c = messages params A (targetMap predict) c := by
  simp only [targetMessages, messages, Vector.getElem_ofFn, targetRead_image_eq]

/-- The compiled theorem extractor with exact target-only Merkle specialization. -/
@[macro_inline] def targetCompositeExtractor {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : Nat} (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput)
    {Coins : Type} (A : Coins → S × ProofBody params)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins) : Whir.Table K M :=
  extractMessages (paramsFor params (publicInput (A c).1)) (A c).2.1
    (targetMessages params (fun c => wireProof params (A c)) predict c)

/-- The specialized computation returns exactly the existing knowledge theorem's witness. -/
theorem targetCompositeExtractor_eq {S : Type} {prog : Semantics.Program}
    {input : Semantics.PublicInput} {M p : Nat} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) {Coins : Type} (A : Coins → S × ProofBody params)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins) :
    targetCompositeExtractor params publicInput A predict c =
      compositeExtractor params publicInput A (targetMap predict) c := by
  unfold targetCompositeExtractor compositeExtractor
  rw [targetMessages_eq]

/-- Uniform same-coins compiled extraction for maps depending only on the target digest. -/
@[macro_inline] def targetRecursionExtractors {S : Type} {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : Nat} (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput)
    (predict : Commit.Digest → Op (List K) Commit.Digest) :
    Recursion.ExtractorFamily S (ProofBody params) (Whir.Table K M) :=
  fun A c => targetCompositeExtractor params publicInput A predict c

/-- Share the entire extracted carrier before any function-valued witness coordinate is read. -/
@[noinline, nospecialize] def targetRecursionExtractorsWith {Result : Type} {S : Type}
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) (publicInput : S → Semantics.PublicInput)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (finish : Whir.Table K M → Result) :
    Recursion.ExtractorFamily S (ProofBody params) Result :=
  fun A c => extractMessagesWith (paramsFor params (publicInput (A c).1)) (A c).2.1
    (targetMessages params (fun c => wireProof params (A c)) predict c) finish

/-- The opaque-carrier family returns precisely the original theorem's physical witness. -/
theorem targetRecursionExtractorsWith_id {S : Type} {prog : Semantics.Program}
    {input : Semantics.PublicInput} {M p : Nat} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) (predict : Commit.Digest → Op (List K) Commit.Digest) :
    (targetRecursionExtractorsWith params publicInput predict id :
      Recursion.ExtractorFamily S (ProofBody params) (Whir.Table K M)) =
      (targetRecursionExtractors params publicInput predict :
        Recursion.ExtractorFamily S (ProofBody params) (Whir.Table K M)) := by
  funext Coins A c
  change extractMessagesFast (paramsFor params (publicInput (A c).1)) (A c).2.1
    (targetMessages params (fun c => wireProof params (A c)) predict c) =
      extractMessages (paramsFor params (publicInput (A c).1)) (A c).2.1
        (targetMessages params (fun c => wireProof params (A c)) predict c)
  rw [extractMessages_code]

/-- Target-only families are the original compiled family at the same node map. -/
theorem targetRecursionExtractors_eq {S : Type} {prog : Semantics.Program}
    {input : Semantics.PublicInput} {M p : Nat} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) (predict : Commit.Digest → Op (List K) Commit.Digest) :
    (targetRecursionExtractors params publicInput predict :
      Recursion.ExtractorFamily S (ProofBody params) (Whir.Table K M)) =
      (recursionExtractors params publicInput (targetMap predict) :
        Recursion.ExtractorFamily S (ProofBody params) (Whir.Table K M)) := by
  funext Coins A c
  exact targetCompositeExtractor_eq params publicInput A predict c

/-- The existing compiled soundness bound certifies the exact specialized family. -/
noncomputable def targetKnowledgeBound {S : Type} {prog : Semantics.Program}
    {input : Semantics.PublicInput} {M p : Nat} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray)
    (predict : Commit.Digest → Op (List K) Commit.Digest) :
    Recursion.KnowledgeBound (argument params publicInput bytecode)
      (targetRecursionExtractors params publicInput predict) :=
  (targetRecursionExtractors_eq params publicInput predict).symm ▸
    knowledgeBound params publicInput bytecode (targetMap predict)

/-- The compiled soundness bound names the shared runtime family itself. -/
noncomputable def targetKnowledgeBoundWith {S : Type} {prog : Semantics.Program}
    {input : Semantics.PublicInput} {M p : Nat} (params : Compose.Parameters prog input M p)
    (publicInput : S → Semantics.PublicInput) (bytecode : ByteArray)
    (predict : Commit.Digest → Op (List K) Commit.Digest) :
    Recursion.KnowledgeBound (argument params publicInput bytecode)
      (targetRecursionExtractorsWith params publicInput predict id) :=
  (targetRecursionExtractorsWith_id params publicInput predict).symm ▸
    targetKnowledgeBound params publicInput bytecode predict

end LeanVmSecurity.Compiled

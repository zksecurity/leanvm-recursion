/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Application
public import LeanVmSecurity.Compiled.TargetExtraction

/-! Certified target-only specialization of the layout-indexed application extractor. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Compiled.Indexed
open LeanVmSecurity.Field
open MixedMerkleTree.Knowledge

/-- The indexed node adversary's target follows only the exact same-coins ancestor predictions. -/
theorem target_node {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (slot : Nat) (position : Position) (c : Coins) :
    (nodeAdversary family A (targetMap predict) slot position c).1 =
      targetAt predict (merkleAdversary family A slot c).1 0 (fun _ => false) position := by
  rw [nodeAdversary, targetAt]
  cases hp : position.parent 0 (fun _ => false) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨parent, right⟩
    simp only [targetMap]
    rw [target_node family A predict slot parent c]
termination_by position.rank
decreasing_by exact Position.parent_rank_lt 0 (fun _ => false) _ _ _ hp

/-- Materialize each honest leaf once while sharing that occurrence's public root and height. -/
@[noinline, nospecialize] def targetImage {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (slot : Nat) (c : Coins) : Array (List K) :=
  let tree := treeAt family A slot c
  let cap := (merkleAdversary family A slot c).1
  Array.ofFn fun i : Fin (2 ^ tree.height) =>
    opPayload [] (predict (targetAt predict cap 0 (fun _ => false) ⟨tree.height, i.val, .leaf⟩))

/-- Cached lookups retain exact out-of-range behavior of the original total extractor. -/
def targetRead {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (slot : Nat) (c : Coins)
    (image : Array (List K)) (index : Nat) : List K :=
  if h : index < image.size then image[index] else leaves family A (targetMap predict) c slot index

/-- Every materialized coordinate is the original indexed leaf prediction. -/
theorem targetRead_eq {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (slot : Nat) (c : Coins) :
    targetRead family A predict slot c (targetImage family A predict slot c) =
      leaves family A (targetMap predict) c slot := by
  funext index
  simp only [targetRead, targetImage, Array.size_ofFn]
  split_ifs with bound
  · simp only [Array.getElem_ofFn, leaves, targetMap, target_node]
  · rfl

/-- All selected commitment images are shared across the original presentation's coordinate reads. -/
@[macro_inline] def targetMessages {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins) :=
  let count := (treeShapes (family.params (A c).1).schedule (family.params (A c).1).initialRowWords).length
  let images := Vector.ofFn fun slot : Fin count => targetImage family A predict slot.val c
  let read := fun slot => if h : slot < count then targetRead family A predict slot c images[slot]
    else leaves family A (targetMap predict) c slot
  (presentation (family.params (A c).1)).messages (A c).2.1 read 0

/-- Sharing exact images preserves the theorem's challenge-indexed extracted messages. -/
theorem targetMessages_eq {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins) :
    targetMessages family A predict c = messages family A (targetMap predict) c := by
  simp only [targetMessages, messages, Vector.getElem_ofFn, targetRead_eq]
  congr 1
  funext slot
  split_ifs <;> rfl

/-- A target-only reader can share the current adversary value without changing any same-coins prediction. -/
theorem targetMessages_frozen {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins) :
    targetMessages family (fun _ : PUnit => A c) predict PUnit.unit =
      targetMessages family A predict c := by
  simp only [targetMessages_eq, messages]
  congr 1
  funext slot index
  simp only [leaves, targetMap, target_node]
  rfl

/-- Return the original exact witness after target-only message reconstruction. -/
def targetComposite {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins) : Whir.Table K (family.vars (A c).1) :=
  extractMessages (family.params (A c).1) (A c).2.1 (targetMessages family A predict c)

/-- The optimized indexed witness is precisely the existing extractor's witness. -/
theorem targetComposite_eq {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins) :
    targetComposite family A predict c = compositeExtractor family A (targetMap predict) c := by
  unfold targetComposite compositeExtractor
  rw [targetMessages_eq]

end LeanVmSecurity.Compiled.Indexed

namespace LeanVmSecurity.Recursion
open LeanVmSecurity.Field MixedMerkleTree.Knowledge

/-- The uniform honest dictionary map, independent of the explicit coin carrier. -/
def targetExtractors (predict : Commit.Digest → Op (List K) Commit.Digest) : Extractors :=
  fun {_} => Compiled.targetMap predict

/-- Layout-indexed same-coins extraction with shared target-only commitment images. -/
def targetFamily (setup : Setup) (predict : Commit.Digest → Op (List K) Commit.Digest) :
    Generic.ExtractorFamily (NodeStatement setup) (Proof setup) (Witness setup) :=
  fun A c =>
    let selected := A c
    let frozen := fun _ : PUnit => selected
    let body := compiledAdversary setup frozen PUnit.unit
    Compiled.extractMessagesWith ((compiledFamily setup).params body.1) body.2.1
      (Compiled.Indexed.targetMessages (compiledFamily setup) (fun _ : PUnit => body) predict PUnit.unit)
      (fun stack => ⟨selected.2.announcement, stack, decide (¬ selected.1.emitted.True)⟩)

/-- The specialized family keeps every announcement, physical stack and debt bit unchanged. -/
theorem targetFamily_eq (setup : Setup) (predict : Commit.Digest → Op (List K) Commit.Digest) :
    @targetFamily setup predict = @extractorFamily setup (targetExtractors predict) := by
  funext Coins A c
  change Compiled.extractMessagesWith
    ((compiledFamily setup).params (compiledAdversary setup A c).1)
    (compiledAdversary setup A c).2.1
    (Compiled.Indexed.targetMessages (compiledFamily setup)
      (fun _ : PUnit => compiledAdversary setup A c) predict PUnit.unit)
    (fun stack => (⟨(A c).2.announcement, stack, decide (¬ (A c).1.emitted.True)⟩ : Witness setup)) = _
  rw [Compiled.Indexed.targetMessages_frozen (compiledFamily setup) (compiledAdversary setup A) predict c]
  simp only [extractorFamily, extractWitness, compositeExtractor,
    Compiled.Indexed.compositeExtractor, targetExtractors, Compiled.Indexed.targetMessages_eq]
  rw [Compiled.extractMessages_code]
  rfl

/-- The uniform target family depends only on the current adversary value. -/
theorem targetFamily_frozen (setup : Setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup) (c : Coins) :
    targetFamily setup predict (fun _ : PUnit => A c) PUnit.unit = targetFamily setup predict A c := by
  rfl

/-- Extract each actual node once, passing its already selected child value to the next level. -/
def targetTree (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest) :
    (depth : Nat) → NodeStatement setup × Proof setup →
      Generic.WitnessTree (NodeStatement setup) (Witness setup)
  | 0, current => .node (targetFamily setup predict (fun _ : PUnit => current) PUnit.unit) []
  | depth + 1, current =>
    let witness := targetFamily setup predict (fun _ : PUnit => current) PUnit.unit
    .node witness (((argument setup guest).children witness).map fun child =>
      (child.1, targetTree setup guest predict depth child))

/-- Sharing current-node extraction preserves the generic same-coins tree at every depth. -/
theorem targetTree_eq (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (fallback : NodeStatement setup × Proof setup) (depth : Nat) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup) (c : Coins) :
    targetTree setup guest predict depth (A c) =
      Generic.treeExtractor (argument setup guest) (targetFamily setup predict) fallback depth A c := by
  induction depth generalizing A with
  | zero => rfl
  | succ depth ih =>
    rw [targetTree.eq_2, Generic.treeExtractor]
    simp only [targetFamily_frozen setup predict A c]
    congr 1
    conv_lhs =>
      rw [← List.zipIdx_map_fst 0 ((argument setup guest).children (targetFamily setup predict A c)),
        List.map_map]
    apply List.map_congr_left
    intro entry member
    dsimp only [Function.comp_def]
    congr 1
    rw [← Interaction.Oracle.Security.Recursion.childAdversary_of_mem_zipIdx
      (targetFamily setup predict) fallback A c entry member]
    exact ih _

end LeanVmSecurity.Recursion

namespace LeanVmSecurity.Application
open LeanVmSecurity.Field LeanVmSecurity.Recursion MixedMerkleTree.Knowledge

/-- `Application.extract` on the honest uniform dictionary, with its exact explicit coin carrier. -/
def extractTargets (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} (A : Coins → Statement setup × Wire.ProofBytes) (depth : Nat) (c : Coins) : Output :=
  extract setup guest (targetExtractors predict) fallback parseFallback A depth c

/-- Shared target-only implementation of the exact application extractor. -/
def extractTargetsPrepared (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (_fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} (A : Coins → Statement setup × Wire.ProofBytes) (depth : Nat) (c : Coins) : Output :=
  readOutput setup guest (A c).1 depth
    (targetTree setup guest predict depth
      (rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A) c))

/-- Kernel-checked sharing is the only change made by compiled target extraction. -/
@[csimp] theorem extractTargets_code : @extractTargets = @extractTargetsPrepared := by
  funext setup guest predict fallback parseFallback Coins A depth c
  simp only [extractTargets, extract, extractTree, extractTargetsPrepared, targetTree_eq setup guest predict fallback, targetFamily_eq]


/-- The actual application output together with its exact extracted witness tree. -/
def extractTargetsWithTree (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} (A : Coins → Statement setup × Wire.ProofBytes) (depth : Nat) (c : Coins) :=
  (extractTree setup guest (targetExtractors predict) fallback parseFallback A depth c,
    extractTargets setup guest predict fallback parseFallback A depth c)

/-- Share one exact tree between application readout and frontier inspection. -/
def extractTargetsWithTreePrepared (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest)
    (_fallback : NodeStatement setup × Proof setup) (parseFallback : Proof setup)
    {Coins : Type} (A : Coins → Statement setup × Wire.ProofBytes) (depth : Nat) (c : Coins) :=
  let tree := targetTree setup guest predict depth
    (rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A) c)
  (tree, readOutput setup guest (A c).1 depth tree)

/-- Tree sharing preserves both `Application.extractTree` and `Application.extract` exactly. -/
@[csimp] theorem extractTargetsWithTree_code :
    @extractTargetsWithTree = @extractTargetsWithTreePrepared := by
  funext setup guest predict fallback parseFallback Coins A depth c
  simp only [extractTargetsWithTree, extractTargets, extract, extractTree,
    extractTargetsWithTreePrepared, targetTree_eq setup guest predict fallback, targetFamily_eq]

end LeanVmSecurity.Application

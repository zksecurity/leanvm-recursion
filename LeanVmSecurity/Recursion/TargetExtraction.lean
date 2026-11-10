/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Application
public import LeanVmSecurity.Compiled.TargetTraversal
public import LeanVmSecurity.Compiled.ReindexedExtraction

/-! Certified target-only specialization of the layout-indexed application extractor. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Compiled.Indexed
open LeanVmSecurity.Field Interaction.Oracle.Security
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

/-- Materialize each masked leaf while sharing the selected root and height. -/
@[noinline, nospecialize] def targetImage {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (slot : Nat) (c : Coins) :
    Array (Option (List K)) :=
  let tree := treeAt family A slot c
  let cap := (merkleAdversary family A slot c).1
  let payloads := Compiled.targetPayloads predict cap tree.height
  let operations := fun v => predict (targetAt predict cap 0 (fun _ => false) v)
  Array.ofFn fun i : Fin (2 ^ tree.height) =>
    if checkPositionPath Commit.hashLeaf Commit.compress [] tree.height 0 (fun _ => false)
        cap operations ⟨tree.height, i.val, .leaf⟩ then
      some (payloads[i]'(by simpa only [payloads, Compiled.targetPayloads, Vector.size_toArray] using i.isLt))
    else none

/-- Read a materialized mask, hiding positions outside the selected tree. -/
def targetRead (image : Array (Option (List K))) (index : Nat) : Option (List K) :=
  image[index]?.getD none

/-- Every materialized coordinate preserves the original indexed path check and prediction. -/
theorem targetRead_eq {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (slot : Nat) (c : Coins) :
    targetRead (targetImage family A predict slot c) = leaves family A (targetMap predict) c slot := by
  funext index
  simp only [targetRead, targetImage, Array.getElem?_ofFn, Compiled.targetPayloads_eq, Fin.getElem_fin, Array.getElem_ofFn, leaves, targetMap, target_node]
  split_ifs <;> rfl

/-- All selected commitment images are shared across the original presentation's coordinate reads. -/
@[macro_inline] def targetMessages {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins) :=
  let count := (treeShapes (family.params (A c).1).schedule (family.params (A c).1).semanticRowWords).length
  let images := Vector.ofFn fun slot : Fin count => targetImage family A predict slot.val c
  let read := fun slot => if h : slot < count then targetRead images[slot]
    else leaves family A (targetMap predict) c slot
  (presentation (family.params (A c).1)).messages (A c).2.1 read 0

/-- Materialize commitment images before invoking an opaque consumer of function-valued messages. -/
@[noinline, nospecialize] def withTargetMessages {S Coins Result : Type}
    (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins)
    (finish : StandardBcs.ExtractedMessages (Com := Commit.Digest) (Compiled.coin (family.params (A c).1)) (A c).2.1 → Result) : Result :=
  let count := (treeShapes (family.params (A c).1).schedule (family.params (A c).1).semanticRowWords).length
  let images := Vector.ofFn fun slot : Fin count => targetImage family A predict slot.val c
  let read := fun slot => if h : slot < count then targetRead images[slot]
    else leaves family A (targetMap predict) c slot
  finish ((presentation (family.params (A c).1)).messages (A c).2.1 read 0)

/-- The materialization boundary preserves every dependent message and its consumer's result. -/
theorem withTargetMessages_eq {S Coins Result : Type}
    (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (c : Coins)
    (finish : StandardBcs.ExtractedMessages (Com := Commit.Digest) (Compiled.coin (family.params (A c).1)) (A c).2.1 → Result) :
    withTargetMessages family A predict c finish = finish (targetMessages family A predict c) := rfl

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

/-- Check original physical weights against one reindexed candidate image per decoded table. -/
def targetFamilyReindexed (setup : Setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest) :
    Generic.ExtractorFamily (NodeStatement setup) (Proof setup) (Witness setup) :=
  fun A c =>
    let selected := A c
    let body := compiledAdversary setup (fun _ : PUnit => selected) PUnit.unit
    let params := (compiledFamily setup).params body.1
    let announcement := selected.2.announcement
    let stack := Instance.stackLayout setup.program announcement.val.layout announcement.property.1
    Compiled.Indexed.withTargetMessages (compiledFamily setup) (fun _ : PUnit => body) predict PUnit.unit
      (fun messages => Compiled.extractMessagesReindexedWith params stack
        (Compose.initialPermutation params.schedule) body.2.1 messages
        (fun physical => ⟨selected.2.announcement, physical, decide (¬ selected.1.emitted.True)⟩))

/-- Sharing physical-coordinate checks preserves every selected witness and debt bit. -/
@[csimp] theorem targetFamily_reindexed : @targetFamily = @targetFamilyReindexed := by
  funext setup predict Coins A c
  unfold targetFamily targetFamilyReindexed
  rw [Compiled.Indexed.withTargetMessages_eq]
  symm
  exact Compiled.extractMessagesReindexedWith_eq _ _ _ (by rfl) _ _ _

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

/-- Extract each node and read its guest records once for both traversal and application output. -/
def targetTreeReadWith (setup : Setup) (read : Witness setup → GuestData setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest) :
    Nat → NodeStatement setup × Proof setup →
      Generic.WitnessTree (NodeStatement setup) (Witness setup) ×
        (List RawSignature × List RawSignature)
  | 0, current =>
    let witness := targetFamily setup predict (fun _ : PUnit => current) PUnit.unit
    let data := read witness
    (.node witness [], (data.xmss, data.sphincs))
  | depth + 1, current =>
    let witness := targetFamily setup predict (fun _ : PUnit => current) PUnit.unit
    let data := read witness
    let jobs := (if witness.debt then [] else childPairs data).map fun child =>
      (child.1, Task.spawn fun _ => targetTreeReadWith setup read predict depth child)
    let children := jobs.map fun job => (job.1, job.2.get)
    let signatures := children.foldl (fun signatures next =>
      (signatures.1 ++ next.2.2.1, signatures.2 ++ next.2.2.2)) ([], [])
    (.node witness (children.map fun child => (child.1, child.2.1)),
      (data.xmss ++ signatures.1, data.sphincs ++ signatures.2))

/-- Read an extracted tree through the supplied guest interface. -/
def targetTreeRead (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest) :=
  targetTreeReadWith setup (fun witness => guest.read witness.interpret) predict

/-- Sharing guest records preserves the exact witness tree and both ordered signature lists. -/
theorem targetTreeRead_eq (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (depth : Nat)
    (current : NodeStatement setup × Proof setup) :
    targetTreeRead setup guest predict depth current =
      (targetTree setup guest predict depth current,
        Application.readSignatures setup guest depth (targetTree setup guest predict depth current)) := by
  unfold targetTreeRead
  induction depth generalizing current with
  | zero => simp only [targetTreeReadWith.eq_1, targetTree.eq_1, Application.readSignatures.eq_1, List.append_nil]
  | succ depth ih =>
    simp only [targetTreeReadWith.eq_2, targetTree.eq_2, argument, Application.readSignatures.eq_2,
      List.map_map, Function.comp_def, List.foldl_map]
    simp only [Task.spawn, ih]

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
  let result := targetTreeRead setup guest predict depth
    (rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A) c)
  ⟨(A c).1.xmss, (A c).1.sphincs, result.2.1, result.2.2⟩

/-- Kernel-checked sharing is the only change made by compiled target extraction. -/
@[csimp] theorem extractTargets_code : @extractTargets = @extractTargetsPrepared := by
  funext setup guest predict fallback parseFallback Coins A depth c
  simp only [extractTargets, extract, extractTree, extractTargetsPrepared, targetTreeRead_eq, readOutput, targetTree_eq setup guest predict fallback, targetFamily_eq]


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
  let result := targetTreeRead setup guest predict depth
    (rootAdversary setup (Wire.Recursive.parsedAdversary setup parseFallback A) c)
  (result.1, (⟨(A c).1.xmss, (A c).1.sphincs, result.2.1, result.2.2⟩ : Output))

/-- Tree sharing preserves both `Application.extractTree` and `Application.extract` exactly. -/
@[csimp] theorem extractTargetsWithTree_code :
    @extractTargetsWithTree = @extractTargetsWithTreePrepared := by
  funext setup guest predict fallback parseFallback Coins A depth c
  simp only [extractTargetsWithTree, extractTargets, extract, extractTree,
    extractTargetsWithTreePrepared, targetTreeRead_eq, readOutput, targetTree_eq setup guest predict fallback, targetFamily_eq]

end LeanVmSecurity.Application

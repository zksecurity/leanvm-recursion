/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Extraction
public import LeanVmSecurity.Compiled.TargetTraversal
public import LeanVmSecurity.Compiled.ReindexedExtraction
public import LeanVmSecurity.Wire.MerkleCodec

/-! Target-only extraction: the layout-indexed extractor on an explicit prediction dictionary,
and its equality with general adversary-dependent recursive extraction. -/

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
    (predict : Commit.Predict) (slot : Nat) (position : Position) (c : Coins) :
    (nodeAdversary Commit.hash family A (targetMap predict) slot position c).1 =
      targetAt predict (merkleAdversary Commit.hash family A slot c).1 0 (fun _ => false) position := by
  rw [nodeAdversary, targetAt]
  cases hp : position.parent 0 (fun _ => false) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨parent, right⟩
    simp only [targetMap]
    rw [target_node family A predict slot parent c, Commit.leafWith_hash_apply]
termination_by position.rank
decreasing_by exact Position.parent_rank_lt 0 (fun _ => false) _ _ _ hp

/-- Materialize each masked leaf while sharing the selected root and height. -/
@[noinline, nospecialize] def targetImage {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Predict) (slot : Nat) (c : Coins) :
    Array (Option (List K)) :=
  let tree := treeAt family A slot c
  let cap := (merkleAdversary Commit.hash family A slot c).1
  let payloads := Compiled.targetPayloads predict cap tree.height
  let operations := fun v => predict v.stage (targetAt predict cap 0 (fun _ => false) v)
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
    (predict : Commit.Predict) (slot : Nat) (c : Coins) :
    targetRead (targetImage family A predict slot c) = leaves Commit.hash family A (targetMap predict) c slot := by
  funext index
  simp only [targetRead, targetImage, Array.getElem?_ofFn, Compiled.targetPayloads_eq, Fin.getElem_fin, Array.getElem_ofFn, leaves, targetMap, target_node,
    Commit.leafWith_hash, Commit.pairWith_hash]
  split_ifs <;> rfl

/-- All selected commitment images are shared across the original presentation's coordinate reads. -/
@[macro_inline] def targetMessages {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Predict) (c : Coins) :=
  let count := (treeShapes (family.params (A c).1).schedule (family.params (A c).1).semanticRowWords).length
  let images := Vector.ofFn fun slot : Fin count => targetImage family A predict slot.val c
  let read := fun slot => if h : slot < count then targetRead images[slot]
    else leaves Commit.hash family A (targetMap predict) c slot
  (presentation (family.params (A c).1)).messages (A c).2.1 read 0

/-- Materialize commitment images before invoking an opaque consumer of function-valued messages. -/
@[noinline, nospecialize] def withTargetMessages {S Coins Result : Type}
    (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Predict) (c : Coins)
    (finish : StandardBcs.ExtractedMessages (Com := Commit.Digest) (Compiled.coin (family.params (A c).1)) (A c).2.1 → Result) : Result :=
  let count := (treeShapes (family.params (A c).1).schedule (family.params (A c).1).semanticRowWords).length
  let images := Vector.ofFn fun slot : Fin count => targetImage family A predict slot.val c
  let read := fun slot => if h : slot < count then targetRead images[slot]
    else leaves Commit.hash family A (targetMap predict) c slot
  finish ((presentation (family.params (A c).1)).messages (A c).2.1 read 0)

/-- The materialization boundary preserves every dependent message and its consumer's result. -/
theorem withTargetMessages_eq {S Coins Result : Type}
    (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Predict) (c : Coins)
    (finish : StandardBcs.ExtractedMessages (Com := Commit.Digest) (Compiled.coin (family.params (A c).1)) (A c).2.1 → Result) :
    withTargetMessages family A predict c finish = finish (targetMessages family A predict c) := rfl

/-- Sharing exact images preserves the theorem's challenge-indexed extracted messages. -/
theorem targetMessages_eq {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Predict) (c : Coins) :
    targetMessages family A predict c = messages Commit.hash family A (targetMap predict) c := by
  simp only [targetMessages, messages, Vector.getElem_ofFn, targetRead_eq]
  congr 1
  funext slot
  split_ifs <;> rfl

/-- A target-only reader can share the current adversary value without changing any same-coins prediction. -/
theorem targetMessages_frozen {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Predict) (c : Coins) :
    targetMessages family (fun _ : PUnit => A c) predict PUnit.unit =
      targetMessages family A predict c := by
  simp only [targetMessages_eq, messages]
  congr 1
  funext slot index
  simp only [leaves, targetMap, target_node]
  rfl

/-- Return the original exact witness after target-only message reconstruction. -/
def targetComposite {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Predict) (c : Coins) : Whir.Table K (family.vars (A c).1) :=
  extractMessages (family.params (A c).1) (A c).2.1 (targetMessages family A predict c)

/-- The optimized indexed witness is precisely the existing extractor's witness. -/
theorem targetComposite_eq {S Coins : Type} (family : Family S) (A : Coins → Proof family)
    (predict : Commit.Predict) (c : Coins) :
    targetComposite family A predict c = compositeExtractor Commit.hash family A (targetMap predict) c := by
  unfold targetComposite compositeExtractor
  rw [targetMessages_eq]

end LeanVmSecurity.Compiled.Indexed

namespace LeanVmSecurity.Recursion
open LeanVmSecurity.Field MixedMerkleTree.Knowledge OracleComp
open scoped ENNReal

/-- The uniform dictionary map, independent of the explicit coin carrier. -/
def targetExtractors (predict : Commit.Predict) : Extractors :=
  fun {_} => Compiled.targetMap predict

/-- Node extractors reading only a list of raw Keccak-256 inputs through its dictionary. -/
def listed (inputs : List ByteArray) : Extractors :=
  targetExtractors (Wire.dictionary (Wire.listedEntries Commit.hash inputs))

/-- Every step recorded by listed-input extraction has its grinding, unexplained-opening, witness and
incomplete-query events equal to the generic record events at Keccak-256, the production challenge
table and the entries of the listed inputs. -/
theorem listed_nodes_events (setup : Setup) (guest : GuestInterface setup) (inputs : List ByteArray)
    (depth : Nat) {Coins : Type} (A : Coins → NodeStatement setup × Proof setup) (c : Coins) :
    ∀ node ∈ Extraction.nodes setup guest (listed inputs) depth A c,
      (node.Grinds setup ↔ Compiled.Indexed.Grinds (compiledFamily setup)
        (Compiled.Indexed.grindProbes (compiledFamily setup) setup.bytecode) (compiledProof setup node.pair)) ∧
      (node.Unexplained setup ↔ Compiled.Indexed.Unexplained Commit.hash (compiledFamily setup)
        (Wire.listedEntries Commit.hash inputs) (compiledProof setup node.pair)) ∧
      (node.WitnessBad setup ↔ Compiled.Indexed.WitnessBad Commit.hash (compiledFamily setup)
        (Wire.listedEntries Commit.hash inputs)
        (Compiled.Indexed.challengeTable (compiledFamily setup) setup.bytecode) (compiledProof setup node.pair)) ∧
      (node.IncompleteQuery setup ↔ Compiled.Indexed.IncompleteQuery Commit.hash (compiledFamily setup)
        (Wire.listedEntries Commit.hash inputs)
        (Compiled.Indexed.challengeTable (compiledFamily setup) setup.bytecode) (compiledProof setup node.pair)) := by
  intro node member
  obtain ⟨_, B, c', rfl⟩ := Extraction.mem_nodes setup guest (listed inputs) depth A c node member
  exact ⟨nodeData_grinds_iff setup guest B _ c', nodeData_unexplained_iff setup guest B _ c',
    nodeData_witnessBad_iff setup guest B _ c', nodeData_incompleteQuery_iff setup guest B _ c'⟩

/-- Layout-indexed same-coins extraction with shared target-only commitment images. -/
def targetFamily (setup : Setup) (predict : Commit.Predict) :
    Generic.ExtractorFamily (NodeStatement setup) (Proof setup) (Witness setup) :=
  fun A c =>
    let selected := A c
    let frozen := fun _ : PUnit => selected
    let body := compiledAdversary setup frozen PUnit.unit
    Compiled.extractMessagesWith ((compiledFamily setup).params body.1) body.2.1
      (Compiled.Indexed.targetMessages (compiledFamily setup) (fun _ : PUnit => body) predict PUnit.unit)
      (fun stack => ⟨selected.2.announcement, stack, decide (¬ selected.1.emitted.True)⟩)

/-- The specialized family keeps every announcement, physical stack and debt bit unchanged. -/
theorem targetFamily_eq (setup : Setup) (predict : Commit.Predict) :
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
    (predict : Commit.Predict) :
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
    (predict : Commit.Predict) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup) (c : Coins) :
    targetFamily setup predict (fun _ : PUnit => A c) PUnit.unit = targetFamily setup predict A c := by
  rfl

/-- Extract each actual node once, passing its already selected child value to the next level. -/
def targetTree (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Predict) :
    (depth : Nat) → NodeStatement setup × Proof setup →
      Generic.WitnessTree (NodeStatement setup) (Witness setup)
  | 0, current => .node (targetFamily setup predict (fun _ : PUnit => current) PUnit.unit) []
  | depth + 1, current =>
    let witness := targetFamily setup predict (fun _ : PUnit => current) PUnit.unit
    .node witness (((argument setup guest).children witness).map fun child =>
      (child.1, targetTree setup guest predict depth child))

set_option maxHeartbeats 100000 in
/-- Dictionary traversal is the general extractor instantiated with target-only node maps. -/
theorem extraction_tree_target (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Predict) (depth : Nat) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup) (c : Coins) :
    Extraction.tree setup guest (targetExtractors predict) depth A c =
      targetTree setup guest predict depth (A c) := by
  induction depth generalizing Coins with
  | zero =>
    simp only [Extraction.tree.eq_1, targetTree.eq_1]
    rw [targetFamily_frozen, targetFamily_eq]
    rfl
  | succ depth ih =>
    rw [Extraction.tree.eq_2, targetTree.eq_2]
    have witness : extractWitness setup A (targetExtractors predict) c =
        targetFamily setup predict (fun _ : PUnit => A c) PUnit.unit := by
      rw [targetFamily_frozen, targetFamily_eq]
      rfl
    rw [← witness]
    apply congrArg (fun subtrees =>
      (.node (extractWitness setup A (targetExtractors predict) c) subtrees :
        Generic.WitnessTree (NodeStatement setup) (Witness setup)))
    change List.ofFn _ = (Extraction.children setup guest (targetExtractors predict) A c).map _
    rw [← List.ofFn_getElem_eq_map]
    apply congrArg List.ofFn
    funext i
    rw [ih]
    rfl

/-- Sharing current-node extraction preserves the generic same-coins tree at every depth. -/
theorem targetTree_eq (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Predict)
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

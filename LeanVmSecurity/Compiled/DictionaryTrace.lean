/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.RecordGames
public import LeanVmSecurity.Compiled.AwareRandomOracle

/-! The dictionary of an oracle query log and its agreement with `MerkleTrace.recover`. In the
random-oracle instance of the record games, the listed hash inputs are the adversary's commitment
queries: the dictionary entries are the logged (answer, input) pairs. Wherever `recover` finds an
operation below a root, the dictionary-driven node extraction predicts exactly that operation. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled.MerkleTrace
open LeanVmSecurity.Field MixedMerkleTree.Knowledge
open OracleComp OracleSpec Interaction.Oracle.Security
open Commit.RandomOracleTrace

variable {Key : Type} {Response : Key → Type}

/-- The digest-preimage entries of the commitment queries in a log, in log order. -/
def logEntries : QueryLog (Spec Response) → List (Commit.Digest × ByteArray)
  | [] => []
  | ⟨.inl input, value⟩ :: log => (value, input) :: logEntries log
  | ⟨.inr _, _⟩ :: log => logEntries log

/-- Reverse lookup in the logged entries is the log's reverse lookup. -/
theorem lookupEntry_logEntries (log : QueryLog (Spec Response)) (value : Commit.Digest) :
    Wire.lookupEntry (logEntries log) value = lookup log value := by
  induction log with
  | nil => rfl
  | cons entry log ih =>
      rcases entry with ⟨query, answer⟩
      cases query with
      | inl input =>
          change Wire.lookupEntry ((answer, input) :: logEntries log) value = _
          rw [lookup.eq_2]
          unfold Wire.lookupEntry at ih ⊢
          rw [List.find?_cons]
          by_cases same : (answer : Commit.Digest) = value
          · simp only [same, beq_self_eq_true, Option.map_some, ↓reduceIte]
          · have different : (@BEq.beq Commit.Digest _ answer value) = false :=
              beq_eq_false_iff_ne.mpr same
            simp only [different, ih, same, ↓reduceIte]
      | inr key =>
          change Wire.lookupEntry (logEntries log) value = _
          rw [lookup.eq_3, ih]

/-- The log dictionary decodes the log's reverse lookup at the requested stage. -/
theorem dictionary_logEntries (log : QueryLog (Spec Response)) (stage : Stage) (value : Commit.Digest) :
    Wire.dictionary (logEntries log) stage value =
      ((lookup log value).bind (Wire.decodeOperationInput stage)).getD (.inl []) := by
  simp only [Wire.dictionary, lookupEntry_logEntries]

end LeanVmSecurity.Compiled.MerkleTrace

namespace LeanVmSecurity.Compiled.Indexed
open LeanVmSecurity.Field MixedMerkleTree.Knowledge
open OracleComp OracleSpec Interaction.Oracle.Security
open Commit.RandomOracleTrace

variable {Key : Type} {Response : Key → Type} (hash : ByteArray → Commit.Digest) {S : Type}
  (family : Family S) (proof : Proof family)

/-- A record's tree at an occurrence commits to the single root in its cap. -/
theorem merkleAdversary_cap (slot : ℕ) :
    (merkleAdversary hash family (fun _ : PUnit => proof) slot PUnit.unit).1 =
      [(treeAt family (fun _ : PUnit => proof) slot PUnit.unit).root] := rfl

/-- Wherever `recover` finds an operation below a record's root in a log, the node extraction driven by
that log's dictionary predicts exactly that operation. -/
theorem recover_prediction (log : QueryLog (MerkleTrace.Spec Response)) (slot : ℕ)
    (v : MixedMerkleTree.Knowledge.Position)
    (valid : v.Valid (treeAt family (fun _ : PUnit => proof) slot PUnit.unit).height 0 (fun _ => false))
    (op : Op (List K) Commit.Digest)
    (recovered : MerkleTrace.recover log (treeAt family (fun _ : PUnit => proof) slot PUnit.unit).root v = some op) :
    dictionaryExtractor (MerkleTrace.logEntries log) v
      (nodeAdversary hash family (fun _ : PUnit => proof) (dictionaryExtractor (MerkleTrace.logEntries log)) slot v)
        PUnit.unit = op := by
  induction v using (measure MixedMerkleTree.Knowledge.Position.rank).wf.induction generalizing op with
  | h v ih =>
    simp only [targetMap, MerkleTrace.dictionary_logEntries]
    rw [MerkleTrace.recover] at recovered
    rw [nodeAdversary]
    revert recovered
    cases edge : v.parent 0 (fun _ => false) with
    | none =>
        intro recovered
        have index := MerkleTrace.root_index _ v valid edge
        simp only [Option.bind_some] at recovered
        simp only [merkleAdversary_cap, index, List.getD_cons_zero, recovered, Option.getD_some]
    | some pair =>
        obtain ⟨parent, right⟩ := pair
        intro recovered
        obtain ⟨value, target, found⟩ := Option.bind_eq_some_iff.mp recovered
        obtain ⟨parentOp, parentRecovered, child⟩ := Option.bind_eq_some_iff.mp target
        cases parentOp with
        | inl payload => cases child
        | inr children =>
            have parentValid := (MixedMerkleTree.Knowledge.mem_positions _ 0 (fun _ => false) parent).mp
              (MixedMerkleTree.Knowledge.parent_mem_positions _ 0 (fun _ => false) v parent right
                ((MixedMerkleTree.Knowledge.mem_positions _ 0 (fun _ => false) v).mpr valid) edge)
            have parentPrediction := ih parent
              (MixedMerkleTree.Knowledge.Position.parent_rank_lt 0 (fun _ => false) v parent right edge)
              parentValid (.inr children) parentRecovered
            dsimp only
            rw [parentPrediction]
            dsimp only [opChildren]
            have side : (if right = true then children.2 else children.1) = value := Option.some.inj child
            rw [side, found, Option.getD_some]

end LeanVmSecurity.Compiled.Indexed

namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field MixedMerkleTree.Knowledge

/-- A decoded child pair re-encodes to its raw input. -/
theorem decodePairInput_bytes (input : ByteArray) (pair : Commit.Digest × Commit.Digest)
    (decoded : decodePairInput input = some pair) : (⟨pair.1.toArray ++ pair.2.toArray⟩ : ByteArray) = input := by
  unfold decodePairInput at decoded
  simp only [Codec.prod, bytes] at decoded
  by_cases first : (input.data.toList.take 32).length = 32
  · by_cases second : ((input.data.toList.drop 32).take 32).length = 32
    · simp only [first, second, dite_true, Option.bind_some, Option.map_some, bind, Option.bind] at decoded
      split at decoded
      · rename_i empty
        cases Option.some.inj decoded
        cases input with | mk data =>
        congr 1
        apply Array.ext'
        simp only [Array.toList_append, Vector.toList_toArray, List.isEmpty_iff, List.drop_drop] at empty ⊢
        conv_rhs => rw [← List.take_append_drop 32 data.toList, ← List.take_append_drop 32 (data.toList.drop 32)]
        rw [List.drop_drop, empty, List.append_nil]
      · cases decoded
    · simp only [first, second, dite_true, dite_false, Option.bind_some, Option.map_none, bind,
        Option.bind] at decoded
      cases decoded
  · simp only [first, dite_false, bind, Option.bind] at decoded
    cases decoded

/-- A decoded operation re-encodes to its raw input. -/
theorem decodeOperationInput_bytes (stage : Stage) (input : ByteArray) (op : Op (List K) Commit.Digest)
    (decoded : decodeOperationInput stage input = some op) : Commit.operationBytes op = input := by
  cases stage <;> simp only [decodeOperationInput] at decoded
  · split at decoded
    · rename_i same
      cases Option.some.inj decoded
      exact same
    · cases decoded
  · obtain ⟨pair, found, rfl⟩ := Option.map_eq_some_iff.mp decoded
    exact decodePairInput_bytes input pair found
  · split at decoded
    · rename_i same
      cases Option.some.inj decoded
      exact same
    · cases decoded
  · obtain ⟨pair, found, rfl⟩ := Option.map_eq_some_iff.mp decoded
    exact decodePairInput_bytes input pair found

end LeanVmSecurity.Wire

namespace LeanVmSecurity.Compiled.MerkleTrace
open LeanVmSecurity.Field MixedMerkleTree.Knowledge
open OracleComp OracleSpec Interaction.Oracle.Security
open Commit.RandomOracleTrace

variable {Key : Type} {Response : Key → Type}

/-- Every ancestor of a recovered position is recovered as a child compression. -/
theorem recover_parent (log : QueryLog (Spec Response)) (root : Commit.Digest) (v parent : Position) (right : Bool)
    (edge : v.parent 0 (fun _ => false) = some (parent, right)) (op : Op (List K) Commit.Digest)
    (recovered : recover log root v = some op) :
    ∃ pair, recover log root parent = some (.inr pair) ∧
      (lookup log (if right then pair.2 else pair.1)).bind (Wire.decodeOperationInput v.stage) = some op := by
  rw [recover] at recovered
  revert recovered
  rw [edge]
  intro recovered
  dsimp only at recovered
  obtain ⟨value, target, found⟩ := Option.bind_eq_some_iff.mp recovered
  obtain ⟨parentOp, parentRecovered, child⟩ := Option.bind_eq_some_iff.mp target
  cases parentOp with
  | inl payload => cases child
  | inr pair =>
      refine ⟨pair, parentRecovered, ?_⟩
      rw [show (if right = true then pair.2 else pair.1) = value from Option.some.inj child]
      exact found

/-- Every position on the ancestor chain of a recovered position is recovered. -/
theorem recover_ancestors (log : QueryLog (Spec Response)) (root : Commit.Digest) :
    ∀ (v : Position) (op : Op (List K) Commit.Digest), recover log root v = some op →
      ∀ u ∈ v :: v.ancestors 0 (fun _ => false), ∃ op', recover log root u = some op' := by
  intro v
  induction v using (measure Position.rank).wf.induction with
  | h v ih =>
    intro op recovered u member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨op, recovered⟩
    · rw [Position.ancestors] at member
      revert member
      cases edge : v.parent 0 (fun _ => false) with
      | none => intro member; cases member
      | some pair =>
          obtain ⟨parent, right⟩ := pair
          intro member
          obtain ⟨parentPair, parentRecovered, -⟩ := recover_parent log root v parent right edge op recovered
          exact ih parent (Position.parent_rank_lt 0 (fun _ => false) v parent right edge) _ parentRecovered u member

end LeanVmSecurity.Compiled.MerkleTrace

namespace LeanVmSecurity.Compiled.MerkleTrace
open LeanVmSecurity.Field MixedMerkleTree.Knowledge
open OracleComp OracleSpec Interaction.Oracle.Security
open Commit.RandomOracleTrace

variable {Key : Type} {Response : Key → Type}

/-- A decoded operation has its stage's shape. -/
theorem decode_shape (v : Position) (input : ByteArray) (op : Op (List K) Commit.Digest)
    (decoded : Wire.decodeOperationInput v.stage input = some op) : v.opShape op = true := by
  rcases v with ⟨depth, index, stage⟩
  cases stage <;> simp only [Wire.decodeOperationInput] at decoded
  · split at decoded
    · cases Option.some.inj decoded; rfl
    · cases decoded
  · obtain ⟨pair, -, rfl⟩ := Option.map_eq_some_iff.mp decoded; rfl
  · split at decoded
    · cases Option.some.inj decoded; rfl
    · cases decoded
  · obtain ⟨pair, -, rfl⟩ := Option.map_eq_some_iff.mp decoded; rfl

/-- A logged reverse-lookup preimage decoded at a stage hashes to the looked-up digest under a coherent
table. -/
theorem lookup_answer (table : (query : ByteArray ⊕ Key) → (Spec Response).Range query)
    (log : QueryLog (Spec Response)) (coherent : ∀ entry ∈ log, table entry.1 = entry.2)
    (value : Commit.Digest) (stage : Stage) (op : Op (List K) Commit.Digest)
    (found : (lookup log value).bind (Wire.decodeOperationInput stage) = some op) :
    Commit.answerWith (fun input => table (.inl input)) op = value := by
  obtain ⟨input, lookedUp, decoded⟩ := Option.bind_eq_some_iff.mp found
  unfold Commit.answerWith
  rw [Commit.answer_eq_hash_operationBytes, Wire.decodeOperationInput_bytes stage input op decoded]
  exact coherent _ (lookup_mem log value input lookedUp)

/-- A recovered leaf of a coherent log passes the path check with the recovered operations. -/
theorem recover_checkPositionPath (table : (query : ByteArray ⊕ Key) → (Spec Response).Range query)
    (log : QueryLog (Spec Response)) (coherent : ∀ entry ∈ log, table entry.1 = entry.2)
    (height index : ℕ) (inRange : index < 2 ^ height) (root : Commit.Digest) (op : Op (List K) Commit.Digest)
    (recovered : recover log root ⟨height, index, .leaf⟩ = some op) :
    checkPositionPath (Commit.leafWith fun input => table (.inl input))
      (Commit.pairWith fun input => table (.inl input)) [] height 0 (fun _ => false) [root]
      (fun u => (recover log root u).getD (.inl [])) ⟨height, index, .leaf⟩ = true := by
  have leafValid : (Position.mk height index .leaf).Valid height 0 (fun _ => false) :=
    ⟨Nat.zero_le _, le_rfl, inRange, rfl⟩
  simp only [checkPositionPath, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨Nat.zero_le _, by simp only [List.length_singleton, Nat.pow_zero]⟩, ?_⟩
  intro u member
  obtain ⟨uValid, -⟩ := (Opening.mk index ([] : List K) (fun _ => none) ([] : List Commit.Digest)).extractionPath_valid
    height 0 (fun _ => false) _ leafValid (by simp only [Nat.sub_self, Nat.shiftRight_zero]) u member
  have onChain : u ∈ (Position.mk height index .leaf) :: (Position.mk height index .leaf).ancestors 0 (fun _ => false) := by
    simp only [extractionPathPositions, List.mem_append, List.mem_filterMap] at member
    rcases member with member | ⟨w, -, equal⟩
    · exact member
    · split at equal
      · cases Option.some.inj equal
        exact absurd uValid.2.2.2.2 Bool.false_ne_true
      · cases equal
  obtain ⟨uOp, uRecovered⟩ := recover_ancestors log root _ op recovered u onChain
  simp only [uRecovered, Option.getD_some]
  have recoveredAt := uRecovered
  rw [recover] at recoveredAt
  revert recoveredAt
  cases edge : u.parent 0 (fun _ => false) with
  | none =>
      intro recoveredAt
      dsimp only at recoveredAt
      simp only [Option.bind_some] at recoveredAt
      have index0 := root_index height u uValid edge
      refine ⟨?_, ?_⟩
      · obtain ⟨input, -, decoded⟩ := Option.bind_eq_some_iff.mp recoveredAt
        exact decode_shape u input uOp decoded
      · rw [index0, List.getD_cons_zero]
        exact lookup_answer table log coherent root u.stage uOp recoveredAt
  | some pair =>
      obtain ⟨parent, right⟩ := pair
      intro _
      obtain ⟨parentPair, parentRecovered, found⟩ := recover_parent log root u parent right edge uOp uRecovered
      refine ⟨?_, ?_⟩
      · obtain ⟨input, -, decoded⟩ := Option.bind_eq_some_iff.mp found
        exact decode_shape u input uOp decoded
      · simp only [parentRecovered, Option.getD_some, opChildren]
        exact lookup_answer table log coherent _ u.stage uOp found

end LeanVmSecurity.Compiled.MerkleTrace

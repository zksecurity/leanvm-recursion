/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Codec
public import LeanVmSecurity.Commit.Masked
public import Std.Data.HashMap.Lemmas

/-! Stage-aware inverses of the untagged Merkle hash-input encoding. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field MixedMerkleTree.Knowledge

/-- Decode all complete field words of a raw leaf hash input. -/
def decodeLeafInput (input : ByteArray) : List K :=
  (List.finRange (input.size / 8)).map fun i =>
    Semantics.wordLane (Commit.readWord input (8 * i.val))

/-- Leaf serialization has exactly eight bytes per field word. -/
theorem leafInput_size (values : List K) : (Commit.leafBytes values).size = 8 * values.length := by
  simp only [Commit.leafBytes, ByteArray.size, List.size_toArray, List.length_flatMap,
    Commit.wordBytes_length, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- Decoding a serialized leaf recovers every field word without search. -/
theorem decodeLeafInput_encode (values : List K) : decodeLeafInput (Commit.leafBytes values) = values := by
  unfold decodeLeafInput
  rw [leafInput_size, Nat.mul_div_right _ (by decide)]
  simp only [Commit.readWord_leafBytes, Semantics.wordLane_laneWord]
  simpa only [List.ofFn_eq_map] using (List.ofFn_getElem (xs := values))

/-- Read a pair of fixed-width digests and reject every other input length. -/
def decodePairInput (input : ByteArray) : Option (Commit.Digest × Commit.Digest) := do
  let (pair, rest) ← ((bytes 32).prod (bytes 32)).read input.data.toList
  if rest.isEmpty then some pair else none

/-- Raw child-pair encoding round-trips without a domain tag. -/
theorem decodePairInput_encode (left right : Commit.Digest) :
    decodePairInput ⟨left.toArray ++ right.toArray⟩ = some (left, right) := by
  unfold decodePairInput
  have encoded : (left.toArray ++ right.toArray).toList =
      ((bytes 32).prod (bytes 32)).write (left, right) ++ [] := by
    simp only [Codec.prod, bytes, List.append_nil, Array.toList_append, Vector.toList_toArray]
  rw [encoded, Codec.read_write]
  rfl

/-- Every raw hash input is inspected for two child digests, including leaf-shaped inputs. -/
def merkleReferences (input : ByteArray) : List Commit.Digest :=
  match decodePairInput input with
  | none => []
  | some (left, right) => [left, right]

/-- Parsing a hash input introduces at most two referenced digests. -/
theorem merkleReferences_length (input : ByteArray) : (merkleReferences input).length ≤ 2 := by
  unfold merkleReferences
  split <;> simp only [List.length_nil, List.length_cons] <;> omega

/-- Both children of every compression input are recorded as references. -/
theorem merkleReferences_pair (left right : Commit.Digest) :
    merkleReferences (Commit.operationBytes (.inr (left, right))) = [left, right] := by
  simp only [merkleReferences, Commit.operationBytes, decodePairInput_encode]

/-- Interpret a recovered raw preimage using the expected mixed-Merkle node stage. -/
def decodeOperationInput (stage : Stage) (input : ByteArray) : Option (Op (List K) Commit.Digest) :=
  match stage with
  | .leaf | .payload =>
      let values := decodeLeafInput input
      if Commit.leafBytes values = input then some (.inl values) else none
  | .children | .injection => (decodePairInput input).map Sum.inr

/-- Each correctly shaped operation is recovered from its exact raw hash input. -/
theorem decodeOperationInput_encode (position : Position) (operation : Op (List K) Commit.Digest)
    (shape : position.opShape operation = true) :
    decodeOperationInput position.stage (Commit.operationBytes operation) = some operation := by
  cases position with | mk depth index stage =>
    cases stage <;> cases operation <;>
      simp only [Position.opShape, Bool.false_eq_true] at shape
    all_goals simp only [decodeOperationInput, Commit.operationBytes, decodeLeafInput_encode,
      ↓reduceIte, decodePairInput_encode, Option.map_some]

/-- The first listed raw Keccak-256 input with a digest. -/
def lookupInput (inputs : List ByteArray) (digest : Commit.Digest) : Option ByteArray :=
  (inputs.find? fun input => Commit.hash input == digest)

/-- The dictionary of listed hash inputs: a digest's first listed preimage, decoded at the requested
node stage. A missing or malformed preimage predicts the empty leaf. -/
def dictionary (inputs : List ByteArray) : Commit.Predict :=
  let hashed := inputs.map fun input => (Commit.hash input, input)
  fun stage digest =>
    (((hashed.find? fun entry => entry.1 == digest).map Prod.snd).bind
      (decodeOperationInput stage)).getD (.inl [])

/-- Hashing every listed input once preserves the first-preimage lookup. -/
theorem dictionary_eq (inputs : List ByteArray) (stage : Stage) (digest : Commit.Digest) :
    dictionary inputs stage digest =
      ((lookupInput inputs digest).bind (decodeOperationInput stage)).getD (.inl []) := by
  have predicate : ((fun entry : Commit.Digest × ByteArray => entry.1 == digest) ∘
      fun input => (Commit.hash input, input)) = fun input => Commit.hash input == digest := rfl
  have projection : (Prod.snd ∘ fun input : ByteArray => (Commit.hash input, input)) = id := rfl
  simp only [dictionary, lookupInput, List.find?_map, Option.map_map, predicate, projection,
    Option.map_id]
  rfl

/-- Index listed inputs by digest bytes, keeping each digest's first listed preimage. -/
def inputIndex (inputs : List ByteArray) : Std.HashMap (List UInt8) ByteArray :=
  inputs.foldl (fun index input => index.insertIfNew (Commit.hash input).toList input) ∅

/-- Folding first-preimage insertions keeps every earlier entry and adds the first new match. -/
theorem inputIndex_fold (inputs : List ByteArray) (index : Std.HashMap (List UInt8) ByteArray)
    (key : List UInt8) :
    (inputs.foldl (fun index input => index.insertIfNew (Commit.hash input).toList input) index)[key]? =
      index[key]?.or (inputs.find? fun input => (Commit.hash input).toList == key) := by
  induction inputs generalizing index with
  | nil => simp only [List.foldl_nil, List.find?_nil, Option.or_none]
  | cons input rest ih =>
    rw [List.foldl_cons, ih, Std.HashMap.getElem?_insertIfNew, List.find?_cons]
    by_cases same : (Commit.hash input).toList = key
    · subst same
      by_cases present : (Commit.hash input).toList ∈ index
      · simp [present]
      · simp [present]
    · have different : ((Commit.hash input).toList == key) = false := by simpa using same
      simp [different]

/-- The digest index answers exactly the first listed preimage. -/
theorem inputIndex_get (inputs : List ByteArray) (digest : Commit.Digest) :
    (inputIndex inputs)[digest.toList]? = lookupInput inputs digest := by
  have predicate : (fun input => (Commit.hash input).toList == digest.toList) =
      fun input => Commit.hash input == digest := by
    funext input
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Vector.toList_inj]
  simp only [inputIndex, inputIndex_fold, Std.HashMap.getElem?_empty, Option.none_or, lookupInput,
    predicate]

/-- The dictionary reads a digest index built once from the listed inputs. -/
def dictionaryIndexed (inputs : List ByteArray) : Commit.Predict :=
  let index := inputIndex inputs
  fun stage digest => ((index[digest.toList]?).bind (decodeOperationInput stage)).getD (.inl [])

/-- Indexing preserves every dictionary answer. -/
@[csimp] theorem dictionary_code : @dictionary = @dictionaryIndexed := by
  funext inputs stage digest
  rw [dictionary_eq]
  simp only [dictionaryIndexed, inputIndex_get]

end LeanVmSecurity.Wire

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Codec
public import LeanVmSecurity.Commit.Masked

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

end LeanVmSecurity.Wire

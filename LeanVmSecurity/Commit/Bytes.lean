/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Semantics.Keccak

/-! Byte encodings of leanMultisig revision `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`,
`crates/fiat_shamir/src/merkle.rs` and annex B. Initial K interleaving is reversed;
later E interleaving keeps its order and writes three little-endian limbs per element. -/

namespace LeanVmSecurity.Commit
open LeanVmSecurity.Field LeanVmSecurity.Semantics
@[expose] public section

/-- A Keccak-256 digest, with exactly 32 bytes. -/
abbrev Digest := Vector UInt8 32

/-- Eight little-endian bytes of a K limb. -/
def wordBytes (x : K) : List UInt8 :=
  (List.range 8).map fun j ↦ ((laneWord x >>> (8 * j).toUInt64) &&& 255).toUInt8

/-- Serialize leaf limbs without a length prefix or domain tag. -/
def leafBytes (xs : List K) : ByteArray := ⟨(xs.flatMap wordBytes).toArray⟩

/-- Fixed eight-byte limb encoding uniquely determines the entire leaf word list. -/
theorem leafBytes_injective : Function.Injective leafBytes := by sorry

/-- Read a little-endian word at byte offset `offset`. -/
def readWord (bytes : ByteArray) (offset : ℕ) : UInt64 :=
  (List.range 8).foldl (fun w j ↦ w ||| (bytes[offset + j]!.toUInt64 <<< (8 * j).toUInt64)) 0

/-- Keccak-256 with Ethereum's `0x01 … 0x80` padding and a 136-byte rate. -/
def hash (bytes : ByteArray) : Digest :=
  ⟨(VCVio.Algorithms.Keccak.keccak256 bytes).data, by
    simp only [VCVio.Algorithms.Keccak.keccak256, VCVio.Algorithms.Keccak.squeeze,
      Array.size_ofFn]⟩

/-- Leaf hashing includes every reconstructed leading zero limb. -/
def hashLeaf (xs : List K) : Digest := hash (leafBytes xs)

/-- Node hashing has no tag: Keccak-256 of the ordered 64-byte concatenation. -/
def compress (left right : Digest) : Digest := hash ⟨left.toArray ++ right.toArray⟩

/-- Initial leaf image: reversed live interleaving, preceded by the omitted zero lanes. -/
def initialLeaf (width : ℕ) (live : List K) : List K :=
  List.replicate (width - live.length) 0 ++ live.reverse

/-- Extension leaf image: forward interleaving, each E as `(c0,c1,c2)`. -/
def extensionLeaf (row : List E) : List K :=
  row.flatMap fun x ↦ [x.limb 0, x.limb 1, x.limb 2]

/-- Transported rows omit only the announced zero prefix; they already have wire lane order. -/
def restoreLeaf (leafWords : ℕ) (row : List K) : List K :=
  List.replicate (leafWords - row.length) 0 ++ row

/-- A digest is carried by two E scalars, each with a zero third limb. -/
def digestScalars (digest : Digest) : List E :=
  let bytes := ByteArray.mk digest.toArray
  [E.ofLimbs (wordLane (readWord bytes 0)) (wordLane (readWord bytes 8)) 0,
   E.ofLimbs (wordLane (readWord bytes 16)) (wordLane (readWord bytes 24)) 0]

/-- The fixed-width digest transport is injective; it does not distinguish roots from scalar pairs. -/
theorem digestScalars_injective : Function.Injective digestScalars := by sorry

end
end LeanVmSecurity.Commit

/-
Copyright (c) 2026 leanEthereum.
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Signatures.Xmss.Scheme
public import LeanVmSecurity.Signatures.Sphincs.Scheme
public import LeanVmSecurity.Commit.Bytes

/-! Executable Keccak instantiations of the pinned leanMultisig signature schemes and their
exact fixed-width Rust signature encodings. SPHINCS layers are serialized bottom first. -/

@[expose] public section
namespace LeanVmSecurity.Signatures

/-- Read a fixed-width little-endian integer; bytes outside the input contribute zero. -/
def readLE (width : Nat) (bytes : ByteArray) (offset : Nat) : BitVec (8 * width) :=
  BitVec.ofNat (8 * width) ((List.range width).foldl (fun value i =>
    value + (bytes.data[offset + i]?.getD 0).toNat * 256 ^ i) 0)

/-- The full 256-bit Keccak output, interpreted in the schemes' little-endian convention. -/
def keccak (input : List UInt8) : BitVec 256 :=
  readLE 32 ⟨(Commit.hash ⟨input.toArray⟩).toArray⟩ 0

namespace Xmss

/-- Decode `root || P` from a 32-byte public key. -/
def publicKey (bytes : Commit.Digest) : PublicKey :=
  ⟨readLE 16 ⟨bytes.toArray⟩ 0, readLE 16 ⟨bytes.toArray⟩ 16⟩

/-- Decode the leaf index and two 1,200-byte layers, rejecting every other input size. -/
def parseSignature (bytes : ByteArray) : Option Signature :=
  if bytes.size = 2404 then
    some {
      leafIndex := (readLE 4 bytes 0).toFin
      layers := fun lay => {
        randomness := readLE 16 bytes (4 + 1200 * lay.val)
        chainValues := fun chain => readLE 16 bytes (20 + 1200 * lay.val + 16 * chain.val)
        path := fun level => readLE 16 bytes (948 + 1200 * lay.val + 16 * level.val) } }
  else none

/-- The upstream verification algorithm with every hash call answered by actual Keccak-256. -/
def verifyKeccak (key : PublicKey) (message : Message) (signature : Signature) : Bool :=
  letI : HasQuery HashSpec Id := ⟨fun input => pure (keccak input)⟩
  (Concrete.verify key message signature : Id Bool)

end Xmss

namespace Sphincs

attribute [local instance] productionParams

/-- Decode `root || P` from a 32-byte public key. -/
def publicKey (bytes : Commit.Digest) : PublicKey :=
  ⟨readLE 16 ⟨bytes.toArray⟩ 0, readLE 16 ⟨bytes.toArray⟩ 16⟩

/-- The byte offset of layer `lay`, with the bottom layer numbered two and serialized first. -/
def layerOffset (lay : Layer) : Nat :=
  4240 + (2 - lay.val) * 1156

/-- Decode the 7,740-byte production signature: randomizer, FORS openings and bottom-first layers. -/
def parseSignature (bytes : ByteArray) : Option Signature :=
  if bytes.size = 7740 then
    some {
      randomness := readLE 16 bytes 0
      fors := fun tree => {
        secret := readLE 16 bytes (16 + 176 * tree.val)
        path := fun level => readLE 16 bytes (32 + 176 * tree.val + 16 * level.val) }
      layers := fun lay => {
        counter := readLE 4 bytes (layerOffset lay)
        chainValues := fun chain => readLE 16 bytes (layerOffset lay + 4 + 16 * chain.val)
        path := fun level => readLE 16 bytes (layerOffset lay + 1028 + 16 * level.val) } }
  else none

/-- The upstream production verification algorithm with actual Keccak-256 in the hash oracle. -/
def verifyKeccak (key : PublicKey) (message : Message) (signature : Signature) : Bool :=
  letI : HasQuery HashSpec Id := ⟨fun input => pure (keccak input)⟩
  (Concrete.verify key message signature : Id Bool)

end Sphincs

/-- Verify the exact raw XMSS signature of a 32-byte message under a 32-byte public key. -/
def verifyXmss (key message : Commit.Digest) (bytes : ByteArray) : Bool :=
  match Xmss.parseSignature bytes with
  | none => false
  | some signature => Xmss.verifyKeccak (Xmss.publicKey key)
      (readLE 32 ⟨message.toArray⟩ 0) signature

/-- Verify the exact raw production SPHINCS signature of a 32-byte message. -/
def verifySphincs (key message : Commit.Digest) (bytes : ByteArray) : Bool :=
  match Sphincs.parseSignature bytes with
  | none => false
  | some signature => Sphincs.verifyKeccak (Sphincs.publicKey key)
      (readLE 32 ⟨message.toArray⟩ 0) signature

end LeanVmSecurity.Signatures

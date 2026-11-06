/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Codec
public import LeanVmSecurity.Commit.Merkle

/-! Fixed-integer bincode transport of `fiat_shamir::Proof` and its pruned Merkle batches. -/

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field

/-- Bytes consumed by the deployed aggregate's fixed-integer bincode decoder. -/
abbrev ProofBytes := ByteArray

/-- One serialized pruned batch, with all Rust vector lengths representable. -/
structure Batch where
  /-- Distinct ascending rows; the verifier derives their query positions. -/
  rows : BoundedList (BoundedList K)
  /-- Shared sibling digests, bottom level first. -/
  siblings : BoundedList Commit.Digest

/-- Forget only the serialization bounds when checking the typed Merkle batch. -/
def Batch.pruned (batch : Batch) : Commit.Pruned :=
  ⟨batch.rows.val.map Subtype.val, batch.siblings.val⟩

/-- Production pruned batch codec: vector of rows, then vector of sibling digests. -/
def batch : Codec Batch UInt8 :=
  ((sequence (sequence word)).prod (sequence (bytes 32))).map
    { toFun := fun value => ⟨value.1, value.2⟩
      invFun := fun value => (value.rows, value.siblings)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Production proof transport before protocol interpretation; no challenges are transmitted. -/
structure Transport where
  /-- The 24-byte extension-field scalar stream. -/
  stream : BoundedList E
  /-- Pruned Merkle batches in opening-phase order. -/
  merkle : BoundedList Batch

/-- Exact fixed-integer bincode codec of `fiat_shamir::transcript::Proof`. -/
def transport : Codec Transport UInt8 := ((sequence scalar).prod (sequence batch)).map
  { toFun := fun value => ⟨value.1, value.2⟩
    invFun := fun value => (value.stream, value.merkle)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Canonical production proof encoding, including every bincode vector length. -/
def Transport.serialize (proof : Transport) : ProofBytes := ⟨(transport.write proof).toArray⟩

/-- Deserialize exactly one production proof, rejecting any trailing bytes. -/
def parseTransport (input : ProofBytes) : Option Transport :=
  (transport.read input.data.toList).bind fun (value, rest) =>
    if rest.isEmpty then some value else none

/-- Canonical transport round-trips through the exact-length bincode parser. -/
theorem parseTransport_serialize (proof : Transport) :
    parseTransport proof.serialize = some proof := by
  have parsed : transport.read (transport.write proof) = some (proof, []) := by
    simpa only [List.append_nil] using transport.read_write proof []
  change (transport.read (transport.write proof)).bind _ = _
  rw [parsed]
  rfl

end LeanVmSecurity.Wire

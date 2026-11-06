/-
Copyright (c) 2026 leanEthereum.
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Signatures.Verify
public import LeanVmSecurity.Recursion.Statement
meta import LeanVmSecurity.Signatures.Verify
meta import LeanVmSecurity.Recursion.Statement

/-! Independent pinned Rust known answers exercise both complete signature verifiers and raw
signature decoding. Mutations cover every serialized field and both signature lengths. -/

@[expose] public section
namespace LeanVmSecurityTests.Signatures

open LeanVmSecurity LeanVmSecurity.Signatures LeanVmSecurity.Recursion

/-- Load an exact-width public key or message from the pinned fixture. -/
def readDigest (path : System.FilePath) : IO Commit.Digest := do
  let bytes ← IO.FS.readBinFile path
  if h : bytes.data.size = 32 then pure ⟨bytes.data, h⟩
  else throw (IO.userError s!"expected 32 bytes at {path}")

/-- Verify a known answer, reject truncated or extended encodings, and reject field mutations. -/
def checkScheme (scheme : String) (verify : Commit.Digest → Commit.Digest → ByteArray → Bool)
    (offsets : List Nat) : IO Unit := do
  let key ← readDigest s!"tests/fixtures/signatures/{scheme}_key.bin"
  let message ← readDigest s!"tests/fixtures/signatures/{scheme}_message.bin"
  let signature ← IO.FS.readBinFile s!"tests/fixtures/signatures/{scheme}_signature.bin"
  IO.println s!"{scheme}: checking Rust known answer"
  unless verify key message signature do
    throw (IO.userError s!"{scheme}: Rust known answer rejected")
  IO.println s!"{scheme}: known answer accepted; checking corruptions"
  if verify key message ⟨signature.data.pop⟩ || verify key message (signature ++ ⟨#[0]⟩) then
    throw (IO.userError s!"{scheme}: noncanonical signature length accepted")
  for offset in offsets do
    let mutated := signature.set! offset (signature[offset]! ^^^ 1)
    if verify key message mutated then
      throw (IO.userError s!"{scheme}: corrupted signature accepted at byte {offset}")
  let changedMessage := message.set 0 (message[0] ^^^ 1)
  let changedRoot := key.set 0 (key[0] ^^^ 1)
  let changedParameter := key.set 16 (key[16] ^^^ 1)
  if verify key changedMessage signature || verify changedRoot message signature ||
      verify changedParameter message signature then
    throw (IO.userError s!"{scheme}: changed claim accepted")
  IO.println s!"{scheme}: signature and claim corruptions rejected"

#eval! checkScheme "xmss" verifyXmss [0, 4, 20, 948, 1204, 1220, 2148, 2388]
-- The arithmetic bounds occur only in erased proof fields.
#eval! checkScheme "sphincs" verifySphincs [0, 16, 32, 4240, 4244, 5268, 5396, 6424, 6552, 7580]

/-- A repeated-byte claim makes the commitment's fixed-width ordering visible. -/
def repeatedClaim (byte : UInt8) : SignatureClaim :=
  ⟨Vector.replicate 32 byte, Vector.replicate 32 byte⟩

#guard (claimListBytes [repeatedClaim 2, repeatedClaim 1]).size = 128
#guard claimListBytes [repeatedClaim 2, repeatedClaim 1] =
  claimListBytes [repeatedClaim 1, repeatedClaim 2]
#guard claimListDigest [repeatedClaim 1] ≠ claimListDigest [repeatedClaim 1, repeatedClaim 1]
#guard claimListDigest [] = #v[0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c,
  0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7, 0x03, 0xc0, 0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82,
  0x27, 0x3b, 0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85, 0xa4, 0x70]

end LeanVmSecurityTests.Signatures

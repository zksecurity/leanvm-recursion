/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Transport
public import LeanVmSecurity.Signatures.Verify
public import LeanVmSecurity.Recursion.Statement
meta import LeanVmSecurity.Wire.Transport
meta import LeanVmSecurity.Signatures.Verify
meta import LeanVmSecurity.Recursion.Statement

/-! Real aggregation transport, statement binding, production signatures and layout regressions. -/
@[expose] public section
namespace LeanVmSecurityTests.Aggregation
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion

/-- Fail fixture validation with the concrete binding that failed. -/
def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"aggregation fixture: {label}")

/-- Decode one fixed-width published claim list. -/
def claims (bytes : ByteArray) : IO (List SignatureClaim) := do
  check "claim list width" (bytes.size % 64 == 0)
  return (List.range (bytes.size / 64)).map fun i =>
    ⟨Vector.ofFn (fun j => bytes[64 * i + j.val]!),
      Vector.ofFn (fun j => bytes[64 * i + 32 + j.val]!)⟩

/-- Check the actual proof transport, public digest and all raw signatures of one node. -/
def node (name : String) (rawCount : Nat) : IO (ByteArray × List SignatureClaim) := do
  let directory := s!"tests/fixtures/aggregation/{name}"
  let bytes ← IO.FS.readBinFile s!"{directory}/proof.bin"
  let some proof := Wire.parseTransport bytes | throw (IO.userError "aggregation transport rejected")
  check "canonical transport" (proof.serialize == bytes)
  let layout ← IO.FS.readBinFile s!"{directory}/layout.bin"
  check "layout width" (layout.size == 64)
  let expected := (List.range 8).map fun i => ofK (wordLane (Commit.readWord layout (8 * i)))
  check "announced layout" (proof.stream.val.take 8 == expected)
  let statement ← IO.FS.readBinFile s!"{directory}/statement.bin"
  let input ← IO.FS.readBinFile s!"{directory}/public_input.bin"
  check "statement digest" (⟨(Commit.hash statement).toArray⟩ == input)
  let published ← claims (← IO.FS.readBinFile s!"{directory}/xmss-claims.bin")
  check "strictly ordered XMSS claims"
    ((published.zip published.tail).all fun (a, b) => decide (a.orderKey < b.orderKey))
  check "empty SPHINCS list" ((← IO.FS.readBinFile s!"{directory}/sphincs-claims.bin").isEmpty)
  for i in [:rawCount] do
    let signature ← IO.FS.readBinFile s!"{directory}/xmss-{i}.bin"
    check "raw signature width" (signature.size == 2468)
    let some claim := (← claims (signature.extract 0 64)).head? |
      throw (IO.userError "missing raw signature claim")
    check "raw signature publication" (published.contains claim)
    check "production XMSS verification"
      (Signatures.verifyXmss claim.publicKey claim.message (signature.extract 64 signature.size))
  return (layout, published)

/-- The honest tree has two closed leaves, five distinct publications and differing node layouts. -/
def fixture : IO Unit := do
  let (leftLayout, left) ← node "left" 2
  let (rightLayout, right) ← node "right" 2
  let (parentLayout, parent) ← node "parent" 1
  check "closed leaf publications" (left.length == 2 && right.length == 2)
  check "parent publication count" (parent.length == 5)
  check "child publications retained" ((left ++ right).all parent.contains)
  check "real tree requires differing layouts" (parentLayout != leftLayout && parentLayout != rightLayout)
  check "leaf memory log" (Commit.readWord leftLayout 0 == 19 && Commit.readWord rightLayout 0 == 19)
  check "parent memory log" (Commit.readWord parentLayout 0 == 20)

#eval fixture

end LeanVmSecurityTests.Aggregation

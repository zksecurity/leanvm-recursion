/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Reader
public import LeanVmSecurity.Wire.Recursion

/-! Independent memory-reader differentials for the real aggregation tree. -/

set_option smartUnfolding false
set_option maxRecDepth 8192
@[expose] public section
namespace LeanVmSecurity.AggregationReaderBench
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion

/-- Fail a differential with its concrete label. -/
def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"guest reader: {label}")

/-- Time a fully forced reader or comparison phase. -/
def timed (label : String) (action : Unit → IO α) : IO α := do
  IO.println s!"{label}: start"
  (← IO.getStdout).flush
  let start ← IO.monoMsNow
  let result ← action ()
  IO.println s!"{label}: {(← IO.monoMsNow) - start} ms"
  (← IO.getStdout).flush
  return result

/-- Decompress fixture input in memory. -/
def compressed (path : String) : IO ByteArray := do
  let child ← IO.Process.spawn { cmd := "gzip", args := #["-dc", path], stdout := .piped }
  let bytes ← child.stdout.readBinToEnd
  check "gzip" ((← child.wait) == 0)
  return bytes

/-- Decode the public program and certify its typed sentinel property in the kernel. -/
def setup (bytecode : ByteArray) : IO Setup := do
  let some program := Commit.decodeProgram bytecode | throw (IO.userError "invalid bytecode")
  if safe : SentinelSafe program then
    return ⟨program, Instance.productionChoices, (Arithmetization.wellFormedBytecode_iff program).mpr safe⟩
  else throw (IO.userError "invalid sentinel")

/-- Exact fixture claim decoding, used only as the expected comparison value. -/
def claims (bytes : ByteArray) : List SignatureClaim :=
  (List.range (bytes.size / 64)).map fun i =>
    ⟨Vector.ofFn (fun j => bytes[64 * i + j.val]!),
      Vector.ofFn (fun j => bytes[64 * i + 32 + j.val]!)⟩

/-- Compare every reconstructed record with independent published fixture bytes. -/
def compare (setup : Setup) (name : String) (decoded : GuestReader.Decoded setup)
    (announcement : Compiled.Announcement) : IO Unit := do
  let directory := s!"tests/fixtures/aggregation/{name}"
  check "published XMSS lists" (decoded.xmss == claims (← IO.FS.readBinFile s!"{directory}/xmss-claims.bin"))
  check "published SPHINCS lists" (decoded.sphincs == claims (← IO.FS.readBinFile s!"{directory}/sphincs-claims.bin"))
  let statement := decoded.statement announcement
  check "statement preimage" (statement.published.preimage == (← IO.FS.readBinFile s!"{directory}/statement.bin"))
  check "public input" (⟨statement.digest.toArray⟩ == (← IO.FS.readBinFile s!"{directory}/public_input.bin"))
  for (signature, i) in decoded.data.xmss.zipIdx do
    let expected ← IO.FS.readBinFile s!"{directory}/xmss-{i}.bin"
    check "reconstructed XMSS raw bytes" (⟨signature.claim.bytes.toArray⟩ ++ signature.bytes == expected)
    check "reconstructed XMSS verification" (Signatures.verifyXmss signature.claim.publicKey signature.claim.message signature.bytes)
  let children := if name == "parent" then ["left", "right"] else []
  check "child count" (decoded.data.children.length == children.length)
  check "reconstructed transport count" (decoded.childBytes.length == children.length)
  for ((child, bytes), childName) in (decoded.data.children.zip decoded.childBytes).zip children do
    check "child statement preimage" (child.statement.published.preimage == (← IO.FS.readBinFile s!"tests/fixtures/aggregation/{childName}/statement.bin"))
    check "child proof transport byte equality" (bytes == (← IO.FS.readBinFile s!"tests/fixtures/aggregation/{childName}/proof.bin"))
  let coverage := fun (table : CoverageTable) published support =>
    let all := published ++ table.extras
    table.assignment.length == support.length &&
      table.assignment.zipIdx.all (fun (slot, i) => all[slot]? == support[i]?) &&
      table.assignment.mergeSort (· ≤ ·) == List.range all.length
  check "XMSS coverage" (coverage decoded.data.xmssCoverage decoded.xmss decoded.data.xmssSupport)
  check "SPHINCS coverage" (coverage decoded.data.sphincsCoverage decoded.sphincs decoded.data.sphincsSupport)
  IO.println s!"{name}: {decoded.data.xmss.length} reconstructed XMSS signatures; {children.length} byte-exact child transports; coverage and public binding passed"
  unless children.isEmpty do IO.println s!"batch replay: {setup.variables} rounds; {2 * setup.variables} message scalars; fresh-before-carried lambda order"

/-- Exercise all reader obligations before the more expensive retained-tree extraction run. -/
def run : IO Unit := do
  let root := "tests/fixtures/aggregation"
  let bytecode ← compressed s!"{root}/bytecode.bin.gz"
  let setup ← timed "guest decode" fun _ => setup bytecode
  for name in ["left", "right", "parent"] do
    let directory := s!"{root}/{name}"
    let image ← compressed s!"{directory}/memory.bin.gz"
    let input := Wire.statementInput (← IO.FS.readBinFile s!"{directory}/public_input.bin")
    let layout ← IO.FS.readBinFile s!"{directory}/layout.bin"
    let expected ← IO.FS.readBinFile s!"{directory}/proof.bin"
    let some announcement := Wire.parseAnnouncement expected | throw (IO.userError "announcement")
    let decoded ← timed s!"{name} memory reader" fun _ => IO.ofExcept
      (GuestReader.decodeImage setup (Commit.readWord layout 0).toNat (2 ^ 32) input image)
    timed s!"{name} reader comparisons" fun _ => compare setup name decoded announcement
  IO.println "all guest-reader comparisons passed"

end LeanVmSecurity.AggregationReaderBench

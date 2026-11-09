/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Reader
public import LeanVmSecurity.Wire.Recursion

/-! Rejected memory encodings and inherited DA publication boundaries. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestReader
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Recursion
open LeanVmSecurity.Recursion.GuestReader LeanVmSecurity.Prover

/-- Fail the regression at the concrete decoding boundary. -/
def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"guest reader regression: {label}")

/-- Build a finite test advice view with checked array indices. -/
def testSpan (values : Array E) : Span :=
  ⟨values.size, fun i => match values[i]? with
    | some value => .ok value
    | none => .error "test advice outside array"⟩

/-- Parsing a demanded prefix does not read an unavailable advertised suffix. -/
def lazyAdvice : IO Unit := do
  let stream : Span := ⟨GuestLayout.streamCells, fun i =>
    if i < 2 then .ok (ofK (K.ofBits (i + 1))) else .error "unused stream suffix read"⟩
  let parser : List E → Option (E × List E) := fun input => match input with
    | a :: b :: rest => some (a + b, rest)
    | _ => none
  let ((value, rest), consumed) ← IO.ofExcept (parseSpan stream parser)
  check "parse only demanded scalar prefix" (value == ofK (K.ofBits 3) && rest.isEmpty && consumed.length == 2)
  let caps : Span := ⟨4, fun _ => .error "unused cap cell read"⟩
  let path : Span := ⟨4, fun i =>
    if i == 2 || i == 3 then .ok 0 else .error "unused path half read"⟩
  let data : Channels := ({} : Channels).insert "merkle_leaf_rows" [testSpan #[ofK 1]]
    |>.insert "merkle_children" [path]
  let _ ← IO.ofExcept ((prunedBatch 1 1 1 [0] caps).run' data)
  check "empty subregion never reads backing storage"
    ((Span.mk 0 (fun _ => .error "empty region read")).cells 0 0 == .ok #[])

/-- Reject malformed addresses, scalar encodings and inconsistent duplicate Merkle advice. -/
def rejectedEncodings : IO Unit := do
  lazyAdvice
  if capacity : 24 * 64 < USize.size then
    let book ← IO.ofExcept ((Fast.WordBook.build 64 capacity).mapError (fun e => s!"{repr e}"))
    let memory : GuestReader.Memory := ⟨⟨Array.replicate (24 * 32) 0⟩, 32, 64, book⟩
    check "last bounded generator power" ((memory.log (ofK (gpow 31))).toOption == some 31)
    check "code capacity cannot widen memory pointers" (memory.log (ofK (gpow 32))).toOption.isNone
    check "extension-valued pointer" (memory.log (E.ofLimbs 1 1 0)).toOption.isNone
    check "zero is not a generator power" (memory.log 0).toOption.isNone
    check "bounded child count" ((memory.count (ofK (gpow 16)) GuestLayout.maxChildren).toOption == some 16)
    check "exclusive child cap" (memory.count (ofK (gpow 17)) GuestLayout.maxChildren).toOption.isNone
    check "read crosses memory boundary" (memory.cells 31 2).toOption.isNone
    check "canonical digest cells" (cellBytes (E.ofLimbs 0 0 1)).toOption.isNone
    check "missing advice" ((pop "meta" GuestLayout.metaCells).run' {}).toOption.isNone
    let malformed : Channels := ({} : Channels).insert "meta" [testSpan #[0]]
    check "wrong advice width" ((pop "meta" GuestLayout.metaCells).run' malformed).toOption.isNone
    let contradictory : Channels := ({} : Channels).insert "merkle_leaf_rows" [testSpan #[ofK 1], testSpan #[ofK 2]]
      |>.insert "merkle_children" [testSpan #[]]
    check "duplicate Merkle rows disagree"
      ((prunedBatch 1 1 1 [0, 0] (testSpan (Array.replicate 8 0))).run' contradictory).toOption.isNone
    let table ← IO.ofExcept sites
    check "all compiler witness sites" (table.toList.foldl (fun total entry => total + entry.2.length) 0 == 43332)
  else throw (IO.userError "machine index size")

/-- Inherited digests bind the same public bytes while native verification demands their preimage. -/
def inheritedDa : IO Unit := do
  let claim : DaClaim := ⟨Vector.replicate 32 7,
    (Transcript.squeeze (Transcript.seedDigests
      (Commit.hash "leanDA/rs-membership/v1".toUTF8) (Vector.replicate 32 7))).1⟩
  let inherited : DaPublication := .digest (daDigest (.some claim))
  check "inherited digest preserves public binding" (daDigest inherited == daDigest (.some claim))
  check "native DA preimage binding" (Wire.Recursive.daBound (.some claim))
  check "opaque digest cannot discharge native binding" (!Wire.Recursive.daBound inherited)
  check "absent DA arm" (Wire.Recursive.daBound .none)


end LeanVmSecurityTests.GuestReader

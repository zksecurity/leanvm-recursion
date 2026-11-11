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
  let _ ← IO.ofExcept ((occurrenceBatch 1 1 [0] caps).run' data)
  check "empty subregion never reads backing storage"
    ((Span.mk 0 (fun _ => .error "empty region read")).cells 0 0 == .ok #[])

/-- Coherent full leaves need not admit the compressed transport's omitted zero padding. -/
def fullLeafRecoveryGap : IO Unit := do
  let full : List K := 1 :: List.replicate 63 0
  let restored : List K := List.replicate 64 0
  let leaf := Commit.hashLeaf full
  let parent := Commit.compress leaf leaf
  let root := Commit.compress parent parent
  let leafCells := (Commit.digestScalars leaf).toArray
  let parentCells := (Commit.digestScalars parent).toArray
  let caps : Span := ⟨16, fun i =>
    if i == 10 || i == 11 then .ok leafCells[i - 10]!
    else if i == 6 || i == 7 then .ok parentCells[i - 6]!
    else .error "unused coherent cap cell read"⟩
  let leafRows := List.replicate 4 (testSpan (full.map ofK).toArray)
  let advice : Channels := ({} : Channels).insert "merkle_leaf_rows" leafRows
    |>.insert "merkle_children" (List.replicate 4 (testSpan #[]))
  let occurrences ← IO.ofExcept ((occurrenceBatch 2 64 [0, 0, 0, 0] caps).run' advice)
  check "retain full nonzero leaf prefixes" (occurrences.paths.map (·.leaf) == List.replicate 4 full)
  check "coherent full occurrence acceptance" (occurrences.accepts 2 64 root)
  check "full-width pruning keeps the authenticated root"
    (Commit.accepts 2 64 64 occurrences.queries (Commit.prune 2 occurrences.paths) root)
  let paddedLeaf := Commit.hashLeaf restored
  let paddedParent := Commit.compress paddedLeaf leaf
  let paddedRoot := Commit.compress paddedParent parent
  check "zero restoration changes the recovered path root" (root != paddedRoot)
  let recoveredFull : Commit.Pruned := ⟨[List.replicate 46 0], [leaf, parent]⟩
  check "coherent path compression rejects after zero restoration"
    (!Commit.accepts 2 46 64 [0, 0, 0, 0] recoveredFull root)
  let nodeBytes := fun left right : Commit.Digest => ByteArray.mk (left.toArray ++ right.toArray)
  let inputs := [Commit.leafBytes full, Commit.leafBytes restored,
    nodeBytes leaf leaf, nodeBytes parent parent, nodeBytes paddedLeaf leaf, nodeBytes paddedParent parent]
  check "no collision in the full or zero-restored tree inputs"
    (inputs.all fun left => inputs.all fun right => left == right || Commit.hash left != Commit.hash right)
  let minimal : OccurrenceBatch := ⟨[⟨0, [1, 0], []⟩]⟩
  let recovered : Commit.Pruned := ⟨[[0]], []⟩
  check "minimal full occurrence accepts" (minimal.accepts 0 2 (Commit.hashLeaf [1, 0]))
  check "minimal zero-restored compression rejects"
    (!Commit.accepts 0 1 2 [0] recovered (Commit.hashLeaf [1, 0]))

/-- Reject malformed addresses, scalar encodings and inconsistent duplicate Merkle advice. -/
def rejectedEncodings : IO Unit := do
  lazyAdvice
  fullLeafRecoveryGap
  let memory : GuestReader.Memory := ⟨⟨Array.replicate (24 * 32) 0⟩, 5⟩
  let unused : Site := ⟨"unused", false, 1000, 0, 0⟩
  let metadata := ({} : Std.HashMap Nat (List Site)).insert 0 [unused]
  let recovered ← IO.ofExcept (eventsAt memory metadata 1 [⟨gpow 0, 0⟩])
  check "event recovery does not resolve an unused frame"
    (recovered.size == 1 && match recovered[0]? with
      | some event => event.destination.cells 0 0 == .ok #[]
      | none => false)
  check "last bounded generator power" ((memory.log (ofK (gpow 31))).toOption == some 31)
  check "outside the semantic memory domain" (memory.log (ofK (gpow 32))).toOption.isNone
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
    |>.insert "merkle_children" [testSpan #[], testSpan #[]]
  let occurrences ← IO.ofExcept
    ((occurrenceBatch 1 1 [0, 0] (testSpan (Array.replicate 8 0))).run' contradictory)
  check "decoded occurrences preserve disagreeing rows"
    (occurrences.paths.map (·.leaf) == [[1], [2]])
  check "pruning keeps the first row at a position"
    ((Commit.prune 1 occurrences.paths).leafData == [[1]])
  let table := sites
  check "all compiler witness sites" (table.toList.foldl (fun total entry => total + entry.2.length) 0 == 43332)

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

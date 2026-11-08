/-
Copyright (c) 2026 leanEthereum.
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Signatures
public import LeanVmSecurity.Wire.Announcement

/-! Invert expanded verifier advice to canonical fixed-integer bincode child proofs. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol

/-- Certify the bincode vector bound rather than truncate an oversized list. -/
def bounded {α : Type} (values : List α) : Except String (Wire.BoundedList α) :=
  if h : values.length < 2 ^ 64 then .ok ⟨values, h⟩ else .error "bincode vector too long"

/-- Decode a canonical digest from its two expanded extension cells. -/
def cellsDigest (values : Array E) (offset : Nat) : Except String Commit.Digest := do
  unless offset + 2 ≤ values.size do throw "missing digest cells"
  let bytes := (← cellBytes values[offset]!) ++ (← cellBytes values[offset + 1]!)
  return Vector.ofFn fun i : Fin 32 => bytes[i.val]!

/-- The pinned shared-cap depth; aggregation.rs line 969 and guest line 1465. -/
def capDepth (queries depth : Nat) : Nat := min (Nat.clog 2 queries) depth

/-- Full paths supply each sibling once to the canonical level-order pruning algorithm. -/
def prunedBatch (height rowWords leafWords : Nat) (queries : List Nat)
    (caps : Array E) : Decode Wire.Batch := do
  let cap := capDepth queries.length height
  unless caps.size == GuestLayout.orderedDigestCells * 2 ^ cap do throw "Merkle cap width"
  let mut rows : Std.HashMap Nat (List K) := {}
  let mut nodes : Std.HashMap (Nat × Nat) Commit.Digest := {}
  for query in queries do
    let full ← pop "merkle_leaf_rows" leafWords
    let row ← full.toList.mapM fun value => do
      unless value.limb 1 == 0 && value.limb 2 == 0 do throw "non-base-field Merkle row"
      return value.limb 0
    unless (row.take (leafWords - rowWords)).all (· == 0) do throw "nonzero omitted Merkle prefix"
    let row := row.drop (leafWords - rowWords)
    if let some prior := rows[query]? then
      unless prior == row do throw "inconsistent duplicate Merkle row"
    rows := rows.insert query row
    let path ← pop "merkle_children" (GuestLayout.orderedDigestCells * (height - cap))
    for level in [:height] do
      let sibling ← if level < height - cap then
          cellsDigest path (GuestLayout.orderedDigestCells * level + if query / 2 ^ level % 2 == 0 then 2 else 0)
        else
          cellsDigest caps (2 * (((2 ^ height + query) / 2 ^ level) ^^^ 1))
      let key := (level, (query / 2 ^ level) ^^^ 1)
      if let some prior := nodes[key]? then
        unless prior == sibling do throw "inconsistent shared Merkle sibling"
      nodes := nodes.insert key sibling
  let positions := Commit.positions queries
  let rowData ← positions.mapM fun index => do
    let some row := rows[index]? | throw "missing queried Merkle row"
    bounded row
  let mut active := positions
  let mut siblings := []
  for level in [:height] do
    for index in active do
      unless active.contains (index ^^^ 1) do
        let some sibling := nodes[(level, index ^^^ 1)]? | throw "missing pruned Merkle sibling"
        siblings := sibling :: siblings
    active := (active.map (· / 2)).eraseDups
  return ⟨← bounded rowData, ← bounded siblings.reverse⟩

/-- The announcement is integer-valued advice, rather than exponent-encoded metadata. -/
def streamAnnouncement (stream : Array E) : Except String Compiled.Announcement := do
  unless 8 ≤ stream.size do throw "missing child announcement"
  for value in stream.extract 0 8 do
    unless value.limb 1 == 0 && value.limb 2 == 0 do throw "noninteger child announcement"
  let nat := fun i => (laneWord (stream[i]!.limb 0)).toNat
  return ⟨⟨fun i => nat (i.val + 1), nat 0⟩, nat 7⟩

/-- Reconstruct the consumed scalar prefix and every canonically pruned Merkle batch.
The scalar parser fixes the prefix length; transcript replay fixes all query positions. Expanded
rows and bottom-up ordered path pairs plus the shared caps fix all transport bytes (guest
lines 3343, 1465, 1359 and 1316; aggregation.rs lines 1261–1303). -/
def childTransport (setup : Setup) (bytecode : ByteArray) (input : PublicInput) : Decode (Compiled.CheckedAnnouncement setup.program × ByteArray) := do
  let stream ← pop "stream" GuestLayout.streamCells
  let announcement ← streamAnnouncement stream
  if valid : announcement.Valid setup.program then
    let checked : Compiled.CheckedAnnouncement setup.program := ⟨announcement, valid⟩
    let params := checked.params setup.choices input
    let wire := Wire.setupData params
    let some (messages, _) := (Wire.proofMessages wire).read stream.toList |
      throw "child scalar prefix cannot be parsed"
    let written := (Wire.proofMessages wire).write messages
    if fits : written.length < 2 ^ 64 then
      let skeleton : Wire.ProofBody wire := ⟨messages, fits, ⟨[], by decide⟩⟩
      let path := Wire.executionPath wire bytecode input skeleton
      let parts := Compose.splitPath (Compose.outerProtocol setup.program params.layout _)
        (Whir.opening E params.schedule) (wire.presentation.openedPath path []).2
      let queries := Compiled.whirQueries params.schedule parts.2
      let shapes := Compiled.treeShapes params.schedule params.initialRowWords
      unless queries.length == shapes.length do throw "child query phase count"
      let caps ← popAny "merkle_caps"
      let flags ← popAny "merkle_cap_active"
      let mut capOffset := 0
      let mut batches := []
      for (shape, positions) in shapes.zip queries do
        let width := GuestLayout.orderedDigestCells * 2 ^ capDepth positions.length shape.1
        let batch ← prunedBatch shape.1 shape.2.1 shape.2.2 positions
          (caps.extract capOffset (capOffset + width))
        batches := batch :: batches
        capOffset := capOffset + width
      unless capOffset == caps.size && flags.size * GuestLayout.orderedDigestCells == capOffset do throw "unused shared cap cells"
      let proof : Wire.ProofBody wire := ⟨messages, fits, ← bounded batches.reverse⟩
      return (checked, Wire.serialize proof)
    else throw "child scalar stream exceeds transport bound"
  else throw "invalid child announcement"

end LeanVmSecurity.Recursion.GuestReader

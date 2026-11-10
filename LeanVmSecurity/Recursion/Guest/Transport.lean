/-
Copyright (c) 2026 leanEthereum.
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Signatures
public import LeanVmSecurity.Recursion.Guest.Occurrences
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

/-- Decode only the two consumed canonical digest cells of a lazy advice view. -/
def spanDigest (span : Span) (offset : Nat) : Except String Commit.Digest := do
  cellsDigest (← span.cells offset 2) 0

/-- Read the scalar prefix until the production parser has consumed one complete value. -/
def parseSpan {α : Type} (span : Span) (parser : List E → Option α) : Except String (α × List E) :=
  loop span.size []
where
  /-- Extend a demanded prefix by one cell only when parsing needs more input. -/
  loop : Nat → List E → Except String (α × List E)
    | 0, reversed =>
      match parser reversed.reverse with
      | some value => .ok (value, reversed.reverse)
      | none => .error "child scalar prefix cannot be parsed"
    | remaining + 1, reversed =>
      match parser reversed.reverse with
      | some value => .ok (value, reversed.reverse)
      | none => do
          let value ← span.cell (span.size - (remaining + 1))
          loop remaining (value :: reversed)

/-- Successful incremental parsing returns a value accepted on the exact demanded prefix. -/
theorem parseSpan_sound {α : Type} (span : Span) (parser : List E → Option α)
    (value : α) (input : List E) (parsed : parseSpan span parser = .ok (value, input)) :
    parser input = some value := by
  suffices loopSound : ∀ remaining reversed value input,
      parseSpan.loop span parser remaining reversed = .ok (value, input) → parser input = some value by
    exact loopSound span.size [] value input parsed
  intro remaining
  induction remaining with
  | zero =>
    intro reversed value input result
    cases hp : parser reversed.reverse with
    | none => simp only [parseSpan.loop.eq_1, parseSpan.loop.eq_2, hp] at result; contradiction
    | some found =>
      simp only [parseSpan.loop.eq_1, parseSpan.loop.eq_2, hp, Except.ok.injEq, Prod.mk.injEq] at result
      obtain ⟨rfl, rfl⟩ := result
      exact hp
  | succ remaining ih =>
    intro reversed value input result
    cases hp : parser reversed.reverse with
    | some found =>
      simp only [parseSpan.loop.eq_1, parseSpan.loop.eq_2, hp, Except.ok.injEq, Prod.mk.injEq] at result
      obtain ⟨rfl, rfl⟩ := result
      exact hp
    | none =>
      cases hr : span.cell (span.size - (remaining + 1)) with
      | error message => simp only [parseSpan.loop.eq_1, parseSpan.loop.eq_2, hp, hr] at result; contradiction
      | ok cell =>
        simp only [parseSpan.loop.eq_1, parseSpan.loop.eq_2, hp, hr] at result
        exact ih (cell :: reversed) value input result

/-- The pinned shared-cap depth; aggregation.rs line 969 and guest line 1465. -/
def capDepth (queries depth : Nat) : Nat := min (Nat.clog 2 queries) depth

/-- Decode every full leaf and selected sibling path in query occurrence order. -/
def occurrenceBatch (height leafWords : Nat) (queries : List Nat) (caps : Span) : Decode OccurrenceBatch := do
  let cap := capDepth queries.length height
  unless caps.size == GuestLayout.orderedDigestCells * 2 ^ cap do throw "Merkle cap width"
  let mut paths := []
  for query in queries do
    let full ← pop "merkle_leaf_rows" leafWords
    let row ← full.toList.mapM fun value => do
      unless value.limb 1 == 0 && value.limb 2 == 0 do throw "non-base-field Merkle row"
      return value.limb 0
    let path ← popRegion "merkle_children" (GuestLayout.orderedDigestCells * (height - cap))
    let mut siblings := []
    for level in [:height] do
      let sibling ← if level < height - cap then
          spanDigest path (GuestLayout.orderedDigestCells * level + if query / 2 ^ level % 2 == 0 then 2 else 0)
        else
          spanDigest caps (2 * (((2 ^ height + query) / 2 ^ level) ^^^ 1))
      siblings := sibling :: siblings
    paths := ⟨query, row, siblings.reverse⟩ :: paths
  return ⟨paths.reverse⟩

/-- Recover a compressed transport only when full occurrences admit its zero padding and sharing. -/
def prunedBatch (height rowWords leafWords : Nat) (batch : OccurrenceBatch) : Except String Wire.Batch := do
  let mut rows : Std.HashMap Nat (List K) := {}
  let mut nodes : Std.HashMap (Nat × Nat) Commit.Digest := {}
  for path in batch.paths do
    unless (path.leaf.take (leafWords - rowWords)).all (· == 0) do throw "nonzero omitted Merkle prefix"
    let row := path.leaf.drop (leafWords - rowWords)
    if let some prior := rows[path.index]? then
      unless prior == row do throw "inconsistent duplicate Merkle row"
    rows := rows.insert path.index row
    for (sibling, level) in path.siblings.zipIdx do
      let key := (level, (path.index / 2 ^ level) ^^^ 1)
      if let some prior := nodes[key]? then
        unless prior == sibling do throw "inconsistent shared Merkle sibling"
      nodes := nodes.insert key sibling
  let positions := Commit.positions batch.queries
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
def childTransport (setup : Setup) (iv : Commit.Digest) (input : PublicInput)
    (hint : E) : Decode (Proof setup × ByteArray) := do
  let stream ← popRegion "stream" GuestLayout.streamCells
  let announcement ← streamAnnouncement (← stream.cells 0 8)
  if valid : announcement.Valid setup.program then
    let checked : Compiled.CheckedAnnouncement setup.program := ⟨announcement, valid⟩
    let params := checked.params setup.choices input
    let wire := Wire.setupData params
    let ((messages, _), _) ← parseSpan stream (Wire.proofMessages wire).read
    let written := (Wire.proofMessages wire).write messages
    if fits : written.length < 2 ^ 64 then
      let skeleton : Wire.ProofBody wire := ⟨messages, fits, ⟨[], by decide⟩⟩
      let path := Compiled.WireObserver.execute _ wire.presentation.observer
        (Transcript.seedDigests iv (Compiled.publicInputDigest input)) skeleton.messages
      let parts := Compose.splitPath (Compose.outerProtocol setup.program params.layout _)
        (Whir.opening E params.schedule) (wire.presentation.openedPath path []).2
      let queries := Compiled.whirQueries params.schedule parts.2
      let shapes := Compiled.treeShapes params.schedule params.semanticRowWords
      unless queries.length == shapes.length do throw "child query phase count"
      let caps ← popSpan "merkle_caps"
      let flags ← popSpan "merkle_cap_active"
      let mut capOffset := 0
      let mut batches := []
      for (shape, positions) in shapes.zip queries do
        let width := GuestLayout.orderedDigestCells * 2 ^ capDepth positions.length shape.1
        let occurrences ← occurrenceBatch shape.1 shape.2.2 positions (caps.slice capOffset width)
        let batch ← prunedBatch shape.1 shape.2.1 shape.2.2 occurrences
        batches := batch :: batches
        capOffset := capOffset + width
      unless capOffset == caps.size && flags.size * GuestLayout.orderedDigestCells == capOffset do throw "unused shared cap cells"
      let orderedBatches := batches.reverse
      let openings := (orderedBatches.zip queries).map fun (batch, query) =>
        (⟨query, batch.pruned⟩ : Compiled.OpeningBatch)
      let semantic : Proof setup := ⟨checked, ⟨⟨path, openings⟩, hint⟩⟩
      let wireBatches ← orderedBatches.zipIdx.mapM fun (batch, index) => do
        if index = 0 then
          let rows ← batch.rows.val.mapM fun row => bounded
            (row.val.drop (2 ^ params.schedule.lanes - params.initialRowWords))
          return (⟨← bounded rows, batch.siblings⟩ : Wire.Batch)
        else pure batch
      let proof : Wire.ProofBody wire := ⟨messages, fits, ← bounded wireBatches⟩
      return (semantic, Wire.serialize proof)
    else throw "child scalar stream exceeds transport bound"
  else throw "invalid child announcement"

end LeanVmSecurity.Recursion.GuestReader

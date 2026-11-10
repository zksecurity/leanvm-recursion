/-
Copyright (c) 2026 leanEthereum.
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Memory
public import LeanVmSecurity.Recursion.Guest

/-! Inverse encodings of the pinned guest's expanded signature advice. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Per-channel occurrence queues, ordered by the ISA replay. -/
abbrev Channels := Std.HashMap String (List Span)

/-- Decoder state consumes each named occurrence exactly once. -/
abbrev Decode := StateT Channels (Except String)

/-- Group executed events without reversing any channel's order. -/
def channels (events : Array Event) : Channels :=
  let reversed := events.foldl (fun result event =>
    result.insert event.name (event.destination :: (result[event.name]?).getD [])) ({} : Channels)
  reversed.map fun _ values => values.reverse

/-- Pop an advice destination without reading any of its cells. -/
def popSpan (name : String) : Decode Span := do
  let state ← get
  let entry :: rest := (state[name]?).getD [] | throw s!"missing advice: {name}"
  set (state.insert name rest)
  return entry

/-- Check the source destination's width without demanding its contents. -/
def popRegion (name : String) (width : Nat) : Decode Span := do
  let entry ← popSpan name
  unless entry.size == width do throw s!"advice width: {name}: {entry.size} != {width}"
  return entry

/-- Materialize a source destination whose entire contents are consumed by the guest. -/
def pop (name : String) (width : Nat) : Decode (Array E) := do
  (← popRegion name width).cells 0 width

/-- Pop a scalar-valued advice occurrence. -/
def popScalar (name : String) : Decode E := do return (← pop name 1)[0]!

/-- Check a canonical 128-bit cell and emit its low two limbs in byte order. -/
def cellBytes (cell : E) : Except String ByteArray := do
  unless cell.limb 2 == 0 do throw "noncanonical digest cell"
  return Commit.leafBytes [cell.limb 0, cell.limb 1]

/-- Emit a bounded integer in little-endian order. -/
def integerBytes (width value : Nat) : ByteArray :=
  ⟨(Array.range width).map fun i => UInt8.ofNat (value / 256 ^ i % 256)⟩

/-- The guest's four-cell `root || parameter || message` claim slot (source line 4422). -/
def readClaim (memory : Memory) (table : E) (slot : Nat) : Except String SignatureClaim := do
  let cells ← memory.cellsAt table (GuestLayout.claimCells * slot) GuestLayout.claimCells
  let pk := (← cellBytes cells[0]!) ++ (← cellBytes cells[1]!)
  let msg := (← cellBytes cells[2]!) ++ (← cellBytes cells[3]!)
  return ⟨Vector.ofFn (fun i : Fin 32 => pk[i.val]!),
    Vector.ofFn (fun i : Fin 32 => msg[i.val]!)⟩

/-- Read consecutive claim slots without reordering the published prefix. -/
def readClaims (memory : Memory) (table : E) (start count : Nat) : Except String (List SignatureClaim) :=
  (List.range count).mapM fun i => readClaim memory table (start + i)

/-- Reconstruct `LE32(index)` and the bottom-first XMSS layers, including every path sibling.
Source lines 3665–3670, 3679, 3698, 3563–3565 and 3626 fix the advice order. -/
def xmssBytes (memory : Memory) : Decode ByteArray := do
  let his ← pop "lx_index" GuestLayout.xmssWindows
  let windows ← pop "lx_windows" GuestLayout.xmssWindows
  let index := (laneWord (his[0]!.limb 0)).toNat
  unless his[0]! == E.ofLimbs (K.ofBits index) 0 0 && index < 2 ^ 32 do
    throw "XMSS leaf index"
  for i in [:GuestLayout.xmssWindows] do
    unless his[i]! == E.ofLimbs (K.ofBits (index / 2 ^ (GuestLayout.xmssWindowBits * i))) 0 0 do
      throw "XMSS shifted index"
    let window ← memory.count windows[i]! (2 ^ GuestLayout.xmssWindowBits)
    unless window == index / 2 ^ (GuestLayout.xmssWindowBits * i) % (2 ^ GuestLayout.xmssWindowBits) do
      throw "XMSS index window"
  let mut bytes := integerBytes GuestLayout.xmssIndexBytes index
  for _ in [:GuestLayout.xmssLayers] do
    bytes := bytes ++ (← cellBytes (← popScalar "randomizer"))
    let digits ← pop "lx_digits" GuestLayout.xmssDigitGroups
    for i in [:digits.size] do
      let _ ← memory.count digits[i]! (if i + 1 == digits.size then GuestLayout.xmssTailBound else GuestLayout.xmssDigitBound)
    for _ in [:GuestLayout.xmssChains] do
      bytes := bytes ++ (← cellBytes (← popScalar "chain_starts"))
    for _ in [:GuestLayout.xmssHeight] do
      bytes := bytes ++ (← cellBytes (← popScalar "lx_path"))
  unless bytes.size == GuestLayout.xmssSignatureBytes do throw "XMSS reconstructed width"
  return bytes

/-- Decode a SPHINCS counter from four exponent-encoded bytes (source lines 3868–3873). -/
def sphincsCounter (memory : Memory) : Decode ByteArray := do
  let values ← pop "sp_counter" GuestLayout.sphincsCounterBytes
  let bytes ← values.mapM fun value => do return UInt8.ofNat (← memory.count value 256)
  return ⟨bytes⟩

attribute [local instance] Signatures.Sphincs.productionParams

/-- Reconstruct the production SPHINCS encoding, selecting the sibling opposite each digest bit.
Source lines 3792–3812 and 3847–3864 hold ordered pairs; line 3954 starts the bottom layer. -/
def sphincsBytes (memory : Memory) (claim : SignatureClaim) : Decode ByteArray := do
  let rho ← cellBytes (← popScalar "sp_rand")
  let key := Signatures.Sphincs.publicKey claim.publicKey
  let outputs := fun call : Signatures.Sphincs.DigestCall =>
    Signatures.keccak (Signatures.Sphincs.tweakableHashInput key.parameter (.message call)
      (Signatures.Sphincs.Concrete.messageDigestPayload key.root
        (Signatures.readLE 32 ⟨claim.message.toArray⟩ 0) (Signatures.readLE 16 rho 0)))
  let digest := (Signatures.Sphincs.truncateMessageDigest outputs).toNat
  let mut bytes := rho
  for tree in [:Signatures.Sphincs.forsTrees] do
    bytes := bytes ++ (← cellBytes (← popScalar "sp_fors_secrets"))
    for level in [:Signatures.Sphincs.forsHeight] do
      let pair ← pop "sp_fors_nodes" 2
      let bit := digest / 2 ^ (Signatures.Sphincs.totalHeight + Signatures.Sphincs.forsHeight * tree + level) % 2
      bytes := bytes ++ (← cellBytes pair[1 - bit]!)
  let mut offset := 0
  for layer in [:Signatures.Sphincs.numLayers] do
    bytes := bytes ++ (← sphincsCounter memory)
    for group in [:GuestLayout.sphincsDigitGroups] do
      let _ ← memory.count (← popScalar "digits") (if group + 1 == GuestLayout.sphincsDigitGroups then GuestLayout.sphincsTailBound else GuestLayout.sphincsDigitBound)
    for _ in [:Signatures.Sphincs.numChains] do
      bytes := bytes ++ (← cellBytes (← popScalar "chain_starts"))
    let height := if layer + 1 == Signatures.Sphincs.numLayers then
      Signatures.Sphincs.maxLayerHeight else Signatures.Sphincs.lowerHeight
    for level in [:height] do
      let pair ← pop "siblings" 2
      let bit := digest / 2 ^ (offset + level) % 2
      bytes := bytes ++ (← cellBytes pair[1 - bit]!)
    offset := offset + height
  unless bytes.size == GuestLayout.sphincsSignatureBytes do throw "SPHINCS reconstructed width"
  return bytes

end LeanVmSecurity.Recursion.GuestReader

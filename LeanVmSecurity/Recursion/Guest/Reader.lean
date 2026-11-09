/-
Copyright (c) 2026 leanEthereum.
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Transport

/-! The pinned aggregation guest's concrete execution-to-application reader. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol

/-- Root publications and the byte-exact child transports accompanying decoded guest records. -/
structure Decoded (setup : Setup) where
  /-- Actual guest-level records. -/
  data : GuestData setup
  /-- The published XMSS prefix, in memory order. -/
  xmss : List SignatureClaim
  /-- The published SPHINCS prefix, in memory order. -/
  sphincs : List SignatureClaim
  /-- The selected DA publication; inherited arms retain only their digest. -/
  da : DaPublication
  /-- The point and hinted value bound into this node's public input. -/
  carried : Claim setup
  /-- Canonical bincode transports reconstructed entirely from expanded memory advice. -/
  childBytes : List ByteArray

/-- Reattach the separately announced production parameters to the decoded public payload. -/
def Decoded.statement {setup : Setup} (decoded : Decoded setup) (announcement : Compiled.Announcement) : Statement setup :=
  ⟨announcement, decoded.xmss, decoded.sphincs, decoded.da, decoded.carried⟩

/-- Read the exact-width point and value allocation, source lines 4547 and 4572–4574. -/
def readClaimAt (setup : Setup) (memory : Memory) (base : E) : Except String (Claim setup) := do
  let values ← memory.cellsAt base 0 (setup.variables + 1)
  return ⟨fun i => values[i.val]!, values[setup.variables]!⟩

/-- A child list's scheme-relative slot indices, including its monotone gap arm (lines 4085–4227). -/
def childSlots (memory : Memory) (count limit : Nat) : Decode (List Nat × Bool) := do
  if count == 0 then return ([], false)
  let mono := (← popScalar "child_mono") == ofK (gpow 1)
  let mut slots := []
  let mut next := 0
  for _ in [:count] do
    let slot ← if mono then do
        let gap ← memory.log (← popScalar "child_claim_gap")
        let slot := next + gap
        next := slot + 1
        pure slot
      else memory.log (← popScalar "child_claim_index")
    unless slot < limit do throw "child claim slot exceeds its scheme's region"
    slots := slot :: slots
  return (slots.reverse, mono)

/-- Reconstruct all scalar challenges from the pinned batching transcript (source lines 4585–4689). -/
def roundPath : (n : Nat) → Array E → Nat → E → Transcript.State →
    (Batch.rounds n).tree.ExecutionPath
  | 0, _, _, star, _ => ⟨star, PUnit.unit⟩
  | n + 1, messages, offset, star, state =>
      let message := (messages[offset]!, messages[offset + 1]!)
      let next := Transcript.squeeze (Transcript.absorbAll state
        [.scalar message.1, .scalar message.2])
      ⟨message, next.1, roundPath n messages (offset + 2) star next.2⟩

/-- Rebuild the 23-round path, with fresh-before-carried lambda powers and separate rate padding. -/
def batchPath (setup : Setup) (inputs : List (Batch.Input setup)) (messages : Array E) (star : E) :
    (Batch.protocol setup).tree.ExecutionPath :=
  let draw := Transcript.squeeze (Batch.initialState inputs)
  ⟨draw.1, roundPath setup.variables messages 0 star draw.2⟩

/-- The empty path only totalizes rejected memory; `LayoutCorrect` requires successful decoding. -/
def emptyRounds : (n : Nat) → (Batch.rounds n).tree.ExecutionPath
  | 0 => ⟨(0 : E), PUnit.unit⟩
  | n + 1 => ⟨((0 : E), (0 : E)), (0 : E), emptyRounds n⟩

/-- Explicit rejection value for the total interface; never accepted by its layout contract. -/
def rejectedData (setup : Setup) : GuestData setup :=
  ⟨[], [], [], ⟨[], []⟩, ⟨[], []⟩, ⟨(0 : E), emptyRounds setup.variables⟩, none⟩

/-- Decode a selected digest without claiming to invert an inherited DA hash. -/
def publication (digest : Commit.Digest) : DaPublication :=
  if digest == Vector.replicate 32 0 then .none else .digest digest

/-- Check a physical coverage write, including the monotone arm's constant mark (lines 4159 and 4480). -/
def coverageMark (memory : Memory) (base : E) (slot mark : Nat) : Except String Unit := do
  unless (← memory.cellAt base slot) == ofK (gpow mark) do throw "coverage mark differs from occurrence"

/-- Decode all records after replay, with bounded pointers, counts, slot assignments and public binding. -/
def decodeMemory (setup : Setup) (bytecode : ByteArray) (input : PublicInput) (memory : Memory) : Decode (Decoded setup) := do
  unless setup.variables == GuestLayout.bytecodeVariables do throw "pinned bytecode variable count"
  unless setup.program.logSize == GuestLayout.bytecodeLog do throw "pinned bytecode log"
  let counts ← pop "meta" GuestLayout.metaCells
  let nx ← memory.count counts[0]! GuestLayout.maxClaims
  let dx ← memory.count counts[1]! GuestLayout.maxClaims
  let rx ← memory.count counts[2]! GuestLayout.maxClaims
  let ns ← memory.count counts[3]! GuestLayout.maxClaims
  let ds ← memory.count counts[4]! GuestLayout.maxClaims
  let rs ← memory.count counts[5]! GuestLayout.maxClaims
  let nc ← memory.count counts[6]! GuestLayout.maxChildren
  let nd ← memory.count counts[7]! 2
  unless nx + dx + ns + ds < GuestLayout.maxClaims do throw "total claim count"
  let xt ← memory.cell GuestLayout.xmssTableOffset
  let st ← memory.cell GuestLayout.sphincsTableOffset
  let cov ← memory.cell GuestLayout.coverageOffset
  let xmss ← readClaims memory xt 0 nx
  let sphincs ← readClaims memory st 0 ns
  let extrasX ← readClaims memory xt nx dx
  let extrasS ← readClaims memory st ns ds
  let mut rawX := []
  let mut rawS := []
  let mut slotsX := []
  let mut slotsS := []
  for i in [:rx] do
    let slot ← memory.count (← popScalar "raw_index") (nx + dx)
    coverageMark memory cov slot i
    let claim ← readClaim memory xt slot
    rawX := rawX ++ [⟨claim, ← xmssBytes memory⟩]
    slotsX := slotsX ++ [slot]
  for i in [:rs] do
    let slot ← memory.count (← popScalar "sp_raw_index") (ns + ds)
    coverageMark memory (cov * ofK (gpow (nx + dx))) slot (rx + i)
    let claim ← readClaim memory st slot
    rawS := rawS ++ [⟨claim, ← sphincsBytes memory claim⟩]
    slotsS := slotsS ++ [slot]
  let daBase ← memory.cell GuestLayout.daDigestsOffset
  let direct ← if nd == 1 then do
      let result ← pop "da_result" GuestLayout.daReturnCells
      let root ← cellsDigest result 0
      let challenge := E.ofLimbs (result[2]!.limb 0) (result[2]!.limb 1) (result[3]!.limb 0)
      unless result[2]!.limb 2 == 0 && result[3]!.limb 1 == 0 && result[3]!.limb 2 == 0 do
        throw "DA challenge padding"
      let claim : DaClaim := ⟨root, challenge⟩
      unless (← cellsDigest (← memory.cellsAt daBase (GuestLayout.digestCells * nc) GuestLayout.digestCells) 0) == daDigest (.some claim) do
        throw "direct DA digest"
      pure (some claim)
    else do
      unless (← memory.cellsAt daBase (GuestLayout.digestCells * nc) GuestLayout.digestCells).all (· == 0) do throw "empty direct DA arm"
      pure none
  let piBase ← memory.cell GuestLayout.childPiOffset
  let freshBase ← memory.cell GuestLayout.childFreshOffset
  let carriedBase ← memory.cell GuestLayout.childCarriedOffset
  let mut children := []
  let mut transports := []
  let mut written := rx + rs
  for i in [:nc] do
    let childMeta ← pop "child_meta" 2
    let cx ← memory.count childMeta[0]! GuestLayout.maxClaims
    let cs ← memory.count childMeta[1]! GuestLayout.maxClaims
    let (ix, mx) ← childSlots memory cx (nx + dx)
    let (is, ms) ← childSlots memory cs (ns + ds)
    for (slot, j) in ix.zipIdx do coverageMark memory cov slot (written + if mx then 0 else j)
    for (slot, j) in is.zipIdx do coverageMark memory (cov * ofK (gpow (nx + dx))) slot (written + cx + if ms then 0 else j)
    slotsX := slotsX ++ ix
    slotsS := slotsS ++ is
    written := written + cx + cs
    let childXmss ← ix.mapM fun slot => readClaim memory xt slot
    let childSphincs ← is.mapM fun slot => readClaim memory st slot
    let carried ← readClaimAt setup memory (carriedBase * ofK (gpow (i * GuestLayout.claimWidth)))
    let fresh ← readClaimAt setup memory (freshBase * ofK (gpow (i * GuestLayout.claimWidth)))
    let da ← cellsDigest (← memory.cellsAt daBase (GuestLayout.digestCells * i) GuestLayout.digestCells) 0
    let publicWords ← memory.cellsAt piBase (GuestLayout.digestCells * i) GuestLayout.digestCells
    let childInput : PublicInput := ⟨fun j => if h : j.val < 2 then publicWords[0]!.limb ⟨j.val, by omega⟩
      else publicWords[1]!.limb ⟨j.val - 2, by have := j.isLt; omega⟩⟩
    let (announcement, bytes) ← childTransport setup bytecode childInput
    let statement : Statement setup := ⟨announcement.val, childXmss, childSphincs, publication da, carried⟩
    unless statement.publicInput == childInput do throw "child statement/public-input hash"
    let some body := Wire.parse (Wire.setupData (announcement.params setup.choices childInput)) bytes |
      throw "reconstructed child transport parse"
    let proof : Proof setup := ⟨announcement, ⟨
      (Wire.compiled (Wire.setupData (announcement.params setup.choices childInput)) bytecode childInput body).2,
      fresh.value⟩⟩
    children := children ++ [⟨statement, proof, fresh⟩]
    transports := transports ++ [bytes]
  unless written == nx + dx + ns + ds do throw "coverage write count"
  let selected ← memory.count (← popScalar "da_pick") (nc + 1)
  unless nd == 0 || selected == nc do throw "DA selection must prefer direct blobs"
  let da ← cellsDigest (← memory.cellsAt daBase (GuestLayout.digestCells * selected) GuestLayout.digestCells) 0
  let da := if selected == nc then match direct with
    | none => DaPublication.none
    | some claim => DaPublication.some claim
    else publication da
  let deferred ← memory.cell GuestLayout.deferredOffset
  let carried ← readClaimAt setup memory deferred
  let path ← if nc == 0 then do
      unless (List.ofFn carried.point).all (· == 0) do throw "leaf deferred point"
      unless (← popScalar "leaf_defer") == carried.value do throw "leaf deferred value"
      pure (⟨(0 : E), emptyRounds setup.variables⟩ : (Batch.protocol setup).tree.ExecutionPath)
    else do
      let messages ← pop "bc_sumcheck_msgs" (2 * setup.variables)
      let star ← popScalar "bc_star_hint"
      let inputs := children.map fun child => (⟨child.statement, child.emitted⟩ : Batch.Input setup)
      let path := batchPath setup inputs messages star
      let output := Batch.outputClaim inputs path
      unless (List.ofFn output.point) == List.ofFn carried.point && output.value == carried.value do
        throw "batching transcript/output mismatch"
      let parsed := Batch.result setup.variables [] (Batch.target inputs path.1) path.2
      unless parsed.2.1 == parsed.2.2 * Batch.weight inputs path.1 parsed.1 do throw "batching terminal relation"
      pure path
  let data : GuestData setup := ⟨children, rawX, rawS, ⟨extrasX, slotsX⟩, ⟨extrasS, slotsS⟩, path, direct⟩
  let decoded : Decoded setup := ⟨data, xmss, sphincs, da, carried, transports⟩
  let seed ← pop "fs_seed" GuestLayout.digestCells
  let iv := Transcript.programIV bytecode
  unless iv.toList == GuestLayout.programIVBytes do throw "pinned program IV"
  unless (← cellsDigest seed 0) == iv do throw "copied program IV"
  let header := seed.toList ++ Commit.digestScalars (claimListDigest xmss) ++
    Commit.digestScalars (claimListDigest sphincs) ++ Commit.digestScalars (daDigest da)
  let headerBytes ← header.foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell)) ByteArray.empty
  let preimage := headerBytes ++ Commit.leafBytes (Commit.extensionLeaf carried.paddedWords)
  unless Wire.statementInput ⟨(Commit.hash preimage).toArray⟩ == input do throw "root statement/public-input hash"
  return decoded

/-- Decode an execution memory image plus its public input, with no fixture artifacts. -/
def decodeImage (setup : Setup) (bytecode : ByteArray) (memoryLog fuel : Nat)
    (input : PublicInput) (image : ByteArray) : Except String (Decoded setup) := do
  let (memory, executed) ← events setup.program memoryLog fuel input image
  (decodeMemory setup bytecode input memory).run' (channels executed)

/-- Read the public boundary directly from the first two extracted cells. -/
def imageInput (image : ByteArray) : PublicInput :=
  ⟨fun i => wordLane (Commit.readWord image (if i.val < 2 then 8 * i.val else GuestLayout.cellBytes + GuestLayout.limbBytes * (i.val - 2)))⟩

/-- Decode an interpreted stack, with source-replay fuel bounded by its executed row count. -/
def decodeStack (setup : Setup) (bytecode : ByteArray) (stack : Stack setup.program) : Except String (Decoded setup) :=
  let image := stackImage stack
  decodeImage setup bytecode (Arithmetization.imageOf stack.execution.data).1
    (stack.execution.occurrences.length + 1) (imageInput image) image

/-- Exact layout contract: the pinned reader succeeds, including all pointer, integer, canonical
cell, signature-index, coverage-mark, child-transport, public-hash and batching checks above.
`GuestCorrect` additionally supplies `GuestChecks`' semantic verification and coverage guarantees.
This proposition is an explicit unproved hypothesis, not an axiom or an executable assumption. -/
def layoutCorrect (setup : Setup) (bytecode : ByteArray) (stack : Stack setup.program) : Prop :=
  setup.program.logSize = GuestLayout.bytecodeLog ∧
    (Transcript.programIV bytecode).toList = GuestLayout.programIVBytes ∧
    ∃ decoded, decodeStack setup bytecode stack = .ok decoded

/-- Computable pinned-guest interface; its captured bytecode image is shared across node reads. -/
def interface (setup : Setup) : GuestInterface setup :=
  let bytecode := setup.bytecode
  { read := fun stack => match decodeStack setup bytecode stack with
      | .ok decoded => decoded.data
      | .error _ => rejectedData setup
    DaChecked := fun stack claim => ∃ decoded,
      decodeStack setup bytecode stack = .ok decoded ∧ decoded.data.directDa = some claim
    LayoutCorrect := layoutCorrect setup bytecode }

end LeanVmSecurity.Recursion.GuestReader

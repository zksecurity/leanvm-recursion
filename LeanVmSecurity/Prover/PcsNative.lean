/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.NttCommit
public import LeanVmSecurity.Prover.PcsNativeDispatch
public import LeanVmSecurity.Prover.PcsFusedRound
public import LeanVmSecurity.Prover.PcsNativeRows
public import LeanVmSecurity.Prover.PcsOodScalar
public import CompStark.Keccak.MerkleGenerate
public import LeanVmSecurity.Prover.Bus.Table
public import LeanVmSecurity.Prover.Keccak.Native
public import LeanVmSecurity.Instance.Claims
public import LeanVmSecurity.Instance.Schedule
public import CompStark.Pcs.CoordinateMap
public import CompStark.Pcs.Induction
public import CompStark.Pcs.Accumulated
public import CompStark.Pcs.NativeRound

/-! Native combined opening claims in the production batching order. -/
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field LeanVmSecurity.Protocol BF64 Bus

/-- Resolve a logical column to its first physical stack coordinate. -/
def columnClaim (prog : Semantics.Program) (layout : Layout) (column : ColumnId)
    (point : Array Scalar) (value : Scalar) : Except String PointClaim := do
  let some origin := Instance.columnOrigin prog layout column | throw "opening has no physical source"
  return ⟨origin, point, value⟩

/-- Assemble framework, table, public-input and Keccak output claims in production order. -/
def claims (prog : Semantics.Program) (input : Input prog) (bus : Result)
    (tables : TableResult) (rPI : Scalar) (gkr : Keccak.Reduction) (qOffset : Nat) :
    Except String (Array PointClaim) := do
  let mut out := #[]
  let mut seen : Array Nat := #[]
  let prepared := bus.gkr.point.map CompStark.Sumcheck.prepare
  for side in List.finRange 3 do
    for source in sortedSources input.layout prog side do
      let height := source.height input.layout prog
      let point := bus.gkr.point.extract 0 height
      match source with
      | .memory push =>
        if !push && !(seen.contains 3) then
          out := out.push (← columnClaim prog input.layout (.boundary .memoryFinalize) point
            (← baseOpening input.memoryFinalize (prepared.extract 0 height)))
          seen := seen.push 3
        for c in List.finRange 3 do
          if !(seen.contains c.val) then
            let values := input.memory.map fun x => if c.val == 0 then x.c0 else if c.val == 1 then x.c1 else x.c2
            out := out.push (← columnClaim prog input.layout (.boundary (.memory c)) point
              (← baseOpening values (prepared.extract 0 height)))
            seen := seen.push c.val
      | .bytecode push =>
        if !push && !(seen.contains 4) then
          out := out.push (← columnClaim prog input.layout (.boundary .bytecodeFinalize) point
            (← baseOpening input.bytecodeFinalize (prepared.extract 0 height)))
          seen := seen.push 4
      | _ => pure ()
  for t in List.finRange 6 do
    for c in List.finRange (tableValueWidth t) do
      let col := tableValueColumn t c
      if !(t.val == 5 && 90 ≤ col && col < 115) then
        out := out.push (← columnClaim prog input.layout (.table t col)
          (tables.point.extract 0 (input.layout.height t)) (tables.values[t])[c.val]!)
  let piPoint := (Array.replicate input.layout.memoryLog zero).set! 0 rPI
  let map := CompStark.Sumcheck.prepare rPI
  for c in List.finRange 3 do
    let a := input.memory[0]!
    let b := input.memory[1]!
    let lo := if c.val == 0 then a.c0 else if c.val == 1 then a.c1 else a.c2
    let hi := if c.val == 0 then b.c0 else if c.val == 1 then b.c1 else b.c2
    out := out.push (← columnClaim prog input.layout (.boundary (.memory c)) piPoint
      (map.interpolate (base lo) (base hi)))
  return out.push ⟨qOffset, gkr.batchPoint ++ gkr.openings.outputPoint, gkr.openings.outputValue⟩

/-- Scatter one scaled dense local tensor into an aligned physical stack range. -/
def scatter (out : Array Scalar) (offset : Nat) (values : Array Scalar) (scale : Scalar) : Array Scalar :=
  Id.run do
    let mut out := out
    for i in [:values.size] do
      out := out.set! (offset+i) (add out[offset+i]! (mul scale values[i]!))
    return out

/-- Sample the six maps and shared batching challenge after every claim is bound. -/
def setup (count : Nat) (writer : Keccak.Writer) : Setup × Keccak.Writer :=
  let (maps, writer) := writer.sampleMany 6
  let coordinates := CompStark.Pcs.coordinateWeights (Vector.ofFn fun i => maps[i.val]!)
  let (lambda, writer) := writer.sample
  (⟨coordinates, powers lambda (count+1)⟩, writer)

/-- Materialize the mapped ring tensor and scaled physical point tensors. -/
def buildWeight (logN : Nat) (points : Array PointClaim) (ringPoint : Array Scalar)
    (qOffset : Nat) (prepared : Setup) : Array Scalar := Id.run do
  let ring := (equalityTable ringPoint).map (CompStark.Pcs.applyCoordinates prepared.coordinates)
  let mut weight := scatter (Array.replicate (2^logN) zero) qOffset ring prepared.scales[0]!
  for i in [:points.size] do
    let claim := points[i]!
    weight := scatter weight claim.offset (equalityTable claim.point) prepared.scales[i+1]!
  return weight

/-- Shared map and batch setup, retaining the exact combined initial dense weight. -/
def initialWeight (logN : Nat) (points : Array PointClaim) (ringPoint : Array Scalar)
    (qOffset : Nat) (writer : Keccak.Writer) : Array Scalar × Keccak.Writer :=
  let (prepared, writer) := setup points.size writer
  (buildWeight logN points ringPoint qOffset prepared, writer)

/-- The complete mutable state of one scalar-round block. -/
structure FoldState where
  /-- Retained witness after every sampled restriction. -/
  table : Array Scalar
  /-- Retained accumulated weight after the same restrictions. -/
  weight : Array Scalar
  /-- Continuing scalar stream and Fiat–Shamir state. -/
  writer : Keccak.Writer

/-- Advance scalar rounds, emitting the boundary continuation after the last fold. -/
def advanceM {M : Type → Type} [Monad M] (mark : String → Bool → M Unit)
    (width : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar) :
    Nat → FoldState → M FoldState
  | 0, state => pure state
  | count+1, state => do
    let (r, writer) := state.writer.sample
    mark "folds" true
    let folded := fold state.table state.weight width r
    let message := if count = 0 then boundary folded.1 folded.2 else round folded.1 folded.2 width
    mark "folds" false
    advanceM mark width boundary count ⟨folded.1, folded.2, writer.writeAll message⟩

/-- Adjacent continuing rounds restrict and author their following message in one pass. -/
def advanceMNative {M : Type → Type} [Monad M] (mark : String → Bool → M Unit)
    (width : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar) :
    Nat → FoldState → M FoldState
  | 0, state => pure state
  | count+1, state => do
    let (r, writer) := state.writer.sample
    mark "folds" true
    let result := if count = 0 then
        let folded := fold state.table state.weight width r
        (folded.1,folded.2,boundary folded.1 folded.2)
      else foldRound state.table state.weight width r
    mark "folds" false
    advanceMNative mark width boundary count ⟨result.1,result.2.1,writer.writeAll result.2.2⟩

/-- Fusing the next message retains the entire marked monadic round driver. -/
@[csimp] theorem advanceM_code : @advanceM = @advanceMNative := by
  funext M inst mark width boundary count state
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    simp only [advanceM,advanceMNative]
    by_cases last : count = 0
    · simp only [last,↓reduceIte]
      rfl
    · simp only [last,↓reduceIte,foldRound]
      simp only [ih]

/-- Deterministic scalar-round blocks use the same native driver as phase measurements. -/
def advance (width : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar)
    (count : Nat) (state : FoldState) : FoldState :=
  advanceM (M := Id) (fun _ _ => pure ()) width boundary count state

/-- Initial zero-padded lane-major state with its first quadratic already bound. -/
def laneState (logN : Nat) (stack : ByteArray) (weight : Array Scalar) (writer : Keccak.Writer) : FoldState :=
  let width := 2^(logN-6)
  let table := Array.ofFn fun i : Fin (2^logN) =>
    if i.val < stack.size/8 then base ⟨Commit.readWord stack (8*i.val)⟩ else zero
  ⟨table, weight, writer.writeAll (round table weight width)⟩

/-- The six blocked lane rounds followed by the adjacent residual message. -/
def laneRounds (logN : Nat) (stack : ByteArray) (weight : Array Scalar) (writer : Keccak.Writer) :
    Array Scalar × Array Scalar × Keccak.Writer :=
  let width := 2^(logN-6)
  let result := advance width (fun table weight => round table weight 1) 6
    (laneState logN stack weight writer)
  (result.table, result.weight, result.writer)

/-- Encoded extension level and its authenticated tree. -/
structure ExtensionLevel where
  /-- Message dimension after the level's four folded variables. -/
  vars : Nat
  /-- Inverse-rate exponent. -/
  rate : Nat
  /-- Full native row-major codeword with forty-eight base limbs per row. -/
  encoded : BF64.Packed.Buffer (2^(vars+rate)*(3*16))
  /-- Root and private row payloads for canonical authentication. -/
  tree : CompStark.Keccak.Merkle.Subtree

/-- Place sixteen adjacent extension lanes in the native transform's consecutive limb order. -/
def extensionInput (vars : Nat) (table : Array Scalar) : BF64.Packed.Buffer (2^vars*(3*16)) :=
  AdditiveNTT.Packed.tabulate _ fun i =>
    CompStark.Pcs.mapLimb table[i.val/3]! ⟨i.val%3, by omega⟩

/-- Frame each encoded extension row in its forty-eight consecutive base limbs. -/
def extensionCommitRows (vars rate : Nat)
    (encoded : BF64.Packed.Buffer (2^(vars+rate)*(3*16))) : Array CompStark.Keccak.Merkle.Row :=
  Array.ofFn fun i : Fin (2^(vars+rate)) =>
    PcsTransport.merkleRow ((List.finRange 48).map fun c =>
      (BF64.Packed.read encoded ⟨i.val*48+c.val, by have := i.isLt; have := c.isLt; omega⟩).toField)
      (by simp only [List.length_map, List.length_finRange]
          exact lt_of_lt_of_le (by decide : 8*48 < 4294967296) USize.le_size)

/-- Copy each complete extension leaf from its contiguous packed-byte interval. -/
def extensionCommitRowsNative (vars rate : Nat)
    (encoded : BF64.Packed.Buffer (2^(vars+rate)*(3*16))) : Array CompStark.Keccak.Merkle.Row :=
  Array.ofFn fun i : Fin (2^(vars+rate)) =>
    packedMerkleRow encoded (i.val*48) 48 (by have := i.isLt; omega)
      (lt_of_lt_of_le (by decide : 8*48 < 4294967296) USize.le_size)

/-- Contiguous extension leaf copies retain the complete mathematical row framing. -/
@[csimp] theorem extensionCommitRows_code : @extensionCommitRows = @extensionCommitRowsNative := by
  funext vars rate encoded
  unfold extensionCommitRows extensionCommitRowsNative
  apply congrArg Array.ofFn
  funext i
  exact (packedMerkleRow_eq encoded (i.val*48) 48 (by have := i.isLt; omega)
    (lt_of_lt_of_le (by decide : 8*48 < 4294967296) USize.le_size)).symm

/-- Encode and authenticate a recursive level's sixteen interleaved extension lanes. -/
def commitExtension (vars rate : Nat) (table : Array Scalar) : Except String ExtensionLevel := do
  if hd : vars+rate < 64 then
    if hn : 8*(2^(vars+rate)*64) < 4294967296 then
      if table.size = 2^vars*16 then
        let plan := AdditiveNTT.Bitsliced.Plan.create AdditiveNTT.Packed.flatBasis (vars+rate) hd
        let input := extensionInput vars table
        let encoded := CompStark.Pcs.encodeExtensionRows hd plan 16 (by decide) input hn
        let rows := extensionCommitRows vars rate encoded
        let tree ← CompStark.Keccak.Merkle.commit rows
        return ⟨vars, rate, encoded, tree⟩
      else throw "extension commitment requires sixteen complete lanes"
    else throw "extension codeword exceeds the native address range"
  else throw "extension codeword exceeds the field dimension"

/-- Authenticate contiguous extension leaves directly in cache-resident subtrees. -/
def commitExtensionGenerated (vars rate : Nat) (table : Array Scalar) : Except String ExtensionLevel := do
  if hd : vars+rate < 64 then
    if hn : 8*(2^(vars+rate)*64) < 4294967296 then
      if table.size = 2^vars*16 then
        let plan := AdditiveNTT.Bitsliced.Plan.create AdditiveNTT.Packed.flatBasis (vars+rate) hd
        let encoded := CompStark.Pcs.encodeExtensionRows hd plan 16 (by decide)
          (extensionInput vars table) hn
        let tree ← CompStark.Keccak.Merkle.commitGenerated (vars+rate) (fun i =>
          packedMerkleRow encoded (i.val*48) 48 (by have := i.isLt; omega)
            (lt_of_lt_of_le (by decide : 8*48 < 4294967296) USize.le_size))
        return ⟨vars, rate, encoded, tree⟩
      else throw "extension commitment requires sixteen complete lanes"
    else throw "extension codeword exceeds the native address range"
  else throw "extension codeword exceeds the field dimension"

/-- Generated extension subtrees retain the complete certified commitment. -/
@[csimp] theorem commitExtension_code : commitExtension = commitExtensionGenerated := by
  funext vars rate table
  simp only [commitExtension, commitExtensionGenerated, CompStark.Keccak.Merkle.commitGenerated_eq,
    extensionCommitRows_code, extensionCommitRowsNative]

/-- Authenticate contiguous extension leaves directly in cache-resident subtrees. -/
def commitExtensionStreamed (workers vars rate : Nat) (table : Array Scalar) : Except String ExtensionLevel := do
  if hd : vars+rate < 64 then
    if hn : 8*(2^(vars+rate)*64) < 4294967296 then
      if table.size = 2^vars*16 then
        let plan := AdditiveNTT.Bitsliced.Plan.create AdditiveNTT.Packed.flatBasis (vars+rate) hd
        have hsize : 8 * (2 ^ (vars + rate) * 48) < 4294967296 := by nlinarith
        let input := AdditiveNTT.Packed.Scalar.tileRows vars rate 48 (by decide)
          (extensionInput vars table) hsize
        let (encoded, tree) := NttCommit.commit workers plan vars 48 (by omega) (by decide)
          (lt_of_lt_of_le (by decide : 8 * 48 < 4294967296) USize.le_size) input hsize
        return ⟨vars, rate, encoded, tree⟩
      else throw "extension commitment requires sixteen complete lanes"
    else throw "extension codeword exceeds the native address range"
  else throw "extension codeword exceeds the field dimension"

/-- Generated extension subtrees retain the complete certified commitment. -/
theorem commitExtensionStreamed_eq (workers : Nat) : commitExtension = commitExtensionStreamed workers := by
  funext vars rate table
  simp only [commitExtension, commitExtensionStreamed, NttCommit.commit_eq,
    CompStark.Pcs.encodeExtensionRows_code, CompStark.Pcs.encodeExtensionRowsScalar,
    show 0 < 3 * 16 by decide, dite_true,
    extensionCommitRows_code, extensionCommitRowsNative,
    ← CompStark.Keccak.Merkle.commitGenerated_eq,
    CompStark.Keccak.Merkle.commitGenerated]
  rfl

/-- Select the certified extension schedule for the executing pool. -/
def commitExtensionScheduled (workers vars rate : Nat) (table : Array Scalar) :=
  if workers ≤ 1 then commitExtension vars rate table
  else commitExtensionStreamed workers vars rate table

/-- Pool size changes scheduling alone. -/
@[simp] theorem commitExtensionScheduled_eq (workers : Nat) :
    commitExtensionScheduled workers = commitExtension := by
  funext vars rate table
  simp only [commitExtensionScheduled, ← commitExtensionStreamed_eq]
  split <;> rfl

/-- Bind a freshly computed Merkle root as the production's two digest scalars. -/
def writeRoot (writer : Keccak.Writer) (tree : CompStark.Keccak.Merkle.Subtree) : Keccak.Writer :=
  let root := tree.2.root
  let digest : Commit.Digest := ⟨root.val.data, by simpa only [ByteArray.size] using root.property⟩
  writer.writeAll ((Commit.digestScalars digest).map WordExt3.ofField).toArray

/-- Add a scaled incoming weight with one multiplier prepared over the complete table. -/
def accumulate (weight incoming : Array Scalar) (scale : Scalar) : Array Scalar :=
  (CompStark.Pcs.addScaled (CompStark.Sumcheck.prepare scale)
    (Vector.ofFn fun i : Fin weight.size => weight[i.val]!)
    (Vector.ofFn fun i : Fin weight.size => incoming[i.val]!)).toArray

/-- Add incoming weights directly to the retained accumulator array. -/
def accumulateArray (weight incoming : Array Scalar) (scale : Scalar) : Array Scalar :=
  let prepared := CompStark.Sumcheck.prepare scale
  weight.mapIdx fun i a => WordExt3.add a (prepared.mul incoming[i]!)

/-- Array accumulation preserves every default-padded incoming coordinate. -/
@[csimp] theorem accumulate_code : accumulate = accumulateArray := by
  funext weight incoming scale
  apply Array.ext
  · simp only [accumulate, CompStark.Pcs.addScaled, Vector.size_toArray,
      accumulateArray, Array.size_mapIdx]
  · intro i hi hj
    simp only [accumulate, CompStark.Pcs.addScaled, Vector.getElem_toArray,
      Fin.getElem_fin, Vector.getElem_ofFn, accumulateArray, Array.getElem_mapIdx]
    rw [getElem!_pos weight i (by simpa only [accumulateArray, Array.size_mapIdx] using hj)]

/-- Draw an OOD point and transmit its actual evaluation and compressed introduction. -/
def ood (vars : Nat) (table : Array Scalar) (writer : Keccak.Writer) :
    Array Scalar × Keccak.Writer :=
  let (point, writer) := writer.sampleMany vars
  let weight := equalityTable point
  let value := oodDot table weight
  (weight, (writer.write value).writeAll (round table weight 1))

/-- Bind the smallest accepted nonce and carry the grinder's post-squeeze state. -/
def grind (writer : Keccak.Writer) : Except String Keccak.Writer := do
  let some (nonce, state) := PcsTransport.grind 17 writer.state | throw "nonce space exhausted"
  return { writer with state := state, stream := writer.stream.push (base ⟨nonce.toUInt64⟩) }

/-- Draw production bit windows in order, preserving repeated query positions. -/
def queries (count logDomain : Nat) (writer : Keccak.Writer) : Array Nat × Keccak.Writer :=
  let per := 192/logDomain
  let (samples, writer) := writer.sampleMany ((count+per-1)/per)
  (Array.ofFn (fun i : Fin count =>
    (PcsTransport.scalarBits samples[i.val/per]! / 2^((i.val%per)*logDomain)) % 2^logDomain), writer)

/-- Authenticated phase payload with the announced initial zero prefix. -/
structure Opening where
  /-- Determined leading zero words omitted from transported leaf images. -/
  zeroPrefix : Nat
  /-- Exact full-image canonical opening. -/
  authenticated : CompStark.Keccak.Merkle.Opening

/-- Complete WHIR transport and diagnostic scalar boundaries. -/
structure WhirResult where
  /-- Continuing production writer after the final scalar rounds. -/
  writer : Keccak.Writer
  /-- Canonical Merkle phases in transcript order. -/
  openings : Array Opening
  /-- Named boundaries in the transmitted scalar stream. -/
  boundaries : Array (String × Nat)

/-- Measure a production kernel without changing its value or error semantics. -/
def measured {M : Type → Type} [Monad M] (mark : String → Bool → M Unit)
    (label : String) (kernel : Unit → Except String α) : ExceptT String M α := do
  liftM (mark label true)
  let value ← liftExcept (kernel ())
  liftM (mark label false)
  return value

/-- Measure a pure checked kernel and pass its retained value directly to its continuation. -/
def measuredThen {M : Type → Type} [Monad M] (mark : String → Bool → M Unit)
    (label : String) (kernel : Unit → Except String α) (next : α → ExceptT String M β) :
    ExceptT String M β := do
  liftM (mark label true)
  match kernel () with
  | .error error => throw error
  | .ok value =>
      liftM (mark label false)
      next value

/-- Complete native state at one boundary after its residual lookahead. -/
structure PhaseState where
  /-- Current coefficient dimension. -/
  vars : Nat
  /-- Current inverse-rate exponent. -/
  rate : Nat
  /-- Retained witness coefficients. -/
  table : Array Scalar
  /-- Retained residual claim tensor. -/
  weight : Array Scalar
  /-- Continuing transcript writer. -/
  writer : Keccak.Writer
  /-- Authenticated batches in production order. -/
  openings : Array Opening
  /-- Named scalar-stream positions. -/
  boundaries : Array (String × Nat)
  /-- Complete prior encoded oracle and its private authentication data. -/
  previous : CompStark.Keccak.Merkle.Subtree
  /-- Determined zero prefix of the current encoded oracle. -/
  zeroPrefix : Nat

/-- Execute one production boundary, query introduction and its following scalar block. -/
def phaseM {M : Type → Type} [Monad M] (mark : String → Bool → M Unit) (workers : Nat)
    (level count : Nat) (state : PhaseState) : ExceptT String M PhaseState := do
  let mut vars := state.vars
  let mut rate := state.rate
  let mut table := state.table
  let mut weight := state.weight
  let mut writer := state.writer
  let mut openings := state.openings
  let mut boundaries := state.boundaries
  let mut previous := state.previous
  let mut zeroPrefix := state.zeroPrefix
  let terminal := vars ≤ 5
  let mut incoming := #[]
  let mut nextTree := previous
  if terminal then
    writer := writer.writeAll table
    boundaries := boundaries.push ("terminal plaintext", writer.stream.size)
  else
    let committed ← measured mark "commit" fun _ => commitExtensionScheduled workers (vars-4) (rate+3) table
    nextTree := committed.tree
    writer := writeRoot writer committed.tree
    boundaries := boundaries.push (s!"root {level+1}", writer.stream.size)
    let result ← measured mark "ood" fun _ => .ok (ood vars table writer)
    incoming := result.1
    writer := result.2
    boundaries := boundaries.push (s!"OOD {level+1}", writer.stream.size)
  writer ← measured mark "grind" fun _ => grind writer
  boundaries := boundaries.push (s!"nonce {level}", writer.stream.size)
  let (positions, sampled) := queries count (vars+rate) writer
  let (lambda, sampled) := sampled.sample
  writer := sampled
  if terminal then liftM (mark "final" true)
  let authenticated ← if terminal then liftExcept (previous.2.open positions.toList)
    else measured mark "open" fun _ => previous.2.open positions.toList
  openings := openings.push ⟨zeroPrefix, authenticated⟩
  let induced ← if terminal then liftExcept (induce vars rate positions lambda)
    else measured mark "induce" fun _ => induce vars rate positions lambda
  if !terminal then liftM (mark "introduce" true)
  writer := writer.writeAll (round table induced 1)
  boundaries := boundaries.push (s!"induction {level}", writer.stream.size)
  if terminal then
    weight := accumulate weight induced lambda
    let closing := advance 1 (fun _ _ => #[]) vars ⟨table, weight, writer⟩
    table := closing.table
    weight := closing.weight
    writer := closing.writer
    liftM (mark "final" false)
    boundaries := boundaries.push ("terminal rounds", writer.stream.size)
  else
    weight := accumulate (accumulate weight incoming lambda) induced (mul lambda lambda)
    liftM (mark "introduce" false)
    let folded ← liftM (advanceM mark 1 (fun table weight => round table weight 1) 4
      ⟨table, weight, writer⟩)
    table := folded.table
    weight := folded.weight
    writer := folded.writer
    boundaries := boundaries.push (s!"folds {level+1}", writer.stream.size)
    previous := nextTree
    zeroPrefix := 0
    vars := vars-4
    rate := rate+3
  return ⟨vars, rate, table, weight, writer, openings, boundaries, previous, zeroPrefix⟩

/-- Execute each tabulated production boundary in its original query order. -/
def phaseLoopM {M : Type → Type} [Monad M] (mark : String → Bool → M Unit) (workers : Nat) :
    Nat → List Nat → PhaseState → ExceptT String M PhaseState
  | _, [], state => pure state
  | level, count :: counts, state => do
      let next ← phaseM mark workers level count state
      phaseLoopM mark workers (level+1) counts next

/-- Production WHIR after the six initial lane rounds and their residual lookahead. -/
def openWhirM {M : Type → Type} [Monad M] (mark : String → Bool → M Unit) (workers : Nat) (logN : Nat) (initial : Commitment.Initial)
    (table weight : Array Scalar) (writer : Keccak.Writer) : ExceptT String M WhirResult := do
  if hlog : 15 ≤ logN ∧ logN ≤ 28 then
    if hr : 1 ≤ initial.rate ∧ initial.rate ≤ 4 then
      let counts := Instance.productionQueries ⟨initial.rate-1, by omega⟩ ⟨logN-15, by omega⟩
      let final ← phaseLoopM mark workers 0 counts
        ⟨logN-6, initial.rate, table, weight, writer, #[],
          #[("lane rounds", writer.stream.size)], initial.tree, 64-initial.live⟩
      return ⟨final.writer, final.openings, final.boundaries⟩
    else throw "initial inverse rate outside the production query table"
  else throw "opening dimension outside the production query table"

/-- Deterministic production WHIR with its diagnostic scalar boundaries. -/
def openWhir (logN : Nat) (initial : Commitment.Initial)
    (table weight : Array Scalar) (writer : Keccak.Writer) : Except String WhirResult :=
  (openWhirM (M := Id) (fun _ _ => pure ()) 1 logN initial table weight writer).run

/-- The complete combined opening, sharing the production kernels with phase measurements. -/
def openM {M : Type → Type} [Monad M] (mark : String → Bool → M Unit) (workers : Nat)
    (logN : Nat) (initial : Commitment.Initial) (stack : ByteArray) (points : Array PointClaim)
    (ringPoint : Array Scalar) (qOffset : Nat) (writer : Keccak.Writer) : ExceptT String M WhirResult := do
  if 6 ≤ logN then
    liftM (mark "pcs" true)
    measuredThen mark "ring" (fun _ => .ok (setup points.size writer)) fun (prepared, writer) =>
      measuredThen mark "basis" (fun _ => prepareOpeningBasis logN stack points ringPoint qOffset prepared) fun _ =>
        measuredThen mark "lanes" (fun _ =>
          .ok (laneRounds logN stack (buildWeight logN points ringPoint qOffset prepared) writer)) fun (table, weight, writer) => do
          let result ← openWhirM mark workers logN initial table weight writer
          liftM (mark "pcs" false)
          return result
  else throw "combined opening requires six complete lane variables"

/-- Worker selection preserves the complete measured phase, including errors and markers. -/
theorem phaseM_workers_eq {M : Type → Type} [Monad M]
    (mark : String → Bool → M Unit) (workers : Nat) :
    phaseM mark workers = phaseM mark 1 := by
  funext level count state
  simp only [phaseM, commitExtensionScheduled_eq]

/-- Every pool executes the same tabulated phase recursion. -/
theorem phaseLoopM_workers_eq {M : Type → Type} [Monad M]
    (mark : String → Bool → M Unit) (workers level : Nat) (counts : List Nat) (state : PhaseState) :
    phaseLoopM mark workers level counts state = phaseLoopM mark 1 level counts state := by
  induction counts generalizing level state with
  | nil => rfl
  | cons count counts ih => simp only [phaseLoopM, phaseM_workers_eq, ih]

/-- Worker scheduling preserves the production WHIR result. -/
theorem openWhirM_workers_eq {M : Type → Type} [Monad M]
    (mark : String → Bool → M Unit) (workers : Nat) :
    openWhirM mark workers = openWhirM mark 1 := by
  funext logN initial table weight writer
  simp only [openWhirM, phaseLoopM_workers_eq]

/-- The complete measured opening has the same certified result at every pool size. -/
theorem openM_workers_eq {M : Type → Type} [Monad M]
    (mark : String → Bool → M Unit) (workers : Nat) :
    openM mark workers = openM mark 1 := by
  funext logN initial stack points ringPoint offset writer
  simp only [openM, openWhirM_workers_eq]

/-- Little-endian fixed-width vector length. -/
def lengthBytes (n : Nat) : ByteArray :=
  ⟨(List.range 8).toArray.map fun i => (n.toUInt64 >>> (8*i).toUInt64).toUInt8⟩

/-- Exact fixed-integer bincode proof, including canonical Merkle vector lengths. -/
def serialize (result : WhirResult) : ByteArray := Id.run do
  let mut bytes := lengthBytes result.writer.stream.size
  for scalar in result.writer.stream do bytes := bytes ++ scalarBytes scalar
  bytes := bytes ++ lengthBytes result.openings.size
  for opening in result.openings do
    let rows := PcsTransport.openingRows opening.zeroPrefix opening.authenticated
    bytes := bytes ++ lengthBytes rows.length
    for row in rows do bytes := bytes ++ lengthBytes (row.size/8) ++ row
    bytes := bytes ++ lengthBytes opening.authenticated.siblingHashes.length ++
      PcsTransport.openingHashes opening.authenticated
  return bytes

end LeanVmSecurity.Prover.PcsNative

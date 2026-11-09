/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.GroupedRefinement
public import LeanVmSecurity.Prover.Bus.InputRefinement
public import LeanVmSecurity.Prover.Bus.EndpointRefinement
public import LeanVmSecurity.Prover.Bus.DescentRefinement
public import LeanVmSecurity.Prover.Bus.TableRefinement
public import LeanVmSecurity.Prover.Bus.MessageRefinement
public import LeanVmSecurity.Prover.Bus.LayerMessageRefinement
public import LeanVmSecurity.Prover.Bus.TableMessageRefinement
public import LeanVmSecurity.Prover.Bus.TableAggregateRefinement
public import LeanVmSecurity.Prover.Bus.TableClaimRefinement
public import LeanVmSecurity.Prover.Bus.TableSigmaRefinement
public import LeanVmSecurity.Prover.Bus.FormDegreeRefinement
public import LeanVmSecurity.Prover.Bus.SourceFormRefinement
public import LeanVmSecurity.Prover.Bus.TableFormRefinement
public import LeanVmSecurity.Prover.Bus.OpeningRefinement
public import LeanVmSecurity.Prover.Bus.LeafRefinement
public import LeanVmSecurity.Prover.Bus.LeafAssemblyRefinement
public import LeanVmSecurity.Prover.Bus.TableTerminalRefinement
public import LeanVmSecurity.Prover.Bus.TableTranscriptRefinement
public import LeanVmSecurity.Prover.Bus.BoundaryOpeningRefinement
public import LeanVmSecurity.Prover.Bus.Completeness
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command
public import LeanVmSecurity.Commit.Program

/-! Exact pinned-Rust coefficient-stream comparisons. -/

@[expose] public section
namespace LeanVmSecurityTests.ProverBus
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Prover LeanVmSecurity.Prover.Bus

/-- Decode complete three-limb extension scalars, rejecting partial words. -/
def readScalars (path : System.FilePath) : IO (Array Scalar) := do
  let bytes ← IO.FS.readBinFile path
  unless bytes.size % 24 == 0 do throw (IO.userError s!"partial scalar in {path}")
  return Array.ofFn fun i : Fin (bytes.size / 24) =>
    ⟨⟨Commit.readWord bytes (24 * i.val)⟩, ⟨Commit.readWord bytes (24 * i.val + 8)⟩,
      ⟨Commit.readWord bytes (24 * i.val + 16)⟩⟩

/-- Compare all coefficient bytes, reporting the first differing position. -/
def compareScalars (path : System.FilePath) (values : Array Scalar) : IO Unit :=
  do
  let expected ← IO.FS.readBinFile path
  let actual := values.foldl (fun bytes a => bytes ++ scalarBytes a) ByteArray.empty
  unless expected == actual do
    let difference := (List.range (min actual.size expected.size)).find?
      (fun i => actual[i]! != expected[i]!)
    throw (IO.userError s!"{path}: got {actual.size} bytes, expected {expected.size}; first difference {difference}")

/-- Read canonical public input from the reference harness's two three-limb words. -/
def fixtureInput (directory : String) : IO PublicInput := do
  let input ← IO.FS.readBinFile s!"{directory}/input.bin"
  unless input.size == 48 && Commit.readWord input 16 == 0 && Commit.readWord input 40 == 0 do
    throw (IO.userError "invalid fixture public input")
  return ⟨fun i => wordLane (Commit.readWord input (#[0, 8, 24, 32][i.val]!))⟩

/-- Decode fixed compiler advice; words are positional and malformed tags are rejected. -/
def fixtureExecutable (directory : String) (prog : Program) : IO Executable := do
  let frame ← IO.FS.readBinFile s!"{directory}/frame.bin"
  let encoded ← IO.FS.readBinFile s!"{directory}/hints.bin"
  let mut cursor := 0
  let mut hints := #[]
  for _ in [0:2 ^ prog.logSize] do
    if cursor + 8 > encoded.size then throw (IO.userError "truncated advice")
    let count := (Commit.readWord encoded cursor).toNat
    cursor := cursor + 8
    let mut row := []
    for _ in [0:count] do
      let tag := (Commit.readWord encoded cursor).toNat
      let width := if tag == 0 then 2 else if tag == 3 then 6 else 3
      if cursor + 8 * width > encoded.size then throw (IO.userError "truncated advice")
      let word := fun i => (Commit.readWord encoded (cursor + 8 * i)).toNat
      let hint ← match tag with
        | 0 => pure (Hint.frameAddress (word 1))
        | 1 => pure (Hint.alloc (word 1) (word 2))
        | 2 => pure (Hint.allocDyn (word 1) (word 2))
        | 3 => pure (Hint.allocFrames (word 1) (word 2) (word 3) (K.ofBits (word 4)) (word 5))
        | _ => throw (IO.userError "unknown advice")
      row := row ++ [hint]
      cursor := cursor + 8 * width
    hints := hints.push row
  unless cursor == encoded.size && frame.size == 8 do throw (IO.userError "trailing advice")
  return ⟨prog, (Commit.readWord frame 0).toNat, fun i => hints[i.val]!⟩

/-- Check the product-tree reduction from the actual production duplex prefix. -/
def gkrFixture (name : String) : IO Unit := do
  let witness := s!"tests/fixtures/witness/{name}"
  let directory := s!"tests/fixtures/bus/{name}"
  let bytecode ← IO.FS.readBinFile s!"{witness}/bytecode.bin"
  let input ← IO.FS.readBinFile s!"{witness}/input.bin"
  let initial := Transcript.seed bytecode (Vector.ofFn fun i : Fin 32 =>
    input[#[0, 8, 24, 32][i.val / 8]! + i.val % 8]!)
  let prelude ← readScalars s!"{directory}/prefix.bin"
  let writer : Writer := ⟨initial, #[], #[]⟩
  let mut writer := writer.writeAll prelude
  for _ in [0:5] do writer := writer.sample.2
  compareScalars s!"{directory}/alpha-beta.bin" writer.challenges
  let a ← readScalars s!"{directory}/leaves-0.bin"
  let b ← readScalars s!"{directory}/leaves-1.bin"
  let c ← readScalars s!"{directory}/leaves-2.bin"
  let depth := Nat.clog 2 a.size
  let started ← IO.monoNanosNow
  let (result, finalWriter) ← IO.ofExcept (proveGkr depth #v[a, b, c] writer)
  let ended ← IO.monoNanosNow
  compareScalars s!"{directory}/gkr-stream.bin" (finalWriter.stream.extract prelude.size finalWriter.stream.size)
  compareScalars s!"{directory}/bus-point.bin" result.point
  compareScalars s!"{directory}/gkr-values.bin" result.values.toArray
  IO.println s!"{name}: GKR bytes passed; ns={ended - started} depth={depth}"

/-- Malformed tree prefixes and unbalanced roots fail; implicit identity trees remain valid. -/
def negativeRegressions : IO Unit := do
  let writer : Writer := ⟨Transcript.seed ByteArray.empty (Vector.replicate 32 0), #[], #[]⟩
  match proveGkr 0 #v[#[one, one], #[one], #[]] writer with
  | .error "leaf prefix exceeds the announced tree depth" => pure ()
  | _ => throw (IO.userError "oversized tree was accepted")
  match proveGkr 0 #v[#[zero], #[one], #[]] writer with
  | .error "unbalanced push/pull product" => pure ()
  | _ => throw (IO.userError "unbalanced product was accepted")
  for depth in [:5] do
    let (result, finalWriter) ← IO.ofExcept (proveGkr depth #v[#[], #[], #[]] writer)
    unless result.point.size == depth && result.values.toArray.all (equal one) &&
        result.roots.toArray.all (equal one) && finalWriter.stream.size ≥ 2 do
      throw (IO.userError "implicit identity tree failed")
  IO.println "bus negative and empty-tree regressions passed"

/-- Identity runs and transposed message/fold lanes preserve ragged child tables and complete buffers. -/
def identityRunRegressions : IO Unit := do
  let challenge : Scalar := ⟨⟨0x123456789abcdef0⟩,⟨0xfedcba9876543210⟩,⟨0x101010101010101⟩⟩
  for n in [0,1,4,7,8,12,16,63,64,65,128,144] do
    for pattern in [:3] do
      let values := Array.ofFn fun i : Fin n =>
        if pattern = 0 || (pattern = 1 && 2 ≤ i.val/4 && i.val/4 < 13) || (pattern = 2 && i.val/4%3 = 1) then one
        else (⟨⟨UInt64.ofNat (i.val+2)⟩,⟨UInt64.ofNat (i.val*17+5)⟩,⟨11⟩⟩ : Scalar)
      let packed ← IO.ofExcept (ScalarBuffer.ofArray values)
      let runs := layerIdentityRuns packed
      let pairs := pairIdentityRuns packed runs
      for row in [:n/8] do
        unless inIdentityRuns pairs row == decide (identityRow packed (2*row) ∧ identityRow packed (2*row+1)) do
          throw (IO.userError "identity-run index does not classify a complete child pair")
      let weights := Array.ofFn fun i : Fin ((n+7)/8) =>
        (⟨⟨UInt64.ofNat (i.val+1)⟩,⟨5⟩,⟨7⟩⟩ : Scalar)
      let equality ← IO.ofExcept (ScalarBuffer.ofArray weights)
      unless decide (roundTailEight packed equality runs = roundTail values weights) do
        throw (IO.userError "identity-run eight-lane message differs")
      for r in [zero,one,challenge] do
        let shared := CompStark.Sumcheck.prepare r
        let folded := packed.foldTrackedEight shared runs
        unless decide (folded.toArray = foldChildren values shared) do
          throw (IO.userError "identity-run eight-lane fold differs")
  IO.println "bus identity-run and eight-lane regressions passed"

/-- Greedy factoring uses remaining degrees, canonical edges, cancellation and highest-column ties. -/
def greedyGroupingRegressions : IO Unit := do
  let star : Form := [(one,[1,2]),(one,[1,3]),(one,[1,4]),(one,[2,5]),(one,[3,5]),(one,[4,5])]
  let groups := groupForms star
  unless groups.map Prod.fst == [5,1] do
    throw (IO.userError "greedy groups do not remove incident edges before recounting")
  let squares : Form := [(one,[7,7]),(one,[1,7]),(one,[1,2])]
  unless (groupForms squares).map Prod.fst == [7,2] do
    throw (IO.userError "greedy square/tie grouping differs")
  let cancelled : Form := [(one,[2,8]),(one,[8,2]),(zero,[4]),(one,[3,3])]
  let compiled := Grouped.ofForm cancelled
  unless compiled.linear.isEmpty && compiled.groups.toList.map Prod.fst == [3] do
    throw (IO.userError "unordered product cancellation retained empty factors")
  for source in [star,squares,cancelled,[]] do
    let mut edges := productEdges source
    while !edges.isEmpty do
      let columns := edges.flatMap Prod.snd
      let chosen := greedyColumn edges columns.head! columns.tail
      for column in columns do
        unless columnUses edges column ≤ columnUses edges chosen &&
            (columnUses edges column != columnUses edges chosen || column ≤ chosen) do
          throw (IO.userError "shared degree array disagrees with independent edge counts")
      edges := edges.filter fun term => !term.2.contains chosen
    for seed in [:7] do
      let row := Array.ofFn fun i : Fin 10 =>
        (⟨⟨UInt64.ofNat (i.val*13+seed+1)⟩,⟨UInt64.ofNat (seed*17)⟩,⟨5⟩⟩ : Scalar)
      let grouped := Grouped.ofForm source
      let value := grouped.groups.foldl (fun value (left,right) =>
        add value (mul row[left]! (eval right (fun i => row[i]!)))) (eval grouped.linear (fun i => row[i]!))
      unless equal value (eval source (fun i => row[i]!)) do
        throw (IO.userError "greedy factoring changed the complete polynomial value")
  IO.println "bus greedy grouping regressions passed"

/-- Packed factor columns agree with row kernels across empty, odd and complete row shapes. -/
def packedColumnRegressions : IO Unit := do
  let challenge : Scalar := ⟨⟨0x123456789abcdef0⟩, ⟨0xfedcba9876543210⟩, ⟨0x101010101010101⟩⟩
  for count in [0, 1, 3] do
    let form : Grouped := ⟨[], Array.replicate count (0, [])⟩
    for height in [0, 1, 2, 3, 6, 16, 17, 18, 32, 34] do
      let rows := Array.ofFn fun i : Fin height => Array.ofFn fun c : Fin form.width =>
        let seed := if c.val%2 = 1 && i.val%3 = 0 then 0
          else UInt64.ofNat (17 * i.val + 31 * c.val + 1)
        (⟨⟨seed⟩, ⟨seed * 23⟩, ⟨seed * 101⟩⟩ : Scalar)
      let packed ← IO.ofExcept (PackedColumns.ofRows form.width rows)
      unless decide (packed.toRows = rows) do throw (IO.userError "packed table round trip failed")
      let weights := Array.ofFn fun i : Fin (height / 2) =>
        (⟨⟨UInt64.ofNat (i.val + 1)⟩, ⟨5⟩, ⟨7⟩⟩ : Scalar)
      let equality ← IO.ofExcept (ScalarBuffer.ofArray weights)
      unless decide (packed.round count.toUSize equality = form.round rows weights) do
        throw (IO.userError "packed table coefficients differ")
      let coefficients := packed.round count.toUSize equality
      for z in [zero, one, challenge] do
        let pair := packed.endpointRound count.toUSize equality (equal z zero)
        let endpoint := if equal z zero then add (add coefficients[0] coefficients[1]) coefficients[2]
          else coefficients[0]
        unless equal pair[0] endpoint && equal pair[1] coefficients[2] do
          throw (IO.userError "two-point packed table coefficients differ")
        for debt in [zero, challenge] do
          let claim := add (add coefficients[0] (mul z (add coefficients[1] coefficients[2]))) debt
          let message := endpointCubic z claim debt pair[0] pair[1]
          unless decide (message = compressedCubic z coefficients) do
            throw (IO.userError "running-claim endpoint reconstruction differs")
      for r in [zero, one, challenge] do
        let prepared := CompStark.Sumcheck.prepare r
        unless decide ((packed.bindHigh prepared).toRows = bindHigh rows prepared) do
          throw (IO.userError "packed high-variable fold differs")
  for height in [0, 1, 2, 3, 6, 16, 17, 18, 32, 34] do
    let rows := Array.ofFn fun i : Fin height => #[BF64.Word.mk (UInt64.ofNat (17 * i.val + 1))]
    for n in [:6] do
      let point := Array.replicate n challenge
      let prepared := point.map CompStark.Sumcheck.prepare
      for column in [0, 1] do
        let value ← IO.ofExcept (columnOpening rows column prepared)
        let expected := if column = 1 ∨ height / 2 ^ n = 0 then zero
          else mleBasePrepared (rows.map fun row => row[column]!) prepared
        unless equal value expected do throw (IO.userError "packed terminal opening differs")
  IO.println "packed table shape and coefficient regressions passed"

/-- Construct the witness from fixed bytecode and compare the complete bus/table transcript. -/
def fullFixture (name : String) : IO Unit := do
  let witness := if name == "fibonacci-50000" then s!".lake/witness-workloads/{name}"
    else s!"tests/fixtures/witness/{name}"
  let directory := if name == "fibonacci-50000" then s!".lake/bus-workloads/{name}"
    else s!"tests/fixtures/bus/{name}"
  let bytecode ← IO.FS.readBinFile s!"{witness}/bytecode.bin"
  let some prog := Commit.decodeProgram bytecode | throw (IO.userError "invalid bytecode")
  let publicInput ← fixtureInput witness
  let code ← fixtureExecutable witness prog
  let machine ← IO.ofExcept ((Fast.Native.execute code publicInput 16 (2 ^ 32)).mapError (fun e => s!"{repr e}"))
  let input := inputOfMachine prog 16 machine
  let initial := Transcript.seed bytecode (Vector.ofFn fun i : Fin 32 =>
    (Commit.wordBytes (publicInput.lanes ⟨i.val / 8, by omega⟩))[i.val % 8]!)
  let prelude ← readScalars s!"{directory}/prefix.bin"
  let writer := (Writer.mk initial #[] #[]).writeAll prelude
  let challenges ← readScalars s!"{directory}/alpha-beta.bin"
  let weights := equalityTable (challenges.extract 0 4)
  for side in List.finRange 3 do
    let leaves := buildLeaves prog input (if side.val == 2 then #[one] ++ Array.replicate 15 zero else weights)
      (if side.val == 2 then zero else challenges[4]!) side
    compareScalars s!"{directory}/leaves-{side.val}.bin" leaves
  let started ← IO.monoNanosNow
  let (bus, next) ← IO.ofExcept (prove prog input writer)
  let busEnd ← IO.monoNanosNow
  compareScalars s!"{directory}/sigmas.bin" (bus.sigmas.toArray.flatMap Vector.toArray)
  let (tables, finalWriter) ← IO.ofExcept (proveTables prog input bus next)
  let endTime ← IO.monoNanosNow
  compareScalars s!"{directory}/stream.bin" (finalWriter.stream.extract prelude.size finalWriter.stream.size)
  compareScalars s!"{directory}/xi.bin" #[tables.xi]
  compareScalars s!"{directory}/challenges.bin" finalWriter.challenges
  compareScalars s!"{directory}/table-values.bin" (tables.values.toArray.flatten)
  let points := (List.finRange 6).toArray.flatMap fun t => tables.point.extract 0 (input.layout.height t)
  compareScalars s!"{directory}/table-point.bin" points
  IO.println s!"{name}: complete bus/table bytes passed; bus_ns={busEnd - started} constraints_ns={endTime - busEnd}"

end LeanVmSecurityTests.ProverBus

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "LeanVmSecurity.Prover.Bus." then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"

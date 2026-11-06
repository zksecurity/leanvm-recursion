/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.GroupedRefinement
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
  let (tables, finalWriter) := proveTables prog input bus next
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

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Stack
public import LeanVmSecurity.Commit.Program
meta import LeanVmSecurity.Prover.Stack
meta import LeanVmSecurity.Commit.Program

/-! Exact executed rows, padding, memory, placements and committed-stack comparisons with pinned Rust. -/

@[expose] public section
namespace LeanVmSecurityTests.Witness
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance LeanVmSecurity.Prover

/-- Serialize a contiguous K buffer in production little-endian word order. -/
def bytes (words : Array K) : ByteArray := Commit.leafBytes words.toList

/-- Compare every byte and identify the first differing word on failure. -/
def compareBytes (path : System.FilePath) (actual : ByteArray) : IO Unit := do
  let expected ← IO.FS.readBinFile path
  unless actual == expected do
    let difference := (List.range (min actual.size expected.size)).find?
      (fun i => actual[i]! != expected[i]!)
    throw (IO.userError s!"{path}: got {actual.size} bytes, expected {expected.size}; first difference at byte {difference}")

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

/-- Convert semantic rows to the production table's public value-column order. -/
def rustRows (table : Fin 6) (rows : Array (Array K)) : Array K :=
  rows.flatMap fun row => Array.ofFn fun c : Fin (tableValueWidth table) => row[tableValueColumn table c]?.getD 0

/-- Execute solely from bytecode/public input and compare all retained witness buffers with Rust. -/
def fixture (name : String) : IO Unit := do
  let directory := s!"tests/fixtures/witness/{name}"
  let bytecode ← IO.FS.readBinFile s!"{directory}/bytecode.bin"
  let some prog := Commit.decodeProgram bytecode | throw (IO.userError "bytecode decode failed")
  let input ← fixtureInput directory
  let code ← fixtureExecutable directory prog
  let executeStart ← IO.monoNanosNow
  let .ok machine := execute code input 16 2000 | throw (IO.userError "witness execution failed")
  let executeEnd ← IO.monoNanosNow
  let w := machine.witness prog
  let malformed : Witness prog := {w with rows := fun _ => [#[]]}
  unless (certify prog input malformed).toOption.isNone do
    throw (IO.userError "malformed witness certified")
  let stack := packedStack w
  let buildEnd ← IO.monoNanosNow
  let .ok certified := certify prog input w | throw (IO.userError "arithmetization certificate failed")
  let certifyEnd ← IO.monoNanosNow
  IO.println s!"{name}: steps={machine.steps.size} words={stack.size} execute_ns={executeEnd - executeStart} build_ns={buildEnd - executeEnd} certify_ns={certifyEnd - buildEnd}"
  let w := certified.witness
  compareBytes s!"{directory}/memory.bin" (bytes (machine.memory.words.flatMap fun value => (limbs value).toArray))
  compareBytes s!"{directory}/counts.bin" (bytes (Array.ofFn fun table => K.ofBits ((w.rows (tableOpcode table)).length)))
  for table in List.finRange 6 do
    compareBytes s!"{directory}/executed-{table.val}.bin" (bytes (rustRows table ((w.rows (tableOpcode table)).toArray)))
    compareBytes s!"{directory}/padded-{table.val}.bin" (bytes (rustRows table (paddedRows w table)))
  compareBytes s!"{directory}/placements.bin" (bytes ((placements w).flatMap fun p => #[K.ofBits p.height, K.ofBits p.offset]))
  compareBytes s!"{directory}/stack.bin" (bytes stack)
  compareBytes s!"{directory}/q-keccak.bin" (bytes (pieceWords w .keccak))

/-- Exercise write-once failures, deferred equalities, aliases, back-solving and active Keccak. -/
def regressions : Except Error Bool := do
  let memory := Memory.empty 6
  if memory.addresses.lookup 0 |>.isSome then return false
  if (memory.read 0).toOption.isSome then return false
  let linked ← (← memory.equate 2 3).equate 3 4
  let linked ← linked.write 4 (ofK (K.ofBits 19))
  if (← linked.read 2) ≠ ofK (K.ofBits 19) then return false
  if (linked.write 2 0).toOption.isSome then return false
  let (c0, linked) ← linked.bump 2
  let (c1, _) ← linked.bump 2
  if c0 ≠ 1 ∨ c1 ≠ g then return false
  let memory ← memory.write 2 (ofK (K.ofBits 7))
  let memory ← memory.write 4 (ofK (K.ofBits 7 * K.ofBits 11))
  let (memory, _, _) ← perform memory Regs.initial (.mulNative (gpow 2) (gpow 3) (gpow 4))
  if (← memory.read 3) ≠ ofK (K.ofBits 11) then return false
  let (memory, _, _) ← perform memory Regs.initial (.xor (gpow 2) (gpow 3) (gpow 5))
  if (← memory.read 5) ≠ ofK (K.ofBits 7 + K.ofBits 11) then return false
  let mut zero := Memory.empty 6
  for i in [0:13] do zero ← zero.write i 0
  let ins := Instr.keccak (fun i => gpow i.val) (gpow 4) (gpow 8) (gpow 9) (gpow 16) false true
  let (permuted, accesses, _) ← perform zero Regs.initial ins
  if accesses.size ≠ 26 then return false
  for c in List.finRange 13 do
    if (← permuted.read (16 + c.val)) ≠ stateToCells true (keccakState (fun _ => 0)) c then return false
  let bad := {memory.addresses with index := memory.addresses.index.insert 0 0}
  return bad.lookup 0 |>.isNone

#guard regressions = .ok true
#guard countColumns (4 : Fin 6) = [8, 9, 10, 11]

#eval fixture "set"
#eval fixture "fibonacci"
#eval fixture "keccak"

end LeanVmSecurityTests.Witness

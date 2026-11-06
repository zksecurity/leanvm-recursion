/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.Witness
public import LeanVmSecurity.Prover.Fast.NativeStackRefinement
public import LeanVmSecurity.Prover.Fast.NativeInitializationRefinement
public import LeanVmSecurity.Prover.Fast.NativeRecordRefinement
public import LeanVmSecurity.Prover.Fast.NativePieceRefinement
public import LeanVmSecurity.Prover.Fast.NativePackedExt
public import LeanVmSecurity.Prover.Fast.NativeTraceEmissionRefinement
meta import LeanVmSecurity.Prover.Fast.NativeStackRefinement
meta import LeanVmSecurity.Prover.Fast.NativeInitializationRefinement
meta import LeanVmSecurity.Prover.Fast.NativeRecordRefinement
meta import LeanVmSecurity.Prover.Fast.NativePieceRefinement
meta import LeanVmSecurity.Prover.Fast.NativePackedExt
meta import LeanVmSecurity.Prover.Fast.NativeTraceEmissionRefinement
meta import LeanVmSecurityTests.Witness
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Packed execution, direct physical columns, failure modes and kernel trust regressions. -/

@[expose] public section
namespace LeanVmSecurityTests.FastWitness
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Prover LeanVmSecurity.Prover.Fast BF64

/-- Check the exact rejection reason without inspecting a successful result's carrier. -/
def failsAs {α : Type} (expected : Error) : Except Error α → Bool
  | .error actual => decide (actual = expected)
  | .ok _ => false

/-- Exercise packed writes, deferred equalities, alias counts, extension back-solving and rejected reads. -/
def regressions : Except Error Bool := do
  let book ← WordBook.build 64 (by have := USize.le_size; omega)
  let memory := WordMemory.empty ⟨6, {}⟩ 64 (by have := USize.le_size; omega)
  if book.lookup ⟨0⟩ |>.isSome then return false
  if !failsAs .uninitialized (memory.read 0) then return false
  let memory ← (← memory.equate 2 3).equate 3 4
  let value : WordExt3 := ⟨⟨7⟩, ⟨11⟩, ⟨19⟩⟩
  let memory ← memory.write 4 value
  if (← memory.read 2) ≠ value then return false
  if !failsAs .conflict (memory.write 2 (Native.base ⟨0⟩)) then return false
  let (c0, memory) ← Native.bump book memory 2
  let (c1, memory) ← Native.bump book memory 2
  if c0.val ≠ 1 ∨ c1.val ≠ 2 then return false
  let (counts, memory) ← Native.bumpAll book memory #[2, 2, 2]
  if counts ≠ #[⟨4⟩, ⟨8⟩, ⟨16⟩] then return false
  let memory ← memory.write 6 ⟨⟨5⟩, ⟨13⟩, ⟨23⟩⟩
  let result := Native.product value ⟨⟨5⟩, ⟨13⟩, ⟨23⟩⟩
  let memory ← memory.write 7 result
  let (memory, accesses, _) ← Native.perform book memory ⟨⟨1⟩, ⟨1⟩⟩ none
    (.mulNative (book.power 2) (book.power 5) (book.power 7))
  if accesses ≠ #[2, 5, 7] then return false
  if (← memory.read 5) ≠ ⟨⟨5⟩, ⟨13⟩, ⟨23⟩⟩ then return false
  let (memory, _, _) ← Native.perform book memory ⟨⟨1⟩, ⟨1⟩⟩ none
    (.xor (book.power 2) (book.power 5) (book.power 8))
  if (← memory.read 8) ≠ WordExt3.add value ⟨⟨5⟩, ⟨13⟩, ⟨23⟩⟩ then return false
  if !failsAs .uninitialized (Native.perform book memory ⟨⟨1⟩, ⟨1⟩⟩ none
      (.xor (book.power 2) (book.power 9) (book.power 10))) then return false
  let memory ← memory.write 10 (Native.base ⟨0⟩)
  if !failsAs .zeroDivisor (Native.perform book memory ⟨⟨1⟩, ⟨1⟩⟩ none
      (.mulNative (book.power 10) (book.power 9) (book.power 7))) then return false
  if !failsAs .uninitialized (Native.perform book memory ⟨⟨1⟩, ⟨1⟩⟩ none
      (.mulNative (book.power 10) (book.power 9) (book.power 11))) then return false
  if !failsAs .notInK (Native.requireWord value) then return false
  if !failsAs .address (memory.write 64 value) then return false
  for i in [0:64] do
    if book.lookup (book.power i) ≠ some i then return false
  return true

/-- Compare native memory, every executed row and the direct committed stack with pinned Rust. -/
def fixture (name : String) : IO Unit := do
  let directory := s!"tests/fixtures/witness/{name}"
  let bytecode ← IO.FS.readBinFile s!"{directory}/bytecode.bin"
  let some prog := Commit.decodeProgram bytecode | throw (IO.userError "bytecode decode failed")
  let input ← Witness.fixtureInput directory
  let code ← Witness.fixtureExecutable directory prog
  unless failsAs .shape (Native.execute code input 15 2000) do
    throw (IO.userError "native shape rejection failed")
  unless failsAs .fuel (Native.execute code input 16 0) do
    throw (IO.userError "native fuel rejection failed")
  let .ok machine := Native.execute code input 16 2000 | throw (IO.userError "native execution failed")
  Witness.compareBytes s!"{directory}/memory.bin" machine.memory.values.val.bytes
  let counts := Array.ofFn fun t : Fin 6 =>
    K.ofBits ((machine.steps.filter (fun step => Native.table step.instruction == t.val)).size)
  Witness.compareBytes s!"{directory}/counts.bin" (Witness.bytes counts)
  for t in List.finRange 6 do
    let rows := (machine.steps.filter (fun step => Native.table step.instruction == t.val)).map
      (fun step => (Native.row machine step).map Word.toField)
    Witness.compareBytes s!"{directory}/executed-{t.val}.bin" (Witness.bytes (Witness.rustRows t rows))
  let .ok stack := Native.stack 16 prog machine | throw (IO.userError "native stack failed")
  Witness.compareBytes s!"{directory}/stack.bin" stack
  IO.println s!"{name}: native memory, executed rows and direct stack match Rust"

end LeanVmSecurityTests.FastWitness

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if (name.toString.splitOn "LeanVmSecurity.Prover.Fast").length > 1 then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"

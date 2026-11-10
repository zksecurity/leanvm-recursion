/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Validator
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CompilerPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RangePinned
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SynthesisPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MemoryPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Program
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CompilerPinned
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RangePinned
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SynthesisPinned
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MemoryPinned
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowPinned
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopPinned
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopPinned
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source
public meta import LeanVmSecurity.Recursion.Guest.Translation.Program

/-! Exhaustive diagnostics distinguish imported coverage from successful source translation validation. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Pinned
open LeanVmSecurity.Semantics

/-- A compiler-exported range identifies every emitted instruction exactly once. -/
structure CompiledRange where
  /-- The compiler's function or helper name. -/
  name : String
  /-- The first emitted instruction index. -/
  entry : Nat
  /-- The number of emitted instructions. -/
  size : Nat

/-- The complete range manifest exported with the pinned bytecode. -/
def rangeText : String :=
  include_str ".."/".."/".."/".."/".."/"tests"/"fixtures"/"guest-translation"/"ranges.txt"

/-- Parse every range, rejecting malformed names or numeric fields. -/
def ranges : Option (List CompiledRange) := (rangeText.splitOn "\n").mapM fun row => do
  match row.splitOn "," with
  | [name, entry, size] =>
    guard (!name.isEmpty)
    pure ⟨name, ← entry.toNat?, ← size.toNat?⟩
  | _ => none

/-- Check complete contiguous coverage with no empty ranges or omitted instructions. -/
def partition (total : Nat) : Nat → List CompiledRange → Bool
  | next, [] => next == total
  | next, row :: rest => row.entry == next && row.size > 0 &&
      partition total (next + row.size) rest

/-- Count every jump in a compiled range, including untaken membership-check jumps. -/
def jumpCount (code : Array Translation.Pinned.RawInstruction) (row : CompiledRange) : Nat :=
  (code.extract row.entry (row.entry + row.size)).foldl (fun count ins =>
    match ins with | .jump .. => count + 1 | _ => count) 0

/-- The explicit complete-range obligations retain their compiler identities without counting repeated checks twice. -/
def supportedIndices : List Nat :=
  (SynthesisPinned.checkedIndices ++ MemoryPinned.checkedIndices ++ FlowPinned.checkedIndices ++
    LoopPinned.checkedIndices ++ SourceLoopPinned.checkedIndices).eraseDups

/-- Scan every range and distinguish dispatcher initialization from unsupported control flow. -/
def diagnostics : Bool :=
  match Translation.Pinned.parsed, ranges with
  | some code, some rows => code.size == 488806 && rows.length == 992 &&
      source.funcs.length == 120 && source.arrays.length == 85 &&
      supportedIndices.length == 337 && supportedIndices.all (· < 991) &&
      CompilerPinned.diagnostics code && RangePinned.accepted code && SynthesisPinned.accepted code && LoopPinned.accepted code && MemoryPinned.accepted code && FlowPinned.accepted code && SourceLoopPinned.accepted code &&
      partition code.size 0 rows &&
      (rows.filter (fun row => jumpCount code row > 0)).length == 991 &&
      (rows.filter (fun row => jumpCount code row == 0)).all
        (fun row => row.name == "__jump_tables" && row.entry == 0 && row.size == 16555)
  | _, _ => false

/-- One native check covers all compiler metadata and accepts every listed complete source-range certificate. -/
theorem diagnostics_checked : diagnostics = true := by native_decide

/-- The imported main is the actual source definition before lowering. -/
theorem main_lookup : source.function "main" = some function118 := by rfl

/-- The scalar checker rejects the pinned source main for every program and certificate. -/
theorem main_unsupported (prog : Program) (cert : Certificate) : validate source prog cert = false := by
  have hc : checkMain source (cert.code.filterMap instructionEquation) cert.clauses = false := by
    rw [checkMain, main_lookup]
    cases cert.clauses with
    | nil => rfl
    | cons clause rest => cases clause <;> rfl
  simp only [validate, hc, Bool.and_false]

end LeanVmSecurity.Recursion.Translation.Dsl.Pinned

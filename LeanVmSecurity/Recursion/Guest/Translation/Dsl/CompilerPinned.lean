/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CompilerData

/-! Complete compiler-certificate consumption, distinct from source simulation acceptance. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.CompilerPinned
open Compiler

/-- Check every function's exact ABI and contiguous emitted range. -/
def functions : Nat → List Function → Bool
  | pc, [] => pc == 488806
  | pc, f :: rest => f.check pc && functions (pc + f.size) rest

/-- Parse and check all source cutpoints, scope nesting and frame maps, with no omitted function. -/
def scopes : Option Nat := do
  let texts := CompilerData.eventText.splitOn "\n\n" |>.toArray
  guard (texts.size = CompilerData.functions.size)
  (Array.range texts.size).foldlM (init := 0) fun count index => do
    let text ← texts[index]?
    let f ← CompilerData.functions[index]?
    let records ← events text
    guard ((records.filter (fun e => e.kind == 0)).size = 1)
    guard (checkEvents CompilerData.names.size CompilerData.expressions.size
      CompilerData.functions.size CompilerData.bindings f records)
    pure (count + records.size)

/-- Parse every exported jump-table slot in initialization order. -/
def targets : Option (Array Target) :=
  (CompilerData.targetText.splitOn "\n").toArray.mapM fun line => record line >>= target

/-- Check all imported compiler records against the complete pinned raw instruction array. -/
def diagnostics (code : Array Translation.Pinned.RawInstruction) : Bool :=
  CompilerData.functions.size == 991 && functions 16555 CompilerData.functions.toList &&
    scopes == some 2287309 && match targets with
    | none => false
    | some slots => slots.size == 16555 && (slots.zipIdx.all fun (t, index) =>
      checkTarget code CompilerData.functions index t)

end LeanVmSecurity.Recursion.Translation.Dsl.CompilerPinned

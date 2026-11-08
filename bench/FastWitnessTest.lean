/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.FastWitness
public import LeanVmSecurity.Commit.Program

/-! Native regression entry point for approved packed byte-array accessors. -/

@[expose] public section
open LeanVmSecurity.Semantics

/-- Direct serialization retains every instruction slot, byte order and unrestricted operand bit. -/
def programImageRegression : IO Unit := do
  let hi := wordLane 0xfedcba9876543210
  let instructions : Vector Instr 8 := #v[
    .xor hi 1 0, .mulNative 0 hi 1,
    .setConstant hi (LeanVmSecurity.Field.E.ofLimbs hi 1 0),
    .deref hi 0 1 .cell, .deref 0 hi 1 .pc, .deref 1 0 hi .fp,
    .jump hi 1 0, .keccak (fun _ => hi) 1 0 hi 1 true false]
  let prog : Program := ⟨3, by decide, fun i => instructions[i]⟩
  let expected : ByteArray :=
    ⟨((LeanVmSecurity.Commit.programWords prog).flatMap LeanVmSecurity.Commit.wordBytes).toArray⟩
  unless LeanVmSecurity.Commit.programBytes prog == expected do
    throw (IO.userError "native program image differs from its column-major specification")
  unless LeanVmSecurity.Commit.leafBytes [] == ByteArray.empty do
    throw (IO.userError "empty native leaf serialization")

/-- Run packed-memory failure cases and every pinned witness fixture as compiled code. -/
def main : IO Unit := do
  programImageRegression
  let good ← IO.ofExcept (LeanVmSecurityTests.FastWitness.regressions.mapError (fun e => s!"{repr e}"))
  unless good do throw (IO.userError "native witness regression failed")
  for name in ["set", "fibonacci", "keccak"] do
    LeanVmSecurityTests.FastWitness.fixture name

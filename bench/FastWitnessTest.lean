/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.FastWitness

/-! Native regression entry point for approved packed byte-array accessors. -/

@[expose] public section

/-- Run packed-memory failure cases and every pinned witness fixture as compiled code. -/
def main : IO Unit := do
  let good ← IO.ofExcept (LeanVmSecurityTests.FastWitness.regressions.mapError (fun e => s!"{repr e}"))
  unless good do throw (IO.userError "native witness regression failed")
  for name in ["set", "fibonacci", "keccak"] do
    LeanVmSecurityTests.FastWitness.fixture name

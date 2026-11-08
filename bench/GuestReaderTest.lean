/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.GuestReader

/-! Compiled regression driver for bounded reader encodings and DA publication. -/

@[expose] public section

/-- Run the small reader checks included in `lake test`. -/
def main : IO Unit := do
  LeanVmSecurityTests.GuestReader.rejectedEncodings
  LeanVmSecurityTests.GuestReader.inheritedDa
  IO.println "guest reader encodings and DA boundary passed"

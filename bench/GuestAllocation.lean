/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.GuestAllocation

@[expose] public section

/-- Check the pinned guest's unused-pointer execution against the concrete reader. -/
def main : IO Unit := LeanVmSecurityTests.GuestAllocation.run

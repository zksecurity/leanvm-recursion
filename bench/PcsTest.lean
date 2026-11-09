/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.PcsTransport
public import LeanVmSecurityTests.DecoderExact
public import LeanVmSecurityTests.Pcs

/-! Native PCS regression entry point. -/

@[expose] public section

/-- Check honest PCS acceptance and every physical packed ring-switch fixture. -/
def main : IO Unit := do
  LeanVmSecurityTests.ProverPcs.check
  LeanVmSecurityTests.PcsTransport.check
  LeanVmSecurityTests.DecoderExact.run
  LeanVmSecurityTests.Pcs.checkPacked

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurityTests.ProverBus

/-! Native exact bus/table transcript regressions. -/
@[expose] public section

/-- Run the fixed small fixtures, or an explicitly named generated workload. -/
def main (args : List String) : IO Unit := do
  LeanVmSecurityTests.ProverBus.negativeRegressions
  LeanVmSecurityTests.ProverBus.identityRunRegressions
  LeanVmSecurityTests.ProverBus.greedyGroupingRegressions
  LeanVmSecurityTests.ProverBus.packedColumnRegressions
  for name in (if args.isEmpty then ["set", "fibonacci"] else args) do
    if name != "fibonacci-50000" then LeanVmSecurityTests.ProverBus.gkrFixture name
    LeanVmSecurityTests.ProverBus.fullFixture name

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurityTests.ProverStages

/-! Production prover assembly conformance. -/
@[expose] public section

/-- Build each proof prefix from native execution, sharing its commitment and transcript. -/
def main : IO Unit := do
  for name in ["set", "fibonacci"] do LeanVmSecurityTests.ProverStages.check name

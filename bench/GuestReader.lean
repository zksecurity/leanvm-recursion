/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurityTests.AggregationReader
@[expose] public section

/-- Run the complete real-memory guest-reader differential; mismatches exit nonzero. -/
def main : IO Unit := LeanVmSecurity.AggregationReaderBench.run

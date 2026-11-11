/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Execution
meta import LeanVmSecurity.Recursion.Guest.Execution

/-! Reader serialization retains the exact logical memory and excludes rows dropped by imageOf. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestExecution
open LeanVmSecurity.Field LeanVmSecurity.Recursion.GuestReader

/-- Two complete logical cells fix all six serialized polynomial-basis limbs. -/
def rows : Array (Vector K 3) := #[#v[1, 2, 3], #v[4, 5, 6]]

#guard memoryBytes rows == LeanVmSecurity.Commit.leafBytes [1, 2, 3, 4, 5, 6]
#guard memoryBytes (rows.push #v[7, 8, 9]) == memoryBytes rows
#guard memoryBytes (rows.push #v[7, 8, 9]) !=
  LeanVmSecurity.Commit.leafBytes [1, 2, 3, 4, 5, 6, 7, 8, 9]
#guard memoryBytes #[] == LeanVmSecurity.Commit.leafBytes [0, 0, 0]

end LeanVmSecurityTests.GuestExecution

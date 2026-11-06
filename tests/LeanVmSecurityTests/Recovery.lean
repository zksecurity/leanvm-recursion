/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Recovery
public import LeanVmSecurity.Semantics.AddressLookup
meta import LeanVmSecurity.Arithmetization.Recovery
meta import LeanVmSecurity.Semantics.AddressLookup

/-! First-hit walk recovery preserves occurrence identities and ignores disconnected cycles. -/

@[expose] public section
namespace LeanVmSecurityTests.Recovery
open LeanVmSecurity.Arithmetization LeanVmSecurity.Semantics LeanVmSecurity.Field

#guard recoverWalk (fun edge : Nat × Nat => edge.1) (·.2) 2 3
  [(3, 3), (0, 1), (1, 2)] 0 = some [(0, 1), (1, 2)]
#guard recoverWalk (fun edge : Nat × Nat => edge.1) (·.2) 2 1
  [(0, 1), (1, 2)] 0 = none
#guard recoverWalk (fun edge : Nat × Nat => edge.1) (·.2) 2 3
  [(0, 1), (3, 2)] 0 = none
#guard recoverWalk (fun edge : Nat × Nat => edge.1) (·.2) 2 2
  [(2, 3), (3, 2)] 2 = some []

/-- Two edges can have identical register endpoints while retaining different occurrence IDs. -/
def endpoints (edge : Fin 3) : Nat × Nat :=
  if edge.val < 2 then (0, 1) else (1, 2)

#guard recoverWalk (fun edge => (endpoints edge).1) (fun edge => (endpoints edge).2)
  2 3 [0, 1, 2] 0 = some [0, 2]

#guard (addressTable 4)[addressKey (gpow 15)]? = some ⟨15, by decide⟩
#guard (addressTable 4)[addressKey (gpow 16)]? = none
#guard (addressTable 4)[addressKey 0]? = none

end LeanVmSecurityTests.Recovery

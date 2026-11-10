/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PowerSearch
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PowerSearch
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

/-! Binary power certificates must bind every executed squaring and the exact requested exponent. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestPowerSearch
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The pinned 641st-power lowering squares shared temporaries and multiplies the two odd powers. -/
def code : List Instr := [(2, 2, 7), (7, 7, 8), (8, 2, 9), (9, 9, 10), (10, 10, 11),
  (11, 11, 12), (12, 12, 13), (13, 13, 14), (14, 14, 15), (15, 15, 16), (16, 2, 17)].map
    (fun (a, b, c) => .mulNative (gpow a) (gpow b) (gpow c))

/-- Every candidate remains subject to the independent defined-equality checker. -/
def checked (instructions : List Instr) (exponent : Nat) : Bool :=
  let premises := instructions.filterMap instructionEquation
  let index := Derive.searchIndex premises (Derive.defined premises)
  match PowerSearch.power index (.local (gpow 2)) exponent with
  | none => false
  | some (term, proof) => term == .local (gpow 17) &&
      checkTermEq premises (.pow (.local (gpow 2)) exponent) (.local (gpow 17)) proof

#guard checked code 641
#guard !(checked code.tail 641)
#guard !(checked code 640)
#guard !(checked code (2 ^ 32))

end LeanVmSecurityTests.GuestPowerSearch

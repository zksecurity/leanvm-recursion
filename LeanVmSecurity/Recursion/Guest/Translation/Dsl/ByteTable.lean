/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Constraints

/-! Source byte decoding retains all initialized bit values at their exact exponent-addressed cells. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ByteTable
open LeanVmSecurity.Field

/-- Every possible checked byte selector names the exact bit value initialized by main. -/
def equations (pointer : Term) : List Equation :=
  (List.range 256).map fun value =>
    ⟨.load pointer (gpow value), .constant (ofK (K.ofBits value))⟩

end LeanVmSecurity.Recursion.Translation.Dsl.ByteTable

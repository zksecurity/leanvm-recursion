/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Constraints

/-! Rank-key contracts retain every initialized literal at its exact physical lookup address. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.RankTable
open LeanVmSecurity.Field

/-- The initialized squaring segment retains every exact generator power selected by a bounded dimension. -/
def squares (pointer : Term) : List Equation :=
  (List.range 34).map fun exponent =>
    ⟨.load pointer (gpow exponent), .constant (ofK (gpow (2 ^ exponent)))⟩

/-- Every bus-group selector retains its initialized side at the exact shared table offset. -/
def sides (pointer : Term) : List Equation :=
  (List.range 24).map fun group =>
    ⟨.load pointer (gpow (212 + group)), .constant (ofK (K.ofBits (if group < 9 then 0 else if group < 18 then 1 else 2)))⟩

/-- The pinned source's squaring and rank-key segments retain their exact initialized generator powers. -/
def equations (pointer : Term) : List Equation :=
  squares pointer ++ ((List.range 34).map fun exponent =>
    ⟨.load pointer (gpow (178 + exponent)), .constant (ofK (gpow (252 * exponent)))⟩) ++ sides pointer

end LeanVmSecurity.Recursion.Translation.Dsl.RankTable

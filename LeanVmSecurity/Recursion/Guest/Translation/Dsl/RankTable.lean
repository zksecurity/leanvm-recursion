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

/-- Every hexadecimal digit share retains the exact exponent written by its original constructor position. -/
def shares (pointer : Term) : List Equation :=
  (List.range 9).flatMap fun j => (List.range 16).map fun digit =>
    ⟨.load pointer (gpow (34 + 16 * j + digit)), .constant (ofK (gpow (digit * 16 ^ j)))⟩

/-- The pinned source's squaring and rank-key segments retain their exact initialized generator powers. -/
def equations (pointer : Term) : List Equation :=
  squares pointer ++ ((List.range 34).map fun exponent =>
    ⟨.load pointer (gpow (178 + exponent)), .constant (ofK (gpow (252 * exponent)))⟩) ++ sides pointer ++ shares pointer

/-- Each bounded position and digit selects its identical physical share equation. -/
theorem shares_mem (pointer : Term) (j digit : Nat) (position : j < 9) (bounded : digit < 16) :
    (⟨.load pointer (gpow (34 + 16 * j + digit)),
      .constant (ofK (gpow (digit * 16 ^ j)))⟩ : Equation) ∈ shares pointer := by
  exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr position,
    List.mem_map.mpr ⟨digit, List.mem_range.mpr bounded, rfl⟩⟩

/-- Full shared-table contracts include every original digit equation after the other table segments. -/
theorem share_mem (pointer : Term) (j digit : Nat) (position : j < 9) (bounded : digit < 16) :
    (⟨.load pointer (gpow (34 + 16 * j + digit)),
      .constant (ofK (gpow (digit * 16 ^ j)))⟩ : Equation) ∈ equations pointer :=
  List.mem_append_right _ (shares_mem pointer j digit position bounded)

end LeanVmSecurity.Recursion.Translation.Dsl.RankTable

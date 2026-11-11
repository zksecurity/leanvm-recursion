/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.OpeningSize
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Opening-size arithmetic excludes generator-wrap explanations of an undersized opening. -/

open LeanVmSecurity.Field LeanVmSecurity.Recursion.GuestReader

/-- An opening below the required total cannot pass the bounded quotient reconstruction. -/
example (log difference : Nat) (logBound : log < 34) (differenceBound : difference < 2 ^ 36)
    (checked : ofK (gpow (2 ^ log)) / ofK (gpow (2 ^ log + 1)) = ofK (gpow difference)) : False := by
  have powerBound : 2 ^ log ≤ (2 : Nat) ^ 33 := Nat.pow_le_pow_right (by decide) (by omega)
  have upper := OpeningSize.upper_of_quotient (2 ^ log + 1) log difference
    (by omega) logBound differenceBound checked
  omega

/-- The largest supported opening bounds every column by its actual positive total contribution. -/
example (column total : Nat) (contribution : 2 ^ column ≤ total) (upper : total ≤ 2 ^ 28) : column < 29 := by
  exact OpeningSize.column_bound column total 28 contribution upper (by decide)

open Lean Elab Command in
run_cmd do
  for (name, _) in (← getEnv).constants.toList do
    if (name.toString.splitOn "GuestReader.OpeningSize").length > 1 then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"

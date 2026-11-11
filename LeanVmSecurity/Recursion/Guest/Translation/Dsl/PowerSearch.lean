/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DerivationIndex

/-! Binary power search retains checked compiler temporaries between repeated squarings. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.PowerSearch
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Replace a computed product with an actual instruction alias while retaining its finite equality proof. -/
def instructionAlias (index : DerivationIndex) (normal : SearchEdge) : Option SearchEdge := do
  guard index.aliases
  let choose := fun (edges : List SearchEdge) => edges.findSome? fun (term, proof) => match term with
    | .local _ => some (term, EqualityProof.trans normal.2 proof)
    | _ => none
  (choose (index.equations.getD normal.1 [])).orElse fun _ => choose (index.paths.getD normal.1 [])

/-- Construct a binary power derivation without duplicating the expanded arithmetic history of compiler temporaries. -/
def binary (index : DerivationIndex) (base : Term) (defined : EqualityProof) :
    Nat → Nat → Option SearchEdge
  | 0, _ => none
  | fuel + 1, exponent => do
    if exponent = 0 then return (.constant 1, .powZero defined)
    if exponent = 1 then return (base, .powOne defined)
    let half ← binary index base defined fuel (exponent / 2)
    let squared ← instructionAlias index (.mul half.1 half.1,
      .trans (.powEven defined (exponent / 2)) (.square half.2))
    if exponent % 2 = 0 then return squared
    instructionAlias index (.mul squared.1 base,
      .trans (.powOdd defined (exponent / 2)) (.mul squared.2 defined))

/-- Source exponents fit in 32 bits, so a fixed finite binary search suffices for every encoded field power. -/
def power (index : DerivationIndex) (base : Term) (exponent : Nat) : Option SearchEdge := do
  guard (exponent < 2 ^ 32)
  binary index base (← index.reflexive base) 33 exponent

end LeanVmSecurity.Recursion.Translation.Dsl.PowerSearch

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Constraints
public import Std.Data.HashMap.Basic

/-! Untrusted search indices retain original premise order and carry explicit equality derivations. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Hash symbolic expressions through their exact field limbs and constructor tags. -/
def Term.searchHash : Term → UInt64
  | .constant value => mixHash 1 (mixHash (hash (value.limb 0).toBitVec.toNat)
      (mixHash (hash (value.limb 1).toBitVec.toNat) (hash (value.limb 2).toBitVec.toNat)))
  | .local offset => mixHash 2 (hash offset.toBitVec.toNat)
  | .frame offset => mixHash 3 (hash offset.toBitVec.toNat)
  | .pow base exponent => mixHash 4 (mixHash base.searchHash (hash exponent))
  | .load pointer offset => mixHash 5 (mixHash pointer.searchHash (hash offset.toBitVec.toNat))
  | .add left right => mixHash 6 (mixHash left.searchHash right.searchHash)
  | .mul left right => mixHash 7 (mixHash left.searchHash right.searchHash)

/-- Search hashes affect candidate lookup only; all emitted proofs are independently checked. -/
instance : Hashable Term := ⟨Term.searchHash⟩

/-- An indexed equality edge retains its target and finite derivation from the original term. -/
abbrev SearchEdge := Term × EqualityProof

/-- Equation and definedness indices accelerate synthesis without supplying semantic premises. -/
structure DerivationIndex where
  /-- Directed rewrite edges retain original premise order within every source bucket. -/
  equations : Std.HashMap Term (List SearchEdge)
  /-- Undirected premise edges preserve equality-path reachability through saved-parent reads. -/
  paths : Std.HashMap Term (List SearchEdge)
  /-- Actual indirect reads retain their original first-occurrence search order. -/
  reads : List SearchEdge
  /-- The first original definedness certificate is retained for each symbolic operand. -/
  defined : Std.HashMap Term EqualityProof

/-- Append a checked-premise edge while retaining the deterministic search order. -/
def DerivationIndex.insert (index : DerivationIndex) (source target : Term) (proof : EqualityProof) : DerivationIndex :=
  { index with equations := index.equations.alter source fun edges => some (edges.getD [] ++ [(target, proof)]) }

/-- Read the first definition certificate for an operand without scanning unrelated instruction facts. -/
def DerivationIndex.reflexive (index : DerivationIndex) : Term → Option EqualityProof
  | .constant value => some (.constant value)
  | .frame offset => some (.frame offset)
  | .add left right => return .add (← index.reflexive left) (← index.reflexive right)
  | .mul left right => return .mul (← index.reflexive left) (← index.reflexive right)
  | .pow base exponent => return .pow (← index.reflexive base) exponent
  | term => index.defined[term]?

/-- Select the first unvisited indexed rewrite exactly as the ordered premise scan does. -/
def DerivationIndex.rewrite (index : DerivationIndex) (visited : List Term) (term : Term) : Option SearchEdge :=
  (index.equations.getD term []).find? fun (target, _) => target != term && !visited.contains target

end LeanVmSecurity.Recursion.Translation.Dsl

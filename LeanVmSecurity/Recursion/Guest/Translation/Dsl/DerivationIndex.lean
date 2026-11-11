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

/-- An indexed equality edge retains its target and finite derivation from the original term. -/
abbrev SearchEdge := Term × EqualityProof

/-- A root lookup retains its original premise and a checked normalization of the exact value operand. -/
structure RootEdge where
  /-- The original finite-root equation's position. -/
  premise : Nat
  /-- The exact strict natural exponent bound. -/
  bound : Nat
  /-- The original value in the finite-root equation. -/
  value : Term
  /-- Equality from the original value to its lookup key. -/
  normalization : EqualityProof

/-- Congruence edges refer to an ordered ledger of independently checkable lexical equalities. -/
structure CongruenceIndex where
  /-- Forest edges retain their exact representative and lexical derivation. -/
  parents : Std.HashMap Term SearchEdge
  /-- Original defined operands keep their exact premise evidence. -/
  defined : Std.HashMap Term EqualityProof
  /-- Entry `i` defines lexical key `i + 1` using only earlier ledger entries. -/
  bindings : Array EqualityProof

/-- Equation and definedness indices accelerate synthesis without supplying semantic premises. -/
structure DerivationIndex where
  /-- Candidate checks share the exact ordered original premises without repeated list conversion. -/
  premiseArray : Array Equation
  /-- The next lexical equality key is distinct from every active normalization scope. -/
  nextReference : Nat
  /-- Finite selector refinements enable lookup of literal values through equivalent read addresses. -/
  refinedReads : Bool
  /-- Scalar normalization retains instruction temporaries; address normalization expands complete pointer products. -/
  aliases : Bool
  /-- Directed rewrite edges retain original premise order within every source bucket. -/
  equations : Std.HashMap Term (List SearchEdge)
  /-- Undirected premise edges preserve equality-path reachability through saved-parent reads. -/
  paths : Std.HashMap Term (List SearchEdge)
  /-- Connected components reject unreachable path queries before traversing unrelated aliases. -/
  pathClasses : Thunk (Std.HashMap Term Nat)
  /-- Original-edge components remain separate from added arithmetic identity edges. -/
  originalPathClasses : Thunk (Std.HashMap Term Nat)
  /-- Original premise paths remain available independently of derived arithmetic identity edges. -/
  originalPaths : Std.HashMap Term (List SearchEdge)
  /-- Original multiplication factors retain their exact other operand, result and equation proof. -/
  multiplications : Std.HashMap Term (List (Term × Term × EqualityProof))
  /-- Actual indirect reads retain their original first-occurrence search order. -/
  reads : List SearchEdge
  /-- The first original definedness certificate is retained for each symbolic operand. -/
  defined : Std.HashMap Term EqualityProof
  /-- Lexical normalization operands form a small overlay over the shared original premise index. -/
  scopedDefined : Std.HashMap Term EqualityProof
  /-- Shared deferred congruence construction retains independently checked edges and definedness evidence. -/
  congruence : Thunk CongruenceIndex
  /-- Finite root operands are normalized once per exact premise index and retain their independent certificates. -/
  rootValues : Thunk (Std.HashMap Term (List RootEdge))
  /-- Shared exact address products retain each original read and its normalization derivation. -/
  readAddresses : Thunk (Std.HashMap Term (List (Term × EqualityProof × EqualityProof)))

/-- Exact literal consequences precede symbolic aliases while every edge retains its checked premise. -/
def DerivationIndex.insert (index : DerivationIndex) (source target : Term) (proof : EqualityProof) : DerivationIndex :=
  { index with equations := index.equations.alter source fun edges => some (
    match target with
    | .constant _ => (target, proof) :: edges.getD []
    | _ => edges.getD [] ++ [(target, proof)]) }

/-- Read the first definition certificate for an operand without scanning unrelated instruction facts. -/
def DerivationIndex.reflexive (index : DerivationIndex) (term : Term) : Option EqualityProof :=
  index.scopedDefined[term]?.orElse fun _ =>
  index.defined[term]?.orElse fun _ =>
  match term with
  | .constant value => some (.constant value)
  | .frame offset => some (.frame offset)
  | .add left right => return .add (← index.reflexive left) (← index.reflexive right)
  | .mul left right => if left == right then return .square (← index.reflexive left)
    else return .mul (← index.reflexive left) (← index.reflexive right)
  | .pow base exponent => return .pow (← index.reflexive base) exponent
  | .limb value i => return .limb (← index.reflexive value) i
  | .roots value start count => return .roots (← index.reflexive value) start count
  | term => index.defined[term]?

/-- Select the first unvisited indexed rewrite exactly as the ordered premise scan does. -/
def DerivationIndex.rewrite (index : DerivationIndex) (visited : List Term) (term : Term) : Option SearchEdge :=
  (index.equations.getD term []).find? fun (target, _) => target != term && !visited.contains target

end LeanVmSecurity.Recursion.Translation.Dsl

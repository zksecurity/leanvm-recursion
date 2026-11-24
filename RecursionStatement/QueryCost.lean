/-
  RecursionStatement.QueryCost

  A query cost bounded on every path of a computation together with a cost of its result.
-/

module

public import Statement.RandomPermutation

/-!
# Queries and a cost of the result, together on every path

`QueryCostThenAtMost oa cost final Q`: whatever the oracles answer, the costs of the queries `oa`
asks and `final a` of the result `a` it returns add up to at most `Q`. It is leanVM's
`Common.QueryCostAtMost` (a query `t` costing `cost t`) with a last charge at the result. An
adversary whose queries and the evaluations of checking its output are at most `Q` on every run is
one with `final` the evaluations of checking an output: a bound on each run's sum, not two bounds
over all runs.
-/

namespace Recursion

open OracleComp OracleSpec

@[expose] public section

/-- **`oa`'s queries and `final` of its result are together at most `Q` on every path**: whatever
the oracles answer, the costs of the queries `oa` asks, a query `t` costing `cost t`, and
`final a` of the result `a` it returns add up to at most `Q`. -/
def QueryCostThenAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (oa : OracleComp spec α)
    (cost : ι → ℕ) (final : α → ℕ) (Q : ℕ) : Prop :=
  PFunctor.FreeM.rec (P := spec.toPFunctor) (motive := fun _ ↦ ℕ → Prop)
    (fun a b ↦ final a ≤ b)
    (fun t _ ih b ↦ cost t ≤ b ∧ ∀ u, ih u (b - cost t))
    oa Q

end
end Recursion

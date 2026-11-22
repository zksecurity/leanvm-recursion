/-
  Recursion.Salted.Reduction

  Lists of a tree's distinct nodes, and runs within a budget.
-/

module

public import Recursion.Salted.WriterRun
public import Recursion.Salted.Records
public import RecursionStatement.Cost
public import Recursion.Tree
public import LeanVM.Cost.EvaluationsExtractor

/-!
# Distinct nodes and runs within a budget

* `length_eq_of_distinctNodes`: two lists of a tree's distinct nodes have one length.
* `runsBody_of_outputWithinBudget`, `outputWithinBudget_of_runsBody`: a program's output within a
  budget is a run of its function `0` at a price within the budget.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics
open scoped ENNReal

@[expose] public section

/- The enumeration of `Digest` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest

/-! ## Distinct nodes -/

/-- **Two lists of a tree's distinct nodes have one length.** -/
theorem length_eq_of_distinctNodes {tree l l' : List TreeNode} (h : DistinctNodes tree l)
    (h' : DistinctNodes tree l') : l.length = l'.length :=
  ((List.perm_ext_iff_of_nodup h.1 h'.1).mpr fun n ↦ (h.2 n).trans (h'.2 n).symm).length_eq

/-! ## Runs within a budget -/

theorem runsBody_of_outputWithinBudget {P : MachineProgram} {budget : ℕ} {x v : MachineValue}
    (h : P.outputWithinBudget budget x = some v) :
    ∃ c, RunsBody P 0 [x] v c ∧ c ≤ budget := by
  unfold MachineProgram.outputWithinBudget at h
  simp only [bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨v', c, hrun, h⟩ := h
  by_cases hc : c ≤ budget
  · simp only [hc, guard, ite_true, pure, Option.some.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact ⟨c, ⟨_, hrun⟩, hc⟩
  · simp [hc, guard] at h

theorem outputWithinBudget_of_runsBody {P : MachineProgram} {budget c : ℕ} {x v : MachineValue}
    (h : RunsBody P 0 [x] v c) (hc : c ≤ budget) : P.outputWithinBudget budget x = some v := by
  obtain ⟨n, h⟩ := h
  have := evalBody_le (show c + 1 ≤ budget + 1 by omega) ((eval_fuel P).2.2 _ _ _ _ _ h)
  simp [MachineProgram.outputWithinBudget, runMachineProgram, this, hc, guard]

end
end Recursion.Salted

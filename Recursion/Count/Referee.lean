/-
  Recursion.Count.Referee

  The counted referee computes the witness-CI referee within its budget.
-/

module

public import RecursionStatement.RefereeCost
public import Recursion.Count.Listed
public import Recursion.Count.Doom.CertCost
public import Recursion.Games

/-!
# The referee's running time, proved

* `nodeEscapeCounted_val`, `nodeEscapeCounted_steps`: at a node, the counted escape game computes
  `escapeGame` (`escapeGame_val`) within `nodeRefereeBudget`: every prefix of the listed history
  is good (`historyC_good`), so leanVM's doom there is within `doomBound` (`leanVmDoom_le`), and
  the checker within `checkerBudget` at it (`escapeCheck_steps_le`).
* **`witnessCIRefereeRunningTime_of`**: `WitnessCIRefereeRunningTime`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node Recursion.Counted Recursion.Steps
open LeanVM.Cost

@[expose] public section

theorem doomConstC_le (prog : LeanIsaProgram) (N Lw : ℕ) :
    (N + 1) * doomK N + doomConstC prog N Lw ≤ doomBound prog N Lw := by
  unfold doomConstC restConst keccakConst candP doomBound whirWeightPrice
  omega

theorem nodeEscapeCounted_val (L : List Bytes) (n : TreeNode) :
    (nodeEscapeCounted L n).val = escapeGame Guest.guestProgram (nodeInput n.statement)
      keccakAnswers keccakPermAnswers L n.proof := by
  unfold nodeEscapeCounted
  rw [bind_val, priced_val]
  exact escapeGame_val Guest.guestProgram (nodeInput n.statement) L n.proof

theorem nodeEscapeCounted_steps (L : List Bytes) (n : TreeNode) :
    (nodeEscapeCounted L n).steps ≤ nodeRefereeBudget L n := by
  have h := escapeCheck_steps_le Guest.guestProgram (nodeInput n.statement)
    (Steps.leanVmDoom Guest.guestProgram (nodeInput n.statement)) L n.proof
    (doomBound Guest.guestProgram (Steps.eventsBound n.proof)
      (Steps.bytesSize (Steps.keysOf Guest.guestProgram L))) fun m ↦
    (leanVmDoom_le Guest.guestProgram (nodeInput n.statement)
      (historyC_good Guest.guestProgram (nodeInput n.statement) L n.proof m)).trans
      (doomConstC_le _ _ _)
  unfold nodeEscapeCounted nodeRefereeBudget
  rw [bind_steps, priced_steps, priced_val]
  exact Nat.add_le_add_left h _

/-- **The referee's running time**: the counted referee computes `witnessCIReferee` at leanVM's
compiled guest decoder, within `refereeBudget`. -/
theorem witnessCIRefereeRunningTime_of : WitnessCIRefereeRunningTime := by
  intro d o
  refine ⟨?_, ?_⟩
  · unfold witnessCIRefereeCounted witnessCIReferee
    rw [bind_val, priced_val, bind_val, any_val]
    simp only [nodeEscapeCounted_val]
  · unfold witnessCIRefereeCounted refereeBudget
    rw [bind_steps, priced_steps, priced_val, bind_steps, tick_steps]
    have h := any_steps_le_sum (nodeEscapeCounted o.list) (o.tree Cost.compiledGuestWitnessDecoder
        d)
    have hs : ((o.tree Cost.compiledGuestWitnessDecoder d).map fun n ↦
        (nodeEscapeCounted o.list n).steps + 1).sum ≤
        ((o.tree Cost.compiledGuestWitnessDecoder d).map fun n ↦
          nodeRefereeBudget o.list n + 1).sum :=
      List.sum_le_sum fun n _ ↦ Nat.add_le_add_right (nodeEscapeCounted_steps o.list n) 1
    have h3 := le_trans h (Nat.add_le_add_right hs 1)
    generalize (Counted.any (o.tree Cost.compiledGuestWitnessDecoder d)
      (nodeEscapeCounted o.list)).steps = x at *
    generalize ((o.tree Cost.compiledGuestWitnessDecoder d).map fun n ↦
      nodeRefereeBudget o.list n + 1).sum = y at *
    omega

end
end Recursion

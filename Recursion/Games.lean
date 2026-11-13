/-
  Recursion.Games

  The witness-CI referee decides the witness-CI game on a list without a collision.
-/

module

public import RecursionStatement.Games
public import Recursion.Doom

/-!
# The referee of the witness-CI game

At every node the escape game decides the escape over complete words with no collision among the
listed inputs (`escapeGameDecides`); the collision is the same at every node, so the referee, which
asks it at every node of the computed tree, decides the game on a list without a collision.
-/

namespace Recursion

open LeanVM LeanVM.Node

@[expose] public section

/-- **The referee decides the witness-CI game** on a list without a collision. -/
theorem witnessCIReferee_iff (D : Cost.MachineProgram) (d : ℕ) (o : TreeOutput) :
    witnessCIReferee D d o = true ↔ ¬ ListCollision o.list ∧ BreaksWitnessCI D d o := by
  simp only [witnessCIReferee, List.any_eq_true, escapeGameDecides, BreaksWitnessCI, EscapeAt,
    ListCollision]
  constructor
  · rintro ⟨n, hn, hc, he⟩
    exact ⟨hc, n, hn, he⟩
  · rintro ⟨hc, n, hn, he⟩
    exact ⟨n, hn, hc, he⟩

end
end Recursion

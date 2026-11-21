/-
  Recursion.Check

  No collision among the listed inputs makes the answers the list explains injective.
-/

module

public import Recursion.Core
public import RecursionStatement.Events
public import LeanVM.Protocol.Extraction.Merkle

/-!
# Injective listed answers

`answersInj_of_not_collision`: without a collision among the listed inputs, the answers the list
explains (`listedTable`) are injective.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-- No collision among the listed inputs makes the answers the list explains injective. -/
theorem answersInj_of_not_collision {prog : LeanIsaProgram} {hash : Bytes → Option Digest}
    {L : List Bytes} (h : ¬ Collision prog hash L) : AnswersInj (listedTable prog hash L) := by
  intro x y v hx hy
  by_contra hne
  obtain ⟨hxL, hx⟩ := listedAnswers_eq_some.mp hx
  obtain ⟨hyL, hy⟩ := listedAnswers_eq_some.mp hy
  exact h ⟨x, hxL, y, hyL, hne, v, hx, hy⟩

end
end Recursion

/-
  Recursion.Core

  Two facts about the inputs of an accepted opening: the IV input's length, and the collision
  given by answers of the list that are not injective.
-/

module

public import RecursionStatement.Events
public import Statement.LeanVm
public import Recursion.Escape
public import Recursion.ListExtraction
public import Recursion.Total

/-!
# The inputs of an accepted opening

* `ivInput_length_mod`: the IV input has `9 + 8n` bytes, so it is no leaf (`8w` bytes) and no node
  (`64` bytes).
* `collision_of_not_answersInj`: answers the list explains (`listedTable`) that are not injective
  are a collision among the listed inputs.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-- The IV input has `9 + 8n` bytes. -/
theorem ivInput_length_mod (prog : LeanIsaProgram) : (ivInput prog).length % 8 = 1 := by
  have h9 : versionTag.length = 9 := by
    simp [versionTag]
    decide +kernel
  rw [ivInput, List.length_append, h9, Extraction.MerkleProofs.length_flatMap_kBytes]
  omega

/-- Answers the list explains that are not injective are a collision among the listed inputs. -/
theorem collision_of_not_answersInj {prog : LeanIsaProgram} {hash : Bytes → Option Digest}
    {L : List Bytes} (h : ¬ AnswersInj (listedTable prog hash L)) : Collision prog hash L := by
  simp only [AnswersInj, not_forall] at h
  obtain ⟨x, y, v, hx, hy, hne⟩ := h
  obtain ⟨hxL, hx⟩ := listedAnswers_eq_some.mp hx
  obtain ⟨hyL, hy⟩ := listedAnswers_eq_some.mp hy
  exact ⟨x, hxL, y, hyL, hne, v, hx, hy⟩

/-- Injective answers the list explains are no collision among the listed inputs. -/
theorem not_collision_of_answersInj {prog : LeanIsaProgram} {hash : Bytes → Option Digest}
    {L : List Bytes} (h : AnswersInj (listedTable prog hash L)) : ¬ Collision prog hash L := by
  rintro ⟨x, hxL, y, hyL, hne, v, hx, hy⟩
  exact hne (h x y v (listedAnswers_eq_some.mpr ⟨hxL, hx⟩) (listedAnswers_eq_some.mpr ⟨hyL, hy⟩))

end
end Recursion

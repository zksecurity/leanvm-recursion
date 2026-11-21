/-
  Recursion.ListExtraction

  The answers of a table at a list of inputs.
-/

module

public import RecursionStatement.Events
public import LeanVM.Protocol.Extraction.Sound

/-!
# Answers at a list

`listedAnswers H keys` answers as `H` at the inputs of `keys` and nowhere else:
`listedAnswers_eq_some` says when it answers, `listedAnswers_le` that it agrees with `H`, and
`keysCover_listedAnswers` that its answered inputs are in `keys`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Listed answers -/

theorem listedAnswers_eq_some {H : Bytes → Option Digest} {keys : List Bytes} {x : Bytes}
    {d : Digest} : listedAnswers H keys x = some d ↔ x ∈ keys ∧ H x = some d := by
  unfold listedAnswers
  split <;> simp_all

/-- The listed answers are answers. -/
theorem listedAnswers_le {H : Bytes → Option Digest} {keys : List Bytes} :
    ∀ x v, listedAnswers H keys x = some v → H x = some v :=
  fun _ _ h ↦ (listedAnswers_eq_some.mp h).2

/-- The list covers the listed answers. -/
theorem keysCover_listedAnswers (H : Bytes → Option Digest) (keys : List Bytes) :
    Extraction.MerkleProofs.KeysCover (listedAnswers H keys) keys :=
  fun _ _ h ↦ (listedAnswers_eq_some.mp h).1

/-! ## Extraction from a list -/

variable {prog : LeanIsaProgram} {input : PublicInput}

end
end Recursion

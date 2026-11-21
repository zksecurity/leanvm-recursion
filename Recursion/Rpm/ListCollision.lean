/-
  Recursion.Rpm.ListCollision

  The inputs of a list of evaluations are those it answers.
-/

import Recursion.Rpm.Logged
import Recursion.Rpm.Bridge

/-!
# The inputs of a list of evaluations

`mem_inputs_iff`: an input is among a list of evaluations' inputs exactly when the list answers it
(`lookupEvaluation`).
-/

namespace Recursion.Rpm

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Rpm Recursion.Rom
open OracleComp OracleSpec
open scoped ENNReal

theorem mem_inputs_iff (P : List (Bytes × Digest)) (x : Bytes) :
    x ∈ P.map (·.1) ↔ lookupEvaluation P x ≠ none := by
  simp only [lookupEvaluation, ne_eq, Option.map_eq_none_iff, List.find?_eq_none, not_forall,
    decide_eq_true_eq, not_not, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩

end Recursion.Rpm

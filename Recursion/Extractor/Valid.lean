/-
  Recursion.Extractor.Valid

  Whatever the erasure-decoding extractor returns is a valid execution.
-/

module

public import RecursionStatement.Extractor
public import LeanVM.Protocol.Extraction.Run

/-!
# The extractor's output is valid

`extractE` ends with leanVM's `candidateExecutionIn` of a stack at the announced layout, and
leanVM proves that whatever that returns is a valid execution for the public input
(`candidateExecutionIn_valid`). So `extractE_valid` needs nothing about the proof, the list or the
hash.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **Whatever the erasure-decoding extractor returns is a valid execution** for the public
input. -/
theorem extractE_valid {prog : LeanIsaProgram} {input : PublicInput}
    {hash : Bytes → Option Digest} {pre : Digest → ℕ → Option Bytes}
    {perm : KeccakState → Option KeccakState} {π : Proof} {t : Execution prog}
    (h : extractE (seededLeanVm prog input) hash pre perm π = some t) : ValidExecution prog input t := by
  simp only [extractE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, ht⟩ := h
  rw [Option.filter_eq_some_iff] at ht
  exact Halting.candidateExecutionIn_valid ht.1

end
end Recursion

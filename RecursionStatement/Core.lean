/-
  RecursionStatement.Core

  The single-proof core at the deployed Keccak: acceptance without extraction from the
  adversary's list is one of four named events.
-/

module

public import RecursionStatement.Events
public import Statement.LeanVm

/-!
# The single-proof core

An adversary outputs a program, a public input, a proof and the list `L` of the Keccak-256
inputs it computed. **`SingleProofCore`**: if leanVM's verifier, with the deployed Keccak-f[1600],
accepts, and leanVM's extractor `Extraction.extract`, reading Keccak-256's answers at the listed
inputs and the list, returns no valid execution, then one of the events of
`RecursionStatement.Events` happened at the deployed Keccak: an unlisted input on the accepted
run, a collision among the listed inputs, an escape from doom over an incomplete word, or an
escape from doom over complete words.

Proved: `Recursion.singleProofCore_holds` (`Recursion/Core.lean`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **The single-proof core at the deployed Keccak.** -/
def SingleProofCore : Prop :=
  ∀ (prog : LeanIsaProgram) (input : PublicInput) (π : Proof) (L : List Bytes),
    Id.run (LeanVM.leanVmVerifier keccakF1600 prog input π) = true →
    (¬ ∃ t, Extraction.extract prog input (bytecodeWords prog) (listedAnswers keccakAnswers L) L π =
      some t ∧ ValidExecution prog input t) →
    Unlisted prog input keccakAnswers keccakPermAnswers L π ∨
      Collision prog keccakAnswers L ∨
      IncompleteEscape prog input keccakAnswers keccakPermAnswers L π ∨
      CompleteEscape prog input keccakAnswers keccakPermAnswers L π

end
end Recursion

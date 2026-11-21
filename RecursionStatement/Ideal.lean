/-
  RecursionStatement.Ideal

  Logs of oracle calls in leanVM's random-permutation model, and the list a transcript's Keccak-256
  evaluations give.
-/

module

public import RecursionStatement.Generic
public import RecursionStatement.Games
public import LeanVM.Protocol.EndToEnd.Sound.Statements
public import LeanVM.Protocol.Errors

/-!
# Logged oracle calls

In leanVM's random-permutation model a computation queries Keccak-256 and Keccak-f[1600] as
oracles (`KeccakCalls`). `withLog` runs a computation and records its calls with their answers
(`logImpl`). `transcriptInputs` is the list leanVM's extractor reads off an adversary's transcript,
the inputs of its Keccak-256 evaluations, and `coreViewHash` the hash answers an experiment saw:
its own, then the adversary's table.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Node LeanVM.Guest.Batch
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## Logs -/

/-- A call and its answer, as an entry of a log. -/
def toEntry : (t : KeccakCalls.Domain) → KeccakCalls.Range t → Entry
  | .inl x, u => .inl (x, u)
  | .inr s, u => .inr (s, u)

/-- Answer a call by the oracle and record it. -/
def logImpl : QueryImpl KeccakCalls (StateT Log (OracleComp KeccakCalls)) := fun t ↦
  StateT.mk fun ℓ ↦ (fun u ↦ (u, ℓ ++ [toEntry t u])) <$> liftM (KeccakCalls.query t)

/-- **The computation with the answers it was given.** -/
def withLog {β : Type} (X : OracleComp KeccakCalls β) : OracleComp KeccakCalls (β × Log) :=
  (simulateQ logImpl X).run []

/-- The inputs of a transcript's Keccak-256 evaluations, the list leanVM's extractor reads. -/
def transcriptInputs (T : PermutationTranscript) : List Bytes :=
  (keccakEvaluationsOfTranscript T).map (·.1)

/-- The hash answers the experiment saw: its own, then the adversary's table. -/
def coreViewHash (ℓV : Log) (t : Bytes → Option Digest) : Bytes → Option Digest :=
  fun x ↦ (lookH ℓV x).or (t x)

end
end Recursion

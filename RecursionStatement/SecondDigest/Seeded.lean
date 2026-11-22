/-
  RecursionStatement.SecondDigest.Seeded

  The verifier with a second public digest as a seeded verifier: its program, its seeding, its
  part up to the stacked opening's batching challenge, the doom of its certificate, and the valid
  executions for a public input of two digests.
-/

module

public import RecursionStatement.Events
public import LeanVM.SecondDigest.Certificate
public import LeanVM.SecondDigest.Assemble

/-!
# The verifier with a second public digest, seeded

`seededSecondDigest prog input` is the seeded verifier (`SeededVerifier`) of a proof about the
leanISA program `prog` for the public input `input` of two digests: the verifier program with a
second public digest (`programOf₂`), its seeding (`seedOf₂`), the public-input phase for two
digests (`publicInputPhase₂`), the doom of its certificate `leanVmCert₂`, and the executions that
are leanVM's valid executions for the first digest and hold the second in memory words `2` and `3`
(`ValidExecution₂`), with `holdsSecondDigest` its test that an execution holds the second digest.
The public input of the executions an extractor runs is the first digest.

Every event of the single-proof core (`RecursionStatement/Events.lean`,
`RecursionStatement/BadChallenges.lean`, `RecursionStatement/Erasure.lean`) and the erasure-decoding
extractor (`extractE`) are stated for any seeded verifier, so for this one as for leanVM's
(`seededLeanVm`).
-/

namespace Recursion.SecondDigest

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- **The test that the execution holds the second digest**: the memory has at least four words,
word `2` is the second digest's word `0` and word `3` its word `1`. -/
def holdsSecondDigest {program : LeanIsaProgram} (second : PublicInput)
    (execution : Execution program) : Bool :=
  if h : 4 ≤ 2 ^ execution.logMemorySize then
    decide (execution.memory ⟨2, by omega⟩ = second.word0) &&
      decide (execution.memory ⟨3, by omega⟩ = second.word1)
  else false

/-- **The verifier with a second public digest** for the public input `input` of two digests:
its program and seeding, the public-input phase for two digests, the doom of its certificate
`leanVmCert₂`, the valid executions for the two digests, and the test that an execution holds the
second digest. -/
abbrev seededSecondDigest (prog : LeanIsaProgram) (input : PublicInput₂) : SeededVerifier where
  prog := prog
  publicInput := input.first
  program := programOf₂ prog input
  seed := seedOf₂ prog input
  publicPhase layout :=
    publicInputPhase₂ layout (publicInputDigest input.first) (publicInputDigest input.second)
  doom := (leanVmCert₂ prog input).D
  valid := ValidExecution₂ prog input
  holds := holdsSecondDigest input.second

end
end Recursion.SecondDigest

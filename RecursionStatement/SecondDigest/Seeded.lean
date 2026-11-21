/-
  RecursionStatement.SecondDigest.Seeded

  The verifier with a second public digest as a seeded verifier: its program, its seeding, its
  part up to the stacked opening's batching challenge, the doom of its certificate, and the valid
  executions for a public input of two digests.
-/

module

public import RecursionStatement.Events
public import RecursionStatement.SecondDigest.Certificate
public import LeanVmSecondDigest.Assemble

/-!
# The verifier with a second public digest, seeded

`seededSecondDigest prog input` is the seeded verifier (`SeededVerifier`) of a proof about the
leanISA program `prog` for the public input `input` of two digests: the verifier program with a
second public digest (`programOf₂`), its seeding (`seedOf₂`), the verifier up to the stacked
opening's batching challenge with the public-input phase for two digests (`openingFront` at
`publicInputPhase₂`), the doom of its certificate `leanVmCert₂`, and the executions that are
leanVM's valid executions for the first digest and hold the second in memory words `2` and `3`
(`ValidExecution₂`). The public input of the executions an extractor runs is the first digest.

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

/-- **The verifier with a second public digest** for the public input `input` of two digests:
its program and seeding, its front with the public-input phase for two digests, the doom of its
certificate `leanVmCert₂`, and the valid executions for the two digests. -/
abbrev seededSecondDigest (prog : LeanIsaProgram) (input : PublicInput₂) : SeededVerifier where
  prog := prog
  publicInput := input.first
  program := programOf₂ prog input
  seed := seedOf₂ prog input
  front := openingFront (bytecodeWords prog)
    (publicInputPhase₂ · (publicInputDigest input.first) (publicInputDigest input.second))
  doom := (leanVmCert₂ prog input).D
  valid := ValidExecution₂ prog input

end
end Recursion.SecondDigest

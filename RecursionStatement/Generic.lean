/-
  RecursionStatement.Generic

  The batching's bad event and the statement-digest collision, generic in the hash's and the
  permutation's answers, as the events of the core already are.
-/

module

public import RecursionStatement.Tree
public import LeanVM.Guest.Batch.Rom

/-!
# The tree's events, generic in the answers

The events of the core (`Unlisted`, `Collision`, `IncompleteQueryEscape`, `WitnessEscape`) take the
hash's and the permutation's answers as parameters. The tree's two other events are stated at the
deployed Keccak, through leanVM's definitions: `BatchBadAt` through `Guest.Batch.BatchBad`, whose
challenges come from Keccak-f[1600], and `DigestCollisionAt` through `HasCollision`, of Keccak-256.
Here each is one definition generic in the answers; `Recursion/Generic.lean` proves that at
`keccakAnswers` and `keccakPermAnswers` it is the tree's event.

* `BatchBadWith hash perm bytecode cs h`: the batching transcript run with the answers (the seed
  `perm (hash label ‖ 0)`, the children's cells absorbed, the challenge `λ` squeezed, the rounds'
  challenges) reaches its challenges, and `λ`'s powers are bad for the gaps (`LambdaBad`) or a round
  of the sumcheck is bad (`BadRoundWith`), as in leanVM's `BatchBad`.
* `HasCollisionWith hash pairs`: two different inputs of a pair with one answer.
* `BoundedBatchFalse hash perm M bytecode π`: leanVM's bounded batching program, from its seeding,
  accepts `π` with the answers while its stream begins with fewer than `M` children of the
  bytecode's shapes one of whose claims is false: the event of leanVM's `batch_rom` and
  `BatchingSound`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest.Batch
open LeanVM.Protocol.Compile.Rom

@[expose] public section

/-! ## The batching transcript with answers -/

section Batching

variable (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)

/-- Absorb scalars sent by the prover, in order. -/
def obsAllWith (sp : Sponge) (xs : List E) : Option Sponge :=
  xs.foldlM (fun sp x ↦ Compile.absorb (m := Option) perm sp x dsObserve) sp

/-- One round of the batching sumcheck: absorb the round's two values, squeeze the challenge, fold
the claim. -/
def roundStepWith (st : E × Sponge) (g : E × E) : Option (E × Sponge) := do
  let sp ← obsAllWith perm st.2 [g.1, g.2]
  let r ← Compile.squeeze (m := Option) perm sp
  pure (sumcheckRoundPolynomial st.1 g r.1, r.2)

/-- The rounds from `claim` at `sp`: the challenges, the final claim, the sponge after them. -/
def roundsWith : List (E × E) → E → Sponge → Option ((List E × E) × Sponge)
  | [], claim, sp => some (([], claim), sp)
  | round :: rest, claim, sp => do
    let st ← roundStepWith perm (claim, sp) round
    let res ← roundsWith rest st.1 st.2
    pure ((challengeOf st.2.state :: res.1.1, res.1.2), res.2)

/-- The claim and the sponge before round `j`. -/
def roundStateWith (rounds : List (E × E)) (claim : E) (sp : Sponge) : ℕ → Option (E × Sponge)
  | 0 => some (claim, sp)
  | j + 1 => (roundStateWith rounds claim sp j).bind fun st ↦
      roundStepWith perm st (rounds.getD j (0, 0))

/-- **A bad round with the answers**: round `j`'s polynomial differs from the cube sum along its
coordinate somewhere, and agrees with it at the round's challenge. -/
def BadRoundWith (n : ℕ) (f : List E → E) (rounds : List (E × E)) (claim : E) (sp : Sponge)
    (j : ℕ) : Prop :=
  ∃ st res, roundStateWith perm rounds claim sp j = some st ∧
    roundsWith perm rounds claim sp = some res ∧
    (∃ x, sumcheckRoundPolynomial st.1 (rounds.getD j (0, 0)) x -
        cubeSum n f (res.1.1.take j ++ [x]) ≠ 0) ∧
    sumcheckRoundPolynomial st.1 (rounds.getD j (0, 0)) (res.1.1.getD j 0) -
      cubeSum n f (res.1.1.take j ++ [res.1.1.getD j 0]) = 0

/-- The batching's sponge after its absorptions, from the seed `perm (hash label ‖ 0)`. -/
def batchSpongeWith (cs : List ChildClaims) : Option Sponge := do
  let d ← hash batchingLabel
  let s ← perm (seedInput d (Vector.replicate 4 0))
  obsAllWith perm ⟨s, []⟩ (cellsBeforeChallenge cs)

/-- The lambdas, the powers of the one squeeze, and the sponge after it. -/
def lambdasWith (cs : List ChildClaims) : Option (List (E × E) × Sponge) := do
  let sp ← batchSpongeWith hash perm cs
  let r ← Compile.squeeze (m := Option) perm sp
  pure (lambdaPowers r.1 cs.length, r.2)

/-- **A bad batching challenge with the answers**: the lambdas are bad for the gaps, or a round of
the sumcheck is bad (leanVM's `BatchBad`, with the answers for Keccak-256 and Keccak-f[1600]). -/
def BatchBadWith (bytecode : List K) (cs : List ChildClaims) (h : BatchingHints) : Prop :=
  ∃ lambdas sp, lambdasWith hash perm cs = some (lambdas, sp) ∧
    (LambdaBad (gapsB bytecode cs) (flat2 lambdas) ∨
      ∃ j < h.sumcheckMessages.length, BadRoundWith perm h.sumcheckMessages.length
        (bytecodePoly bytecode cs lambdas) h.sumcheckMessages (batchedClaim cs lambdas) sp j)

end Batching

/-! ## Collisions with the answers -/

/-- **A collision with the answers** among `pairs`: a pair of different inputs with one answer. -/
def HasCollisionWith (hash : Bytes → Option Digest) (pairs : List (Bytes × Bytes)) : Prop :=
  ∃ p ∈ pairs, p.1 ≠ p.2 ∧ ∃ d, hash p.1 = some d ∧ hash p.2 = some d

/-! ## The bounded batching's event with the answers -/

/-- **The bounded batching accepts a false child claim, with the answers**: leanVM's bounded
batching program accepts the proof from its seeding, and the proof's stream begins with fewer than
`M` children of the bytecode's shapes one of whose claims is false. -/
def BoundedBatchFalse (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (M : ℕ) (bytecode : List K) (π : Proof) : Prop :=
  Rom.verify hash perm batchSeedOf (boundedBatchingProgram M bytecode) π = some true ∧
    SomeChildClaimFalse bytecode M π

/-! ## The tree's events with the answers -/

/-- **A bad batching challenge at a node, with the answers.** -/
def BatchBadAtWith (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (n : TreeNode) : Prop :=
  ∃ decoding, n.decoding = some decoding ∧
    BatchBadWith hash perm guestBytecode (childClaimsOf guestSeed decoding.witness)
      decoding.witness.batchingHints

/-- **A statement-digest collision at a node, with the answers.** -/
def DigestCollisionAtWith (hash : Bytes → Option Digest) (n : TreeNode) : Prop :=
  ∃ decoding, n.decoding = some decoding ∧
    HasCollisionWith hash (collisionCandidates decoding.seed decoding.statement guestSeed n.statement)

end
end Recursion

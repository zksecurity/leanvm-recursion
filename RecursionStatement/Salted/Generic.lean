/-
  RecursionStatement.Salted.Generic

  The local games of the salted leanVM with the answers of Keccak-256 and Keccak-f[1600] as
  parameters.
-/

module

public import RecursionStatement.Salted.Games
public import RecursionStatement.Generic

/-!
# The local games with answers

The games of `RecursionStatement/Salted/Games.lean` are stated at the deployed Keccak-256 and
Keccak-f[1600]. Here they take the hash's answers `H : Bytes → Option Digest` and the
permutation's answers `F : KeccakState → Option KeccakState` as parameters: every digest and every
permutation output a game reads is an answer, and a game is won only where the answers it reads are
given. Each definition follows its game line by line:

* the seed of a salt (`seedWith`), the keyed hash (`keyedHashWith`), the answers under a seed
  (`keyedAnswersWith`: the seed at the guest's IV input, the keyed hash elsewhere), a statement's
  preimage and digest under a seed (`statementPreimageWith`, `statementDigestWith`), the
  membership challenge (`membershipChallengeWith`: the seed call, one squeeze) and the batching's
  seed call (`batchingSeedWith`), both with the Keccak-256 digests of their labels as constants,
  and the children's claims under a seed (`childClaimsWith`);
* **collision** (`WinsCollisionWith`): among the salt's string and the strings the records name,
  two different strings with one answer, or a string whose answer is the zero digest;
* **seed link** (`WinsSeedLinkWith`): a record whose two statements have the bytecode's shape, whose
  other seed is not the seed, and whose two statements' digests, each under its seed, are one
  answer;
* **batching** (`WinsBatchingWith`): a record of at most `16` children of the bytecode's shape and
  hints of `log₂ |bytecode|` rounds, whose batching transcript from the batching's seed call has a
  bad challenge (`BatchBadFromWith`, with leanVM's `LambdaBad` and the repository's
  `BadRoundWith`);
* **membership** (`WinsMembershipWith`): a record whose matrix opens the claim derived from its
  root (`OpensUnderWith`, the commitment computed with the keyed answers) and has a row that is not
  a codeword;
* **a proof's challenge groups** (`WinsProofWith`): the answers under the seed answer every listed
  input, the list with the IV input has no collision under them, and for some statement whose digest
  under the seed is answered, the verifier with the answers the list explains and the permutation's
  answers accepts the proof, and `BadGroup` or `QueryPassComplete` holds at those answers.

**At the deployed Keccak** (`SaltedGamesWithAnswersAtKeccak`): with Keccak-256's and
Keccak-f[1600]'s answers (`keccakAnswers`, `keccakPermAnswers`), each of the five games with
answers is the game of `RecursionStatement/Salted/Games.lean`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest.Batch

@[expose] public section

variable (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)

/-! ## The salted functions with answers -/

/-- **The seed of a salt** for the guest `G`, with the answers: the answer at the salt's `32` bytes
followed by the guest's IV input. -/
def seedWith (G : SaltedGuest) (salt : Salt) : Option Digest :=
  H (digestBytes salt ++ ivInput G.program)

/-- **The keyed hash** under `seed`, with the answers: the answer at the keyed input. -/
def keyedHashWith (seed : Digest) (x : Bytes) : Option Digest := H (keyedInput seed x)

/-- **The answers under `seed`** for the guest `G`, with the answers: the seed at the guest's IV
input, the keyed hash elsewhere. -/
def keyedAnswersWith (G : SaltedGuest) (seed : Digest) (x : Bytes) : Option Digest :=
  if x = ivInput G.program then some seed else keyedHashWith H seed x

/-- **A statement's preimage under `seed`**, with the answers: the keyed answers at its two claim
lists, then the preimage built from them. -/
def statementPreimageWith (seed : Digest) (s : NodeStatement) : Option Bytes := do
  let xmssDigest ← keyedHashWith H seed (claimListPreimage xmssPublicKeyBytes s.claims.xmss)
  let sphincsDigest ←
    keyedHashWith H seed (claimListPreimage Sphincs.PublicKey.toBytes s.claims.sphincs)
  pure (statementPreimageFrom seed xmssDigest sphincsDigest s)

/-- **A statement's digest under `seed`**, with the answers: the answer at its preimage. -/
def statementDigestWith (seed : Digest) (s : NodeStatement) : Option Digest :=
  (statementPreimageWith H seed s).bind H

/-- **The membership challenge** of `root` under `seed`, with the answers: the permutation's answer
at the membership seed input, with the Keccak-256 digest of leanDA's membership label as a constant,
then one squeeze. -/
def membershipChallengeWith (seed root : Digest) : Option E := do
  let state ← F (membershipSeedInput (keccak256 LeanDa.membershipLabel) seed root)
  let r ← Compile.squeeze (m := Option) F ⟨state, []⟩
  pure r.1

/-- **The batching's seed call** under `seed`, with the answers: the permutation's answer at the
seed's four words and those of the Keccak-256 digest of leanVM's batching label, a constant. -/
def batchingSeedWith (seed : Digest) : Option KeccakState :=
  F (seedInput seed (keccak256 batchingLabel))

/-- **What a node batches of its children under `seed`**, with the answers: each child's statement
digest under `seed`, its proof's claim and its statement's deferred claim. -/
def childClaimsWith (seed : Digest) (children : List Child) : Option (List ChildClaims) :=
  children.mapM fun child ↦ do
    let digest ← statementDigestWith H seed child.statement
    pure ⟨digest, child.freshClaim, child.statement.deferredClaim⟩

/-! ## Collision and seed link -/

/-- **The strings a collision record names** under `seed`, with the answers. -/
def CollisionRecord.stringsWith (seed : Digest) : CollisionRecord → Option (List Bytes)
  | .payloads inputs => some (inputs.map (keyedInput seed))
  | .statement s => do
    let preimage ← statementPreimageWith H seed s
    pure [preimage, keyedInput seed (claimListPreimage xmssPublicKeyBytes s.claims.xmss),
      keyedInput seed (claimListPreimage Sphincs.PublicKey.toBytes s.claims.sphincs)]
  | .daClaim claim => some [keyedInput seed (daClaimPreimage claim)]
  | .derivedDaClaim root => do
    let z ← membershipChallengeWith F seed root
    pure [keyedInput seed (daClaimPreimage ⟨root, z⟩)]

/-- **The collision game is won with the answers** for a salt: among the salt's string and the
strings the records name under the seed, two different strings have one answer, or one has the zero
digest as its answer. -/
def WinsCollisionWith (G : SaltedGuest) (salt : Salt) (records : List CollisionRecord) : Prop :=
  ∃ seed, seedWith H G salt = some seed ∧
    ∃ named, records.mapM (·.stringsWith H F seed) = some named ∧
      let strings := (digestBytes salt ++ ivInput G.program) :: named.flatten
      (∃ x ∈ strings, ∃ y ∈ strings, x ≠ y ∧ ∃ d, H x = some d ∧ H y = some d) ∨
        ∃ x ∈ strings, H x = some zeroDigest

/-- **The seed-link game is won with the answers** for a salt: some record's two statements have the
bytecode's shape, its other seed is not the seed, and its two statements' digests, each under its
seed, are one answer. -/
def WinsSeedLinkWith (G : SaltedGuest) (salt : Salt) (records : List SeedLinkRecord) : Prop :=
  ∃ seed, seedWith H G salt = some seed ∧ ∃ r ∈ records,
    r.statement.deferredClaim.HasBytecodeShape G.bytecode ∧
    r.otherStatement.deferredClaim.HasBytecodeShape G.bytecode ∧ r.otherSeed ≠ seed ∧
    ∃ d, statementDigestWith H seed r.statement = some d ∧
      statementDigestWith H r.otherSeed r.otherStatement = some d

/-! ## Batching -/

/-- **The lambdas and the sponge after them**, from the batching's seed state, with the answers:
the children's cells absorbed, one squeeze, its challenge's powers. -/
def lambdasFromWith (seedState : KeccakState) (cs : List ChildClaims) :
    Option (List (E × E) × Sponge) := do
  let sp ← obsAllWith F ⟨seedState, []⟩ (cellsBeforeChallenge cs)
  let r ← Compile.squeeze (m := Option) F sp
  pure (lambdaPowers r.1 cs.length, r.2)

/-- **A bad batching challenge from a seed state, with the answers**: the lambdas are bad for the
gaps, or a round of the sumcheck is bad. -/
def BatchBadFromWith (seedState : KeccakState) (bytecode : List K) (cs : List ChildClaims)
    (h : BatchingHints) : Prop :=
  ∃ lambdas sp, lambdasFromWith F seedState cs = some (lambdas, sp) ∧
    (LambdaBad (gapsB bytecode cs) (flat2 lambdas) ∨
      ∃ j < h.sumcheckMessages.length, BadRoundWith F h.sumcheckMessages.length
        (bytecodePoly bytecode cs lambdas) h.sumcheckMessages (batchedClaim cs lambdas) sp j)

/-- **The batching game is won with the answers** for a salt: some record has at most `16`
children, each of the bytecode's shape under the seed, hints of `log₂ |bytecode|` rounds, and a bad
batching challenge in the transcript started at the batching's seed call under the seed. -/
def WinsBatchingWith (G : SaltedGuest) (salt : Salt) (records : List BatchingRecord) : Prop :=
  ∃ seed, seedWith H G salt = some seed ∧ ∃ r ∈ records, ∃ cs,
    childClaimsWith H seed r.children = some cs ∧ r.children.length ≤ 16 ∧
      (∀ c ∈ cs, ChildHasBytecodeShape G.bytecode c) ∧
      r.hints.sumcheckMessages.length = Nat.log2 G.bytecode.length ∧
      ∃ state, batchingSeedWith F seed = some state ∧
        BatchBadFromWith F state G.bytecode cs r.hints

/-! ## Membership -/

/-- **A matrix opens `⟨root, z⟩` under `seed`, with the answers**: `1` to `1024` rows of `2^15`
symbols, whose root computed with the keyed answers is `root`, each orthogonal to the dual codeword
of `z`. -/
def OpensUnderWith (seed root : Digest) (z : E) (matrix : Da.MatrixWitness) : Prop :=
  let rows := matrix.rows
  1 ≤ rows.length ∧ rows.length ≤ LeanDa.maxRows ∧ (∀ row ∈ rows, row.length = 2 ^ LeanDa.logM) ∧
    LeanDa.commitCellsMWithHash (m := Option) (fun x ↦ Digest.toBytes <$> keyedHashWith H seed x)
        (LeanDa.cellsOfRows rows) = some root.toBytes ∧
    ∀ row ∈ rows, LeanDa.innerProduct (LeanDa.dualCodewordAt z) (fun b ↦ row.getD b 0) = 0

/-- **The membership game is won with the answers** for a salt: some record's matrix opens the
claim derived from its root under the seed, and a row is not a codeword. -/
def WinsMembershipWith (G : SaltedGuest) (salt : Salt) (records : List MatrixRecord) : Prop :=
  ∃ seed, seedWith H G salt = some seed ∧ ∃ r ∈ records, ∃ z,
    membershipChallengeWith F seed r.root = some z ∧ OpensUnderWith H seed r.root z r.matrix ∧
      ¬ RowsAreCodewords r.matrix

/-! ## A proof's challenge groups -/

/-- **The proof game is won with the answers** for a salt: the answers under the seed answer every
listed input, the list with the IV input has no collision under them, and for some statement whose
digest under the seed is answered, the verifier with the answers the list explains accepts the proof
for that digest, and on the history read through the list a group without an opening has challenges
bad on its boundary, or an unsupported member or residual passes the query group of a level whose
committed word the list holds completely. -/
def WinsProofWith (G : SaltedGuest) (salt : Salt) (records : ProofRecords) : Prop :=
  ∃ seed, seedWith H G salt = some seed ∧
    let answers := keyedAnswersWith H G seed
    (∀ x ∈ records.list, answers x ≠ none) ∧ ¬ Collision G.program answers records.list ∧
    ∃ r ∈ records.proofs, ∃ digest, statementDigestWith H seed r.1 = some digest ∧
      let input := PublicInput.ofDigest digest
      Accepted (seededLeanVm G.program input) (listedTable G.program answers records.list) F r.2 ∧
        (BadGroup (seededLeanVm G.program input) answers F records.list r.2 ∨
          QueryPassComplete (seededLeanVm G.program input) answers F records.list r.2)

/-! ## At the deployed Keccak -/

/-- **The games with answers at the deployed Keccak are the games**: for every salted guest, salt
and records, each of the five games with Keccak-256's and Keccak-f[1600]'s answers is won exactly
when the game is. -/
def SaltedGamesWithAnswersAtKeccak : Prop :=
  ∀ (G : SaltedGuest) (salt : Salt) (r : Records),
    (WinsCollisionWith keccakAnswers keccakPermAnswers G salt r.collisions ↔
        WinsCollision G salt r.collisions) ∧
      (WinsSeedLinkWith keccakAnswers G salt r.seedLinks ↔ WinsSeedLink G salt r.seedLinks) ∧
      (WinsBatchingWith keccakAnswers keccakPermAnswers G salt r.batchings ↔
        WinsBatching G salt r.batchings) ∧
      (WinsMembershipWith keccakAnswers keccakPermAnswers G salt r.matrices ↔
        WinsMembership G salt r.matrices) ∧
      (WinsProofWith keccakAnswers keccakPermAnswers G salt r.proofs ↔ WinsProof G salt r.proofs)

end
end Recursion.Salted

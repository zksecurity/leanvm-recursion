/-
  RecursionStatement.Salted.Games

  The five local games of the salted leanVM, as predicates on a player's records, and the
  evaluations of Keccak-f[1600] that checking the records takes.
-/

module

public import RecursionStatement.Salted.Tree
public import RecursionStatement.Aggregation

/-!
# The local games

A player of a local game receives a salt and its seed and outputs records (`Records`). The
challenger checks them. A game has no tree, no extractor and no recursion in it: each is a
predicate on the records, the salt and the guest program. A record names the strings the challenger
hashes; the challenger computes the strings from it.

* **Collision** (`WinsCollision`): the strings of the collision records (`CollisionRecord.strings`:
  listed inputs keyed under the seed, a statement's preimage under the seed with its two keyed claim
  lists, a DA claim's keyed preimage, the keyed preimage of the claim the outer verifier derives
  from a DA root), with the salt's string (the salt, then the guest's IV input). Won when two
  different strings have one Keccak-256 digest, or one has the zero digest. Every string but the
  salt's starts with the seed.
* **Seed link** (`WinsSeedLink`): records of a statement, another seed and another statement. Won
  when the two statements have the bytecode's shape, the other seed is not the seed and the two
  statements' digests, each under its seed, are equal: a Keccak-256 collision between a string that
  starts with the seed and one that does not, the two of one length.
* **A proof's challenge groups** (`WinsProof`): a list and pairs of a statement and a proof. Won
  when the list with the IV input has no collision under the answers under the seed
  (`keyedAnswers`), and for some pair the verifier with those answers restricted to the list
  (`listedTable`) accepts the proof for the statement's digest under the seed, and on the history
  read through the list a group without an opening has challenges bad on its boundary (`BadGroup`)
  or an unsupported member or residual passes the query group of a level whose committed word the
  list holds completely (`QueryPassComplete`). These are the events of the statement about one proof
  for the erasure-decoding extractor (`ErasureCore`) that are charged to Keccak; the same query
  event over an incomplete word is a break of awareness (`BreaksAwarenessAt`).
* **Batching** (`WinsBatching`): records of at most `16` children, each of the bytecode's shape
  under the seed, and batching hints of `log₂ |bytecode|` sumcheck rounds. Won when a batching
  challenge is bad (`BatchBadFrom`, leanVM's `BatchBad`) in the batching transcript started at the
  batching's seed call under the seed. The round count is fixed because a round's bad challenges
  depend on the number of rounds.
* **Membership** (`WinsMembership`): records of a DA root and a matrix. Won when the matrix opens
  the claim the outer verifier derives from the root under the seed, and a row is not a codeword.

**The evaluations of checking the records** (`Records.evaluations`) count the Keccak-f[1600] calls
of the challenger's checks: a Keccak-256 call by the blocks of `136` bytes of its input
(`keccakBlocks`, the `240` zero bytes and the key of a keyed hash included), the digests of leanVM's
batching label and of leanDA's membership label where a check uses them, every sponge call as one,
and the hash of the seed twice. A verifier run on a proof is counted as leanVM's bound of `12674`
calls, and the blocks of every keyed leaf and three for every keyed Merkle node of the proof's
openings. `RecursionStatement/Salted/Checks.lean` writes the checks as computations with the calls
to Keccak-256 and Keccak-f[1600] as oracle calls (`Records.check`) and states that they make at most
this many evaluations of Keccak-f[1600] (`RecordsCheckWithinEvaluations`).

The records' parse (`Cost.decodeValue`) reads each structure as a constructor of tag `0` with its
fields in order, and a collision record as a constructor of tag `0` to `3`, one per kind.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node

@[expose] public section

/-! ## The records -/

/-- **A collision record**: what names strings for the collision game. -/
inductive CollisionRecord where
  /-- Listed inputs, each keyed under the seed. -/
  | payloads (inputs : List Bytes)
  /-- A statement: its preimage under the seed and its two claim lists, keyed. -/
  | statement (statement : NodeStatement)
  /-- A DA claim: its preimage, keyed. -/
  | daClaim (claim : DaClaim)
  /-- A DA root: the preimage of the claim the outer verifier derives from it, keyed. -/
  | derivedDaClaim (root : Digest)

/-- **A record of the seed-link game**: a statement, another seed and another statement. -/
structure SeedLinkRecord where
  /-- The statement, whose digest is taken under the seed. -/
  statement : NodeStatement
  /-- The other seed. -/
  otherSeed : Digest
  /-- The other statement, whose digest is taken under the other seed. -/
  otherStatement : NodeStatement

/-- **The records of the proof game**: a list of hash inputs, and pairs of a statement and a
proof. -/
structure ProofRecords where
  /-- The hash inputs. -/
  list : List Bytes
  /-- The statements and their proofs. -/
  proofs : List (NodeStatement × Proof)

/-- **A record of the batching game**: children and batching hints. -/
structure BatchingRecord where
  /-- The children. -/
  children : List Child
  /-- The batching hints. -/
  hints : BatchingHints

/-- **A record of the membership game**: a DA root and a matrix. -/
structure MatrixRecord where
  /-- The DA root. -/
  root : Digest
  /-- The matrix. -/
  matrix : Da.MatrixWitness

/-- **A player's records**, one part for each local game. -/
structure Records where
  /-- For the collision game. -/
  collisions : List CollisionRecord
  /-- For the seed-link game. -/
  seedLinks : List SeedLinkRecord
  /-- For the proof game. -/
  proofs : ProofRecords
  /-- For the batching game. -/
  batchings : List BatchingRecord
  /-- For the membership game. -/
  matrices : List MatrixRecord

/-! ## The games -/

variable (G : SaltedGuest)

/-- **The strings a collision record names** under `seed`. -/
def CollisionRecord.strings (seed : Digest) : CollisionRecord → List Bytes
  | .payloads inputs => inputs.map (keyedInput seed)
  | .statement s =>
    [saltedStatementPreimage seed s,
      keyedInput seed (claimListPreimage xmssPublicKeyBytes s.claims.xmss),
      keyedInput seed (claimListPreimage Sphincs.PublicKey.toBytes s.claims.sphincs)]
  | .daClaim claim => [keyedInput seed (daClaimPreimage claim)]
  | .derivedDaClaim root => [keyedInput seed (daClaimPreimage (Salted.derivedDaClaim seed root))]

/-- **The collision game is won** for a salt: among the salt's string and the strings the records
name under the salt's seed, two different strings have one Keccak-256 digest, or one has the zero
digest. -/
def WinsCollision (salt : Salt) (records : List CollisionRecord) : Prop :=
  let seed := seedOfSalt G.program salt
  let strings := (digestBytes salt ++ ivInput G.program) :: records.flatMap (·.strings seed)
  (∃ x ∈ strings, ∃ y ∈ strings, x ≠ y ∧ keccak256 x = keccak256 y) ∨
    ∃ x ∈ strings, keccak256 x = zeroDigest

/-- **The seed-link game is won** for a salt: some record's two statements have the bytecode's
shape, its other seed is not the salt's seed, and its statement's digest under the salt's seed is its
other statement's digest under the other seed. -/
def WinsSeedLink (salt : Salt) (records : List SeedLinkRecord) : Prop :=
  let seed := seedOfSalt G.program salt
  ∃ r ∈ records, r.statement.deferredClaim.HasBytecodeShape G.bytecode ∧
    r.otherStatement.deferredClaim.HasBytecodeShape G.bytecode ∧ r.otherSeed ≠ seed ∧
    saltedStatementDigest seed r.statement = saltedStatementDigest r.otherSeed r.otherStatement

/-- **The proof game is won** for a salt: with the answers under the salt's seed, the list with the
IV input has no collision, and for some statement and proof the verifier with the answers the list
explains accepts the proof for the statement's digest under the seed, and on the history read
through the list a group without an opening has challenges bad on its boundary, or an unsupported
member or residual passes the query group of a level whose committed word the list holds
completely. -/
def WinsProof (salt : Salt) (records : ProofRecords) : Prop :=
  let seed := seedOfSalt G.program salt
  let answers := keyedAnswers G.program seed
  ¬ Collision G.program answers records.list ∧
    ∃ r ∈ records.proofs,
      let input := nodeInputAt seed r.1
      Accepted (seededLeanVm G.program input) (listedTable G.program answers records.list) keccakPermAnswers r.2 ∧
        (BadGroup (seededLeanVm G.program input) answers keccakPermAnswers records.list r.2 ∨
          QueryPassComplete (seededLeanVm G.program input) answers keccakPermAnswers records.list r.2)

/-- **A bad batching challenge from a seed state**: leanVM's `BatchBad` with the batching transcript
started at `seedState`: the children's cells absorbed, one squeeze for the lambdas, and the
sumcheck's rounds; the lambdas are bad for the gaps, or a round is bad. -/
def BatchBadFrom (seedState : KeccakState) (bytecode : List K) (cs : List ChildClaims)
    (h : BatchingHints) : Prop :=
  let sponge := Guest.Batch.obsAll ⟨seedState, []⟩ (Guest.Batch.cellsBeforeChallenge cs)
  let lambdas := (Guest.Batch.sqL cs.length sponge).1
  let afterLambdas := (Guest.Batch.sqL cs.length sponge).2
  let rounds := h.sumcheckMessages
  let bytecodePoly := Guest.Batch.bytecodePoly bytecode cs lambdas
  Guest.Batch.LambdaBad (Guest.Batch.gapsB bytecode cs) (Guest.Batch.flat2 lambdas) ∨
    ∃ j < rounds.length, Guest.Batch.BadRound rounds.length bytecodePoly rounds
      (Guest.Batch.batchedClaim cs lambdas) afterLambdas j

/-- **The batching game is won** for a salt: some record has at most `16` children, each of the
bytecode's shape under the salt's seed, hints of `log₂ |bytecode|` sumcheck rounds, and a bad
batching challenge in the transcript started at the batching's seed call under the seed. -/
def WinsBatching (salt : Salt) (records : List BatchingRecord) : Prop :=
  let seed := seedOfSalt G.program salt
  ∃ r ∈ records,
    let children := saltedChildClaims seed r.children
    r.children.length ≤ 16 ∧ (∀ c ∈ children, Guest.Batch.ChildHasBytecodeShape G.bytecode c) ∧
      r.hints.sumcheckMessages.length = Nat.log2 G.bytecode.length ∧
      BatchBadFrom (batchingSeed seed) G.bytecode children r.hints

/-- **The membership game is won** for a salt: some record's matrix opens the claim the outer
verifier derives from its root under the salt's seed, and a row is not a codeword. -/
def WinsMembership (salt : Salt) (records : List MatrixRecord) : Prop :=
  let seed := seedOfSalt G.program salt
  ∃ r ∈ records, OpensUnder seed r.root (membershipChallenge seed r.root) r.matrix ∧
    ¬ RowsAreCodewords r.matrix

/-! ## The evaluations of checking the records -/

/-- **Keccak-f[1600] calls of Keccak-256 on `n` bytes**: `⌊n/136⌋ + 1`. -/
def keccakBlocks (n : ℕ) : ℕ := n / 136 + 1

/-- **The evaluations of a statement's digest**: the preimage (`128` bytes and `24` a padded
deferred cell) and the two keyed claim lists (`272` bytes and `64` a claim). -/
def statementEvaluations (s : NodeStatement) : ℕ :=
  keccakBlocks (128 + 24 * (paddedDeferredClaimCells s.deferredClaim).length) +
    keccakBlocks (272 + 64 * s.claims.xmss.length) +
    keccakBlocks (272 + 64 * s.claims.sphincs.length)

/-- **The evaluations of a verifier run on a proof** under the keyed hash: leanVM's bound of `12674`
calls, and for every opening of the proof the blocks of its keyed leaf (`272` bytes and `8` a word)
and three for each keyed node (`336` bytes). -/
def proofEvaluations (π : Proof) : ℕ :=
  12674 + (π.openings.flatten.map fun o ↦ keccakBlocks (272 + 8 * o.leaf.length) +
    3 * o.path.length).sum

/-- **The evaluations of the membership challenge**: the blocks of leanDA's membership label, the seed
call and the squeeze. -/
def challengeEvaluations : ℕ := keccakBlocks LeanDa.membershipLabel.length + 2

/-- **The evaluations of checking a collision record**: the blocks of its strings, and the membership
challenge of a derived claim. -/
def CollisionRecord.evaluations (r : CollisionRecord) : ℕ :=
  let challenge := match r with | .derivedDaClaim _ => challengeEvaluations | _ => 0
  ((r.strings zeroDigest).map fun x ↦ keccakBlocks x.length).sum + challenge

/-- **The evaluations of checking a batching record**: the children's statement digests, the blocks
of leanVM's batching label, the seed call, one call a cell absorbed, one for the lambdas, and two a
round. -/
def BatchingRecord.evaluations (r : BatchingRecord) : ℕ :=
  let cells := (Guest.Batch.cellsBeforeChallenge (saltedChildClaims zeroDigest r.children)).length
  (r.children.map fun c ↦ statementEvaluations c.statement).sum + keccakBlocks batchingLabel.length +
    2 + cells + 2 * r.hints.sumcheckMessages.length

/-- **The evaluations of checking a matrix record**: the membership challenge, and for each of the
`128` cells of every padded row its keyed hash (`272 + 2048` bytes) and three for each of at most
two keyed Merkle nodes. -/
def MatrixRecord.evaluations (r : MatrixRecord) : ℕ :=
  let cells := 128 * LeanDa.paddedRowCount r.matrix.rows.length
  challengeEvaluations + cells * (keccakBlocks (272 + 2048) + 6)

/-- **The evaluations of checking a player's records** for the guest `G`: the hash of the seed
twice, then each game's checks. -/
def Records.evaluations (r : Records) : ℕ :=
  let seedHash := keccakBlocks (32 + (ivInput G.program).length)
  let collisions := (r.collisions.map CollisionRecord.evaluations).sum
  let seedLinks := (r.seedLinks.map fun l ↦
    statementEvaluations l.statement + statementEvaluations l.otherStatement).sum
  let listed := ((ivInput G.program :: r.proofs.list).map fun x ↦ keccakBlocks (272 + x.length)).sum
  let proofs := (r.proofs.proofs.map fun p ↦ statementEvaluations p.1 + proofEvaluations p.2).sum
  let batchings := (r.batchings.map BatchingRecord.evaluations).sum
  let matrices := (r.matrices.map MatrixRecord.evaluations).sum
  2 * seedHash + collisions + seedLinks + listed + proofs + batchings + matrices

/-! ## The records' parse -/

instance : Cost.MachineDecoding CollisionRecord where
  decodeValue
    | .constructor 0 [x] => do pure (.payloads (← Cost.decodeValue x))
    | .constructor 1 [x] => do pure (.statement (← Cost.decodeValue x))
    | .constructor 2 [x] => do pure (.daClaim (← Cost.decodeValue x))
    | .constructor 3 [x] => do pure (.derivedDaClaim (← Cost.decodeValue x))
    | _ => none

instance : Cost.MachineDecoding SeedLinkRecord where
  decodeValue
    | .constructor 0 [s, d, s'] =>
      do pure ⟨← Cost.decodeValue s, ← Cost.decodeValue d, ← Cost.decodeValue s'⟩
    | _ => none

instance : Cost.MachineDecoding ProofRecords where
  decodeValue
    | .constructor 0 [l, p] => do pure ⟨← Cost.decodeValue l, ← Cost.decodeValue p⟩
    | _ => none

instance : Cost.MachineDecoding BatchingRecord where
  decodeValue
    | .constructor 0 [c, h] => do pure ⟨← Cost.decodeValue c, ← Cost.decodeValue h⟩
    | _ => none

instance : Cost.MachineDecoding MatrixRecord where
  decodeValue
    | .constructor 0 [r, m] => do pure ⟨← Cost.decodeValue r, ← Cost.decodeValue m⟩
    | _ => none

instance : Cost.MachineDecoding Records where
  decodeValue
    | .constructor 0 [c, s, p, b, m] =>
      do pure ⟨← Cost.decodeValue c, ← Cost.decodeValue s, ← Cost.decodeValue p,
        ← Cost.decodeValue b, ← Cost.decodeValue m⟩
    | _ => none

end
end Recursion.Salted

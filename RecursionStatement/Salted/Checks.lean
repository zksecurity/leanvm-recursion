/-
  RecursionStatement.Salted.Checks

  The challenger's checks of a player's records as computations calling Keccak-256 and
  Keccak-f[1600], their evaluations of Keccak-f[1600], and the statement that `Records.evaluations`
  bounds them.
-/

module

public import RecursionStatement.Salted.Games

/-!
# The checks and their evaluations of Keccak-f[1600]

A check is a computation that calls Keccak-256 and Keccak-f[1600] as leanVM's two oracle calls
(`KeccakCalls`, `callKeccak256`, `callKeccakF1600`), written with the functions the games are
defined by, at the oracle monad:

* **the keyed hash** under a seed (`keyedHashCall`) calls Keccak-256 on the keyed input; **the
  keyed answers** (`keyedAnswerCall`) give the seed at the guest's IV input and call the keyed hash
  elsewhere, as `keyedAnswers`;
* **a statement's digest** under a seed (`statementDigestCall`) calls the keyed hash on the two
  claim lists, then Keccak-256 on the preimage built from their digests (`statementPreimageFrom`);
* **the membership challenge** (`membershipChallengeCall`) calls Keccak-f[1600] on the seed call's
  input (`membershipSeedInput`), with the Keccak-256 digest of leanDA's membership label as a
  constant, then squeezes once (leanVM's `squeeze`);
* **a collision record** (`CollisionRecord.check`) hashes the strings it names, the challenge of a
  derived claim first;
* **a seed-link record** (`SeedLinkRecord.check`) computes its two statements' digests;
* **the proof records** (`ProofRecords.check`) take the keyed answers at the IV input and the listed
  inputs, and for each statement and proof the statement's digest and leanVM's verifier run
  (`Rom.verify` at the verifier's seeding and program for that digest, `seedOf`, `programOf`) with
  the keyed answers and Keccak-f[1600];
* **a batching record** (`BatchingRecord.check`) calls Keccak-f[1600] on the batching's seed input,
  with the Keccak-256 digest of leanVM's batching label as a constant, absorbs the cells of the
  count of children, then for each child computes its statement's digest and absorbs its cells
  (together the cells before the challenge, `cellsBeforeChallenge`, of the children's claims under the seed), squeezes the lambdas'
  challenge, and for each round absorbs its two values and squeezes its challenge (leanVM's
  `absorb` and `squeeze`), as `BatchBadFrom` reads them;
* **a matrix record** (`MatrixRecord.check`) computes the membership challenge of its root and the
  root its rows commit to under the keyed hash (leanDA's `commitCellsMWithHash`);
* **the records** (`Records.check`) are checked after the seed, Keccak-256 of the salt's string.

**The evaluations of Keccak-f[1600] of a check** (`keccakEvaluations`) are counted on its run with
the calls answered by Keccak: Keccak-256 as leanVM's sponge over Keccak-f[1600] (`keccak256With`),
each evaluation of Keccak-f[1600] adding one.

**`RecordsCheckWithinEvaluations`**: for every guest, salt and records, the check of the records
makes at most `Records.evaluations` evaluations of Keccak-f[1600].
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile.Rom LeanVM.Node
open OracleComp

@[expose] public section

/-! ## The evaluations of Keccak-f[1600] -/

/-- **Keccak-f[1600], counted**: each evaluation adds one to the count. -/
def countedKeccakF (state : KeccakState) : StateM ℕ KeccakState := do
  modify (· + 1)
  pure (keccakF1600 state)

/-- **The calls answered by Keccak, counted**: Keccak-256 as leanVM's sponge over counted
Keccak-f[1600], and counted Keccak-f[1600]. -/
def countedKeccak : QueryImpl KeccakCalls (StateM ℕ)
  | .inl x => keccak256With countedKeccakF x
  | .inr state => countedKeccakF state

/-- **The evaluations of Keccak-f[1600] of a computation** calling Keccak-256 and Keccak-f[1600]:
its run with the calls answered by Keccak, counting each evaluation of Keccak-f[1600]. -/
def keccakEvaluations {α : Type} (check : OracleComp KeccakCalls α) : ℕ :=
  ((simulateQ countedKeccak check).run 0).2

/-! ## The hashes, called -/

/-- **The keyed hash under `seed`, called**: Keccak-256 of the keyed input. -/
def keyedHashCall (seed : Digest) (x : Bytes) : OracleComp KeccakCalls Digest :=
  callKeccak256 (keyedInput seed x)

/-- **The keyed answers under `seed`, called**, for the guest program `guest`: the seed at the IV
input, the keyed hash elsewhere. -/
def keyedAnswerCall (guest : LeanIsaProgram) (seed : Digest) (x : Bytes) :
    OracleComp KeccakCalls Digest :=
  if x = ivInput guest then pure seed else keyedHashCall seed x

/-- **A statement's digest under `seed`, called**: the keyed hashes of the two claim lists, then
Keccak-256 of the preimage built from their digests. -/
def statementDigestCall (seed : Digest) (statement : NodeStatement) :
    OracleComp KeccakCalls Digest := do
  let xmssDigest ← keyedHashCall seed (claimListPreimage xmssPublicKeyBytes statement.claims.xmss)
  let sphincsDigest ←
    keyedHashCall seed (claimListPreimage Sphincs.PublicKey.toBytes statement.claims.sphincs)
  callKeccak256 (statementPreimageFrom seed xmssDigest sphincsDigest statement)

/-- **The membership challenge of `root` under `seed`, called**: the seed call, with the Keccak-256
digest of leanDA's membership label as a constant, then one squeeze. -/
def membershipChallengeCall (seed root : Digest) : OracleComp KeccakCalls E := do
  let state ← callKeccakF1600 (membershipSeedInput (keccak256 LeanDa.membershipLabel) seed root)
  let (challenge, _) ← squeeze callKeccakF1600 ⟨state, []⟩
  pure challenge

/-! ## The checks -/

/-- **Checking a collision record** under `seed`: the digests of the strings it names, in their
order, the membership challenge of a derived claim computed first. -/
def CollisionRecord.check (seed : Digest) : CollisionRecord → OracleComp KeccakCalls (List Digest)
  | .payloads inputs => inputs.mapM (keyedHashCall seed)
  | .statement s => do
    let xmssDigest ← keyedHashCall seed (claimListPreimage xmssPublicKeyBytes s.claims.xmss)
    let sphincsDigest ←
      keyedHashCall seed (claimListPreimage Sphincs.PublicKey.toBytes s.claims.sphincs)
    let digest ← callKeccak256 (statementPreimageFrom seed xmssDigest sphincsDigest s)
    pure [digest, xmssDigest, sphincsDigest]
  | .daClaim claim => do
    let digest ← keyedHashCall seed (daClaimPreimage claim)
    pure [digest]
  | .derivedDaClaim root => do
    let challenge ← membershipChallengeCall seed root
    let digest ← keyedHashCall seed (daClaimPreimage ⟨root, challenge⟩)
    pure [digest]

/-- **Checking a seed-link record** under `seed`: its statement's digest under `seed` and its other
statement's digest under its other seed. -/
def SeedLinkRecord.check (seed : Digest) (r : SeedLinkRecord) :
    OracleComp KeccakCalls (Digest × Digest) := do
  let digest ← statementDigestCall seed r.statement
  let otherDigest ← statementDigestCall r.otherSeed r.otherStatement
  pure (digest, otherDigest)

/-- **Checking the proof records** under `seed` for the guest program `guest`: the keyed answers at
the IV input and the listed inputs, then for each statement and proof the statement's digest and
leanVM's verifier run on the proof for that digest, with the keyed answers and Keccak-f[1600]. -/
def ProofRecords.check (guest : LeanIsaProgram) (seed : Digest) (r : ProofRecords) :
    OracleComp KeccakCalls (List Digest × List Bool) := do
  let listed ← (ivInput guest :: r.list).mapM (keyedAnswerCall guest seed)
  let verdicts ← r.proofs.mapM fun p ↦ do
    let digest ← statementDigestCall seed p.1
    let input := PublicInput.ofDigest digest
    Rom.verify (keyedAnswerCall guest seed) callKeccakF1600 (seedOf guest input)
      (programOf guest input) p.2
  pure (listed, verdicts)

/-- **The sumcheck's rounds from the state `state`, called**: for each round, its two values
absorbed into the sponge at `state` with nothing waiting, then its challenge squeezed. -/
def roundsCall : KeccakState → List (E × E) → OracleComp KeccakCalls (List E)
  | _, [] => pure []
  | state, round :: rounds => do
    let sponge ← absorb callKeccakF1600 ⟨state, []⟩ round.1 dsObserve
    let sponge ← absorb callKeccakF1600 sponge round.2 dsObserve
    let (challenge, sponge) ← squeeze callKeccakF1600 sponge
    let challenges ← roundsCall sponge.state rounds
    pure (challenge :: challenges)

/-- **Scalars absorbed** into a sponge, in order, each with the tag of a scalar the prover sent. -/
def absorbAllCall (sponge : Sponge) (xs : List E) : OracleComp KeccakCalls Sponge :=
  xs.foldlM (fun sponge x ↦ absorb callKeccakF1600 sponge x dsObserve) sponge

/-- **Checking a batching record** under `seed`: the batching's seed call, with the Keccak-256
digest of leanVM's batching label as a constant, the cells of the count of children absorbed, then
for each child its statement's digest and its cells absorbed, the lambdas' challenge squeezed, then
the rounds; the lambdas' challenge and the rounds'. -/
def BatchingRecord.check (seed : Digest) (r : BatchingRecord) :
    OracleComp KeccakCalls (E × List E) := do
  let state ← callKeccakF1600 (seedInput seed (keccak256 batchingLabel))
  let sponge ← absorbAllCall ⟨state, []⟩ (Guest.Batch.childCountCells r.children.length)
  let sponge ← r.children.foldlM (fun sponge child ↦ do
      let digest ← statementDigestCall seed child.statement
      let claims : ChildClaims := ⟨digest, child.freshClaim, child.statement.deferredClaim⟩
      absorbAllCall sponge (Guest.Batch.childCells claims)) sponge
  let (lambda, sponge) ← squeeze callKeccakF1600 sponge
  let challenges ← roundsCall sponge.state r.hints.sumcheckMessages
  pure (lambda, challenges)

/-- **Checking a matrix record** under `seed`: the membership challenge of its root, and the root its
rows commit to under the keyed hash. -/
def MatrixRecord.check (seed : Digest) (r : MatrixRecord) :
    OracleComp KeccakCalls (E × Common.DigestBytes) := do
  let challenge ← membershipChallengeCall seed r.root
  let root ← LeanDa.commitCellsMWithHash (fun x ↦ Digest.toBytes <$> keyedHashCall seed x)
    (LeanDa.cellsOfRows r.matrix.rows)
  pure (challenge, root)

/-- **Checking a player's records** for the guest `G` and a salt: the seed, Keccak-256 of the salt's
string, then the check of each game's records under it. -/
def Records.check (G : SaltedGuest) (salt : Salt) (r : Records) : OracleComp KeccakCalls Unit := do
  let seed ← callKeccak256 (digestBytes salt ++ ivInput G.program)
  let _ ← r.collisions.mapM (CollisionRecord.check seed)
  let _ ← r.seedLinks.mapM (SeedLinkRecord.check seed)
  let _ ← ProofRecords.check G.program seed r.proofs
  let _ ← r.batchings.mapM (BatchingRecord.check seed)
  let _ ← r.matrices.mapM (MatrixRecord.check seed)
  pure ()

/-! ## The statement -/

/-- **Checking records evaluates Keccak-f[1600] at most `Records.evaluations` times**: for every
salted guest, salt and records, the check of the records, its calls answered by Keccak, makes at
most `Records.evaluations` evaluations of Keccak-f[1600]. -/
def RecordsCheckWithinEvaluations : Prop :=
  ∀ (G : SaltedGuest) (salt : Salt) (r : Records),
    keccakEvaluations (r.check G salt) ≤ r.evaluations G

end
end Recursion.Salted

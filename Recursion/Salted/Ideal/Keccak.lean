/-
  Recursion.Salted.Ideal.Keccak

  The salted games with answers, at the deployed Keccak, are the salted games.
-/

module

public import RecursionStatement.Salted.Generic
public import Recursion.Generic

/-!
# The games with answers at the deployed Keccak

With every call answered by Keccak-256 and Keccak-f[1600] (`keccakAnswers`, `keccakPermAnswers`),
every computation of `RecursionStatement/Salted/Generic.lean` has the value of the function of the
salted statement library it follows (`seedWith_keccak`, `statementDigestWith_keccak`,
`membershipChallengeWith_keccak`, `childClaimsWith_keccak`, `batchingSeedWith_keccak`,
`commitCellsM_some_eq`, `keyedAnswersWith_keccak`), and each game with answers is the game of
`RecursionStatement/Salted/Games.lean` (**`saltedGamesWithAnswersAtKeccak`**).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest.Batch

@[expose] public section

theorem seedWith_keccak (G : SaltedGuest) (salt : Salt) :
    seedWith keccakAnswers G salt = some (seedOfSalt G.program salt) := rfl

theorem statementPreimageWith_keccak (seed : Digest) (s : NodeStatement) :
    statementPreimageWith keccakAnswers seed s = some (saltedStatementPreimage seed s) := rfl

theorem statementDigestWith_keccak (seed : Digest) (s : NodeStatement) :
    statementDigestWith keccakAnswers seed s = some (saltedStatementDigest seed s) := rfl

theorem membershipChallengeWith_keccak (seed root : Digest) :
    membershipChallengeWith keccakAnswers keccakPermAnswers seed root =
      some (membershipChallenge seed root) := by
  simp only [membershipChallengeWith, bind, pure]
  rw [show keccakAnswers LeanDa.membershipLabel = some (keccak256 LeanDa.membershipLabel) from rfl,
    Option.bind_some, show keccakPermAnswers (membershipSeedInput (keccak256 LeanDa.membershipLabel)
      seed root) = some (keccakF1600 (membershipSeedInput (keccak256 LeanDa.membershipLabel) seed
        root)) from rfl, Option.bind_some, squeeze_keccak, Option.bind_some]
  rfl

theorem stringsWith_keccak (seed : Digest) (r : CollisionRecord) :
    r.stringsWith keccakAnswers keccakPermAnswers seed = some (r.strings seed) := by
  cases r with
  | payloads inputs => rfl
  | statement s => rfl
  | daClaim claim => rfl
  | derivedDaClaim root =>
    simp only [CollisionRecord.stringsWith, membershipChallengeWith_keccak, bind, Option.bind_some,
      pure]
    rfl

theorem mapM_stringsWith_keccak (seed : Digest) :
    ∀ records : List CollisionRecord,
      records.mapM (·.stringsWith keccakAnswers keccakPermAnswers seed) =
        some (records.map (·.strings seed))
  | [] => rfl
  | r :: rs => by
    simp only [List.mapM_cons]
    rw [stringsWith_keccak, mapM_stringsWith_keccak seed rs]
    rfl

theorem childClaimsWith_keccak (seed : Digest) :
    ∀ children : List Child,
      childClaimsWith keccakAnswers seed children = some (saltedChildClaims seed children)
  | [] => rfl
  | child :: children => by
    have h := childClaimsWith_keccak seed children
    simp only [childClaimsWith, List.mapM_cons, statementDigestWith_keccak, bind, Option.bind_some,
      pure] at h ⊢
    rw [h]
    rfl

theorem batchingSeedWith_keccak (seed : Digest) :
    batchingSeedWith keccakAnswers keccakPermAnswers seed = some (batchingSeed seed) := rfl

theorem lambdasFromWith_keccak (seedState : KeccakState) (cs : List ChildClaims) :
    lambdasFromWith keccakPermAnswers seedState cs =
      some (sqL cs.length (obsAll ⟨seedState, []⟩ (cellsBeforeChallenge cs))) := by
  simp only [lambdasFromWith, obsAllWith_keccak, squeeze_keccak, bind, Option.bind_some, pure]
  rfl

theorem batchBadFromWith_keccak (seedState : KeccakState) (bytecode : List K)
    (cs : List ChildClaims) (h : BatchingHints) :
    BatchBadFromWith keccakPermAnswers seedState bytecode cs h ↔
      BatchBadFrom seedState bytecode cs h := by
  simp only [BatchBadFromWith, lambdasFromWith_keccak, Option.some.injEq, badRoundWith_keccak,
    BatchBadFrom]
  constructor
  · rintro ⟨l, s, he, hb⟩
    simp only [Prod.ext_iff] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hb
  · intro hb
    exact ⟨_, _, rfl, hb⟩

/-! ## Merkle roots with every answer given -/

theorem merkleRootM_some_eq (f : List UInt8 → Common.DigestBytes) :
    ∀ (d : ℕ) (L : ℕ → Common.DigestBytes),
      LeanDa.merkleRootMWithHash (m := Option) (fun x ↦ some (f x)) d (fun i ↦ some (L i)) =
        some (LeanDa.merkleRootWithHash f d L)
  | 0, _ => rfl
  | d + 1, L => by
    have hup : LeanDa.upMWithHash (m := Option) (fun x ↦ some (f x)) (fun i ↦ some (L i)) =
        fun i ↦ some (LeanDa.upWithHash f L i) := by
      funext i
      rfl
    rw [LeanDa.merkleRootMWithHash, hup, merkleRootM_some_eq f d]
    rfl

/-- **A commitment with every answer given** is the commitment. -/
theorem commitCellsM_some_eq (f : List UInt8 → Common.DigestBytes) {r : ℕ}
    (c : Fin (r * 128) → LeanDa.Cell) :
    LeanDa.commitCellsMWithHash (m := Option) (fun x ↦ some (f x)) c =
      some (LeanDa.commitCellsWithHash f c) := by
  have hblob : LeanDa.blobRootMWithHash (m := Option) (fun x ↦ some (f x)) c =
      fun i ↦ some (LeanDa.blobRootWithHash f c i) := by
    funext i
    exact merkleRootM_some_eq f 7 (LeanDa.cellLeavesWithHash f c i)
  rw [LeanDa.commitCellsMWithHash, hblob, merkleRootM_some_eq]
  rfl

theorem opensUnderWith_keccak (seed root : Digest) (z : E) (matrix : Da.MatrixWitness) :
    OpensUnderWith keccakAnswers seed root z matrix ↔ OpensUnder seed root z matrix := by
  have hh : (fun x ↦ Digest.toBytes <$> keyedHashWith keccakAnswers seed x) =
      fun x ↦ some ((keyedHash seed x).toBytes) := rfl
  simp only [OpensUnderWith, OpensUnder, hh, commitCellsM_some_eq, Option.some.injEq]

/-! ## The games -/

theorem winsCollisionWith_keccak (G : SaltedGuest) (salt : Salt) (records : List CollisionRecord) :
    WinsCollisionWith keccakAnswers keccakPermAnswers G salt records ↔
      WinsCollision G salt records := by
  simp only [WinsCollisionWith, seedWith_keccak, mapM_stringsWith_keccak, Option.some.injEq,
    WinsCollision, keccakAnswers]
  have e : (records.map (·.strings (seedOfSalt G.program salt))).flatten =
      records.flatMap (·.strings (seedOfSalt G.program salt)) := List.flatMap_def.symm
  constructor
  · rintro ⟨_, rfl, _, rfl, h⟩
    rw [e] at h
    rcases h with ⟨x, hx, y, hy, hne, d, h1, h2⟩ | h
    · exact Or.inl ⟨x, hx, y, hy, hne, h1.trans h2.symm⟩
    · exact Or.inr h
  · intro h
    refine ⟨_, rfl, _, rfl, ?_⟩
    rw [e]
    rcases h with ⟨x, hx, y, hy, hne, h⟩ | h
    · exact Or.inl ⟨x, hx, y, hy, hne, _, h, rfl⟩
    · exact Or.inr h

theorem winsSeedLinkWith_keccak (G : SaltedGuest) (salt : Salt) (records : List SeedLinkRecord) :
    WinsSeedLinkWith keccakAnswers G salt records ↔ WinsSeedLink G salt records := by
  simp only [WinsSeedLinkWith, seedWith_keccak, statementDigestWith_keccak, Option.some.injEq,
    WinsSeedLink]
  constructor
  · rintro ⟨_, rfl, r, hr, hne, d, h1, h2⟩
    exact ⟨r, hr, hne, h1.trans h2.symm⟩
  · rintro ⟨r, hr, hne, h⟩
    exact ⟨_, rfl, r, hr, hne, _, h, rfl⟩

theorem winsBatchingWith_keccak (G : SaltedGuest) (salt : Salt) (records : List BatchingRecord) :
    WinsBatchingWith keccakAnswers keccakPermAnswers G salt records ↔
      WinsBatching G salt records := by
  simp only [WinsBatchingWith, seedWith_keccak, childClaimsWith_keccak, batchingSeedWith_keccak,
    Option.some.injEq, batchBadFromWith_keccak, WinsBatching]
  constructor
  · rintro ⟨_, rfl, r, hr, _, rfl, h16, hs, hn, _, rfl, hb⟩
    exact ⟨r, hr, h16, hs, hn, hb⟩
  · rintro ⟨r, hr, h16, hs, hn, hb⟩
    exact ⟨_, rfl, r, hr, _, rfl, h16, hs, hn, _, rfl, hb⟩

theorem winsMembershipWith_keccak (G : SaltedGuest) (salt : Salt) (records : List MatrixRecord) :
    WinsMembershipWith keccakAnswers keccakPermAnswers G salt records ↔
      WinsMembership G salt records := by
  simp only [WinsMembershipWith, seedWith_keccak, membershipChallengeWith_keccak,
    Option.some.injEq, opensUnderWith_keccak, WinsMembership]
  constructor
  · rintro ⟨_, rfl, r, hr, _, rfl, ho, hn⟩
    exact ⟨r, hr, ho, hn⟩
  · rintro ⟨r, hr, ho, hn⟩
    exact ⟨_, rfl, r, hr, _, rfl, ho, hn⟩

theorem keyedAnswersWith_keccak (G : SaltedGuest) (seed : Digest) :
    keyedAnswersWith keccakAnswers G seed = keyedAnswers G.program seed := by
  funext x
  simp only [keyedAnswersWith, keyedAnswers, keyedHashWith, keyedHash]
  split <;> rfl

theorem winsProofWith_keccak (G : SaltedGuest) (salt : Salt) (records : ProofRecords) :
    WinsProofWith keccakAnswers keccakPermAnswers G salt records ↔ WinsProof G salt records := by
  simp only [WinsProofWith, seedWith_keccak, statementDigestWith_keccak, Option.some.injEq,
    keyedAnswersWith_keccak, WinsProof]
  constructor
  · rintro ⟨_, rfl, -, hc, r, hr, _, rfl, h⟩
    exact ⟨hc, r, hr, h⟩
  · rintro ⟨hc, r, hr, h⟩
    exact ⟨_, rfl, fun x _ ↦ by simp [keyedAnswers], hc, r, hr, _, rfl, h⟩

/-- **The games with answers, at the deployed Keccak, are the games.** -/
theorem saltedGamesWithAnswersAtKeccak : SaltedGamesWithAnswersAtKeccak :=
  fun G salt r ↦ ⟨winsCollisionWith_keccak G salt r.collisions,
    winsSeedLinkWith_keccak G salt r.seedLinks, winsBatchingWith_keccak G salt r.batchings,
    winsMembershipWith_keccak G salt r.matrices, winsProofWith_keccak G salt r.proofs⟩

end
end Recursion.Salted

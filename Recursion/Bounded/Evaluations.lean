/-
  Recursion.Bounded.Evaluations

  The evaluations of checking records are at most their weight, besides those of the seed and of
  the IV input.
-/

module

public import RecursionStatement.Salted.Program
public import Recursion.Bounded.Checker
public import LeanVM.Guest.Value.KeccakConst
public import LeanDa.KsRpm

/-!
# The evaluations of checking records, by their weight

`Records.evaluations` counts the Keccak-f[1600] calls of the challenger's checks by the lengths of
the strings it hashes. Each part's count is at most its weight (`Records.weight`): `⌊n/136⌋ + 1`
blocks for `n` bytes, `272` bytes of key before each keyed input, `64` bytes a claim, `24` a cell.

* **`evaluations_le_weight`**: `r.evaluations G ≤ r.weight + seedEvaluations G`, the second being
  the seed's hash twice and the IV input's keyed hash (`seedEvaluations`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node

@[expose] public section

/-! ## Lengths -/

theorem length_wordBytes (w : UInt64) : (wordBytes w).length = 8 := by simp [wordBytes]

theorem length_digestBytes (d : Digest) : (digestBytes d).length = 32 := by
  simp only [digestBytes, List.length_flatMap, length_wordBytes]
  simp

theorem length_keyedInput (seed : Digest) (x : Bytes) : (keyedInput seed x).length = 272 + x.length := by
  simp only [keyedInput, List.length_append, length_digestBytes, List.length_replicate]

theorem length_claimBytes_xmss (claim : LeanXmssClaim) :
    (claimBytes xmssPublicKeyBytes claim).length = 64 := by
  simp [claimBytes, xmssPublicKeyBytes, HashSig.littleEndianBytes]

theorem length_claimBytes_sphincs (claim : LeanSphincsClaim) :
    (claimBytes Sphincs.PublicKey.toBytes claim).length = 64 := by
  simp [claimBytes, Sphincs.PublicKey.toBytes, HashSig.littleEndianBytes]

theorem length_claimListPreimage_xmss (claims : List LeanXmssClaim) :
    (claimListPreimage xmssPublicKeyBytes claims).length = 64 * claims.length := by
  simp [claimListPreimage, List.length_flatMap, length_claimBytes_xmss, Nat.mul_comm]

theorem length_claimListPreimage_sphincs (claims : List LeanSphincsClaim) :
    (claimListPreimage Sphincs.PublicKey.toBytes claims).length = 64 * claims.length := by
  simp [claimListPreimage, List.length_flatMap, length_claimBytes_sphincs, Nat.mul_comm]

theorem length_E_toBytes (x : E) : x.toBytes.length = 24 := by
  simp [E.toBytes, K.toBytes]

theorem length_paddedDeferredClaimCells (claim : DeferredClaim) :
    (paddedDeferredClaimCells claim).length ≤ claim.bytecodePoint.length + 2 := by
  simp only [paddedDeferredClaimCells, DeferredClaim.cells, List.length_append, List.length_cons,
    List.length_nil]
  split <;> simp

theorem length_saltedStatementPreimage (seed : Digest) (s : NodeStatement) (n : ℕ) :
    (saltedStatementPreimage seed s n).length =
      144 + 24 * (paddedDeferredClaimCells s.deferredClaim).length := by
  simp [saltedStatementPreimage, statementPreimageFrom, length_digestBytes, List.length_flatMap,
    length_E_toBytes, nodeCountBytes, K.toBytes]
  ring

theorem length_daClaimPreimage (claim : DaClaim) : (daClaimPreimage claim).length = 64 := by
  simp [daClaimPreimage, length_digestBytes, length_E_toBytes]

theorem length_padToRate_le (words : List E) : (padToRate words).length ≤ words.length + 3 := by
  simp only [padToRate, List.length_append, List.length_replicate, Guest.Batch.zerosToWholeRate,
    rateScalars]
  omega

/-! ## Each part -/

theorem keccakBlocks_keyed_le (n : ℕ) : keccakBlocks (272 + n) ≤ n + 3 := by
  unfold keccakBlocks; omega

theorem statementEvaluations_le (s : NodeStatement) :
    statementEvaluations s + 1 ≤ statementWeight s := by
  have hp := length_paddedDeferredClaimCells s.deferredClaim
  unfold statementEvaluations statementWeight keccakBlocks
  omega

theorem inputs_evaluations_le (inputs : List Bytes) :
    ((inputs.map (keyedInput zeroDigest)).map fun x ↦ keccakBlocks x.length).sum ≤
      inputsWeight inputs := by
  rw [List.map_map, inputsWeight]
  exact sum_map_le fun x _ ↦ by
    simp only [Function.comp_apply, length_keyedInput]
    exact keccakBlocks_keyed_le x.length

theorem length_batchingLabel : batchingLabel.length = 31 := by
  rw [LeanVM.Guest.Value.Keccak.batchLabel_eq]; rfl

theorem collisionRecord_evaluations_le (r : CollisionRecord) : r.evaluations ≤ r.weight := by
  cases r with
  | payloads inputs =>
    have := inputs_evaluations_le inputs
    simp only [CollisionRecord.evaluations, CollisionRecord.strings, CollisionRecord.weight]
    omega
  | statement s n =>
    have hp := length_paddedDeferredClaimCells s.deferredClaim
    simp only [CollisionRecord.evaluations, CollisionRecord.strings, CollisionRecord.weight,
      statementWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      length_saltedStatementPreimage, length_keyedInput, length_claimListPreimage_xmss,
      length_claimListPreimage_sphincs, keccakBlocks]
    omega
  | daClaim claim =>
    simp only [CollisionRecord.evaluations, CollisionRecord.strings, CollisionRecord.weight,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, length_keyedInput,
      length_daClaimPreimage, keccakBlocks]
    norm_num
  | derivedDaClaim root =>
    have hl : LeanDa.membershipLabel.length / 136 + 1 = 1 := LeanDa.label_calls
    simp only [CollisionRecord.evaluations, CollisionRecord.strings, CollisionRecord.weight,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, length_keyedInput,
      length_daClaimPreimage, challengeEvaluations, keccakBlocks]
    norm_num
    omega

theorem proofEvaluations_le (π : Proof) : proofEvaluations π ≤ proofWeight π := by
  rw [proofWeight_eq, proofEvaluations, phasesWeight]
  have : ∀ phases : List (List Opening),
      (phases.flatten.map fun o ↦ keccakBlocks (272 + 8 * o.leaf.length) + 3 * o.path.length).sum ≤
        (phases.map fun phase ↦ openingsWeight phase + 1).sum := by
    intro phases
    induction phases with
    | nil => simp
    | cons phase phases ih =>
      simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons]
      have : (phase.map fun o ↦ keccakBlocks (272 + 8 * o.leaf.length) + 3 * o.path.length).sum ≤
          openingsWeight phase := sum_map_le fun o _ ↦ by unfold keccakBlocks; omega
      omega
  exact Nat.add_le_add_left (this _) _

theorem matrixRecord_evaluations_le (r : MatrixRecord) : r.evaluations ≤ r.weight := by
  have hl : LeanDa.membershipLabel.length / 136 + 1 = 1 := LeanDa.label_calls
  simp only [MatrixRecord.evaluations, MatrixRecord.weight, challengeEvaluations,
    keccakBlocks, LeanDa.paddedRowCount, LeanDa.logPaddedRowCount]
  set n := r.matrix.rows.length
  have hp : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hn
      rw [Nat.pred_eq_sub_one] at this
      have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hn
      calc 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
            rw [← pow_succ']; congr 1; omega
        _ ≤ 2 * n + 1 := by omega
  norm_num
  omega

/-- The cells of the count of children: at most `4`. -/
theorem length_childCountCells_le (k : ℕ) : (Guest.Batch.childCountCells k).length ≤ 4 := by
  unfold Guest.Batch.childCountCells
  have := length_padToRate_le [Verifier.gpow k]
  simpa using this

/-- A child's cells: the points of its proof's claim and of its statement's deferred claim, and
`7`. -/
theorem length_childCells_le (d : Digest) (c : Child) :
    (Guest.Batch.childCells ⟨d, c.freshClaim, c.statement.deferredClaim⟩).length ≤
      c.freshClaim.bytecodePoint.length + c.statement.deferredClaim.bytecodePoint.length + 7 := by
  have := length_padToRate_le (ChildClaims.words ⟨d, c.freshClaim, c.statement.deferredClaim⟩)
  have hw : (ChildClaims.words ⟨d, c.freshClaim, c.statement.deferredClaim⟩).length =
      c.freshClaim.bytecodePoint.length + c.statement.deferredClaim.bytecodePoint.length + 4 := by
    simp only [ChildClaims.words, DeferredClaim.cells, List.length_append, List.length_cons,
      List.length_nil]
    omega
  simp only [Guest.Batch.childCells]
  omega

/-- The cells of the children's claims under `zeroDigest`, each with its node count: at most the
points of each child's claims and `7`. -/
theorem length_childClaimsCells_le : ∀ (cs : List Child) (ns : List ℕ),
    ((saltedChildClaims zeroDigest cs ns).flatMap Guest.Batch.childCells).length ≤
      (cs.map fun c ↦ c.freshClaim.bytecodePoint.length +
        c.statement.deferredClaim.bytecodePoint.length + 7).sum
  | [], _ => by simp [saltedChildClaims]
  | _ :: _, [] => by simp [saltedChildClaims]
  | c :: cs, k :: ns => by
    have ih := length_childClaimsCells_le cs ns
    have hc := length_childCells_le (saltedStatementDigest zeroDigest c.statement k) c
    simp only [saltedChildClaims, List.zip_cons_cons, List.map_cons, List.flatMap_cons,
      List.length_append, List.sum_cons] at ih hc ⊢
    omega

theorem batchingRecord_evaluations_le (r : BatchingRecord) : r.evaluations ≤ r.weight := by
  rw [batchingRecord_weight_eq, BatchingRecord.evaluations, childrenWeight]
  have hcells : (Guest.Batch.cellsBeforeChallenge (r.claims zeroDigest)).length ≤
      4 + (r.children.map fun c ↦ c.freshClaim.bytecodePoint.length +
        c.statement.deferredClaim.bytecodePoint.length + 7).sum := by
    have h1 := length_childCountCells_le (r.claims zeroDigest).length
    have h2 := length_childClaimsCells_le r.children r.childCounts
    simp only [Guest.Batch.cellsBeforeChallenge, List.length_append, BatchingRecord.claims]
      at h1 h2 ⊢
    omega
  have hst := sum_map_le (l := r.children) (f := fun c ↦ statementEvaluations c.statement)
    (g := fun c ↦ statementWeight c.statement) fun c _ ↦ by
      have := statementEvaluations_le c.statement; omega
  have hsum : (r.children.map fun c ↦ statementWeight c.statement +
      c.freshClaim.bytecodePoint.length + c.statement.deferredClaim.bytecodePoint.length + 12).sum =
      (r.children.map fun c ↦ statementWeight c.statement).sum +
        (r.children.map fun c ↦ c.freshClaim.bytecodePoint.length +
          c.statement.deferredClaim.bytecodePoint.length + 7).sum + 5 * r.children.length := by
    induction r.children with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  rw [hsum]
  simp only [keccakBlocks, length_batchingLabel]
  omega

/-- **The evaluations of records by parts**: the seed's evaluations and each part's. -/
theorem evaluations_parts (G : SaltedGuest) (c : List CollisionRecord) (p : ProofRecords)
    (b : List BatchingRecord) (m : List MatrixRecord) :
    (Records.mk c p b m).evaluations G = seedEvaluations G +
      (c.map CollisionRecord.evaluations).sum +
      (p.list.map fun x ↦ keccakBlocks (272 + x.length)).sum +
      (p.proofs.map fun q ↦ statementEvaluations q.1 + proofEvaluations q.2.2).sum +
      (b.map BatchingRecord.evaluations).sum + (m.map MatrixRecord.evaluations).sum := by
  simp only [Records.evaluations, seedEvaluations, List.map_cons, List.sum_cons]
  omega

/-- **Checking records takes at most their weight and the seed's evaluations.** -/
theorem evaluations_le_weight (G : SaltedGuest) (r : Records) :
    r.evaluations G ≤ r.weight + seedEvaluations G := by
  have h1 := sum_map_le (l := r.collisions) fun c _ ↦ collisionRecord_evaluations_le c
  have h2 : ((r.proofs.list).map fun x ↦ keccakBlocks (272 + x.length)).sum ≤
      inputsWeight r.proofs.list :=
    sum_map_le fun x _ ↦ keccakBlocks_keyed_le x.length
  have h3 := sum_map_le (l := r.proofs.proofs)
    (f := fun p ↦ statementEvaluations p.1 + proofEvaluations p.2.2)
    (g := fun p ↦ statementWeight p.1 + proofWeight p.2.2) fun p _ ↦ by
      have := statementEvaluations_le p.1; have := proofEvaluations_le p.2.2; omega
  have h4 := sum_map_le (l := r.batchings) fun b _ ↦ batchingRecord_evaluations_le b
  have h5 := sum_map_le (l := r.matrices) fun m _ ↦ matrixRecord_evaluations_le m
  simp only [Records.evaluations, Records.weight, seedEvaluations, List.map_cons, List.sum_cons]
  omega

end
end Recursion.Salted

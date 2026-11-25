/-
  Recursion.Salted.Evaluations

  The checks of a player's records make at most `Records.evaluations` evaluations of
  Keccak-f[1600]: `RecordsCheckWithinEvaluations`.
-/

module

public import RecursionStatement.Salted.Checks
public import LeanVM.Protocol.Compile.Rom.Bridge
public import Common.Rerun
public import Recursion.SecondDigest.Cost

/-!
# The evaluations of the checks

A check's calls are weighed by `hashBlocks`: a Keccak-256 call on `n` bytes `⌊n/136⌋ + 1`, a
Keccak-f[1600] call one (leanVM's weight of the same name). On the run with the calls answered by Keccak, Keccak-256 evaluated as
leanVM's sponge, a Keccak-256 call on `n` bytes evaluates Keccak-f[1600] `⌊n/136⌋ + 1` times
(`counts_keccak256With`), so a check whose calls weigh at most `n` on every answers makes at most
`n` evaluations (`keccakEvaluations_le`).

The weights of the checks (`QueryCostAtMost` with `hashBlocks`, on every answers):

* a keyed hash on `x`: the blocks of `272 + |x|` bytes; a statement's digest with a node count:
  `statementEvaluations`, the claim lists `64` bytes a claim and the preimage `144` and `24` a cell
  (`cost_statementDigestCall`);
* the membership challenge: the label's blocks, the seed call and one squeeze
  (`cost_membershipChallengeCall`);
* a collision record: the blocks of its strings, whose lengths do not depend on the seed, and the
  challenge of a derived claim (`cost_collisionCheck`);
* the batching: an absorption calls Keccak-f[1600] at most once, a squeeze once, and a round, from a
  sponge with nothing waiting, absorbs two values without a call and squeezes once
  (`cost_batchingCheck`);
* a matrix: a Merkle tree of depth `d` over leaves of weight `c` with keyed nodes of `64` bytes
  weighs at most `2^d (c + 3)`, a keyed cell `18`, so a padded row `2^7 · 21` and the commitment
  `2^lpr (2688 + 3)` (`cost_matrixCheck`);
* a run of the verifier with a second public digest: leanVM's bound of `12674` calls
  (`isTotalQueryBound_leanVm₂`), each weighing one
  and the keyed hashes' blocks beyond the first, which are the leaf's and two for each node of the
  openings the run reads, each opening read once (`cost_verifyKeyed`).

**`recordsCheckWithinEvaluations`** proves `RecordsCheckWithinEvaluations`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Node
open OracleComp OracleSpec Common

@[expose] public section

/-! ## Counted runs -/

/-- **The weight of a call**: a Keccak-256 call on `n` bytes `⌊n/136⌋ + 1`, a Keccak-f[1600] call
one. -/
def hashBlocks : KeccakCalls.Domain → ℕ
  | .inl x => keccakBlocks x.length
  | .inr _ => 1

/-- **A counted run adds `n`** to every count. -/
def Counts {α : Type} (x : StateM ℕ α) (n : ℕ) : Prop := ∀ c, (x.run c).2 = c + n

theorem counts_pure {α : Type} (a : α) : Counts (pure a : StateM ℕ α) 0 := fun _ ↦ rfl

theorem Counts.bind {α β : Type} {x : StateM ℕ α} {f : α → StateM ℕ β} {n m : ℕ}
    (hx : Counts x n) (hf : ∀ a, Counts (f a) m) : Counts (x >>= f) (n + m) := by
  intro c
  rw [StateT.run_bind]
  change ((f (x.run c).1).run (x.run c).2).2 = c + (n + m)
  rw [hf, hx]
  omega

theorem counts_countedKeccakF (state : KeccakState) : Counts (countedKeccakF state) 1 :=
  fun _ ↦ rfl

theorem counts_absorbBlockWith (state : KeccakState) (block : List UInt8) :
    Counts (absorbBlockWith countedKeccakF state block) 1 :=
  fun _ ↦ rfl

theorem counts_absorbWith :
    ∀ (blocks : ℕ) (state : KeccakState) (data : List UInt8),
      Counts (absorbWith countedKeccakF blocks state data) (blocks + 1)
  | 0, state, data => counts_absorbBlockWith state (padBlock data)
  | blocks + 1, state, data => by
    have := (counts_absorbBlockWith state (data.take rate)).bind fun s ↦
      counts_absorbWith blocks s (data.drop rate)
    rw [show 1 + (blocks + 1) = blocks + 1 + 1 by omega] at this
    exact this

/-- **Keccak-256 on `n` bytes evaluates Keccak-f[1600] `⌊n/136⌋ + 1` times.** -/
theorem counts_keccak256With (x : List UInt8) :
    Counts (keccak256With countedKeccakF x) (x.length / 136 + 1) := by
  have := (counts_absorbWith (x.length / rate) (Vector.replicate 25 0) x).bind fun state ↦
    counts_pure (#v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2,
      Keccak.lane state 3] : Digest)
  exact this

theorem counts_countedKeccak (t : KeccakCalls.Domain) : Counts (countedKeccak t) (hashBlocks t) := by
  rcases t with x | s
  · exact counts_keccak256With x
  · exact counts_countedKeccakF s

theorem count_simulateQ_le {α : Type} :
    ∀ (X : OracleComp KeccakCalls α) (n c : ℕ), QueryCostAtMost X hashBlocks n →
      ((simulateQ countedKeccak X).run c).2 ≤ c + n := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a => intro n c _; exact Nat.le_add_right c n
  | query_bind t k ih =>
    intro n c h
    rw [isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    have hc := counts_countedKeccak t c
    refine (ih _ (n - hashBlocks t) _ (h.2 _)).trans ?_
    rw [hc]
    omega

/-- **A check whose calls weigh at most `n` makes at most `n` evaluations of Keccak-f[1600].** -/
theorem keccakEvaluations_le {α : Type} {X : OracleComp KeccakCalls α} {n : ℕ}
    (h : QueryCostAtMost X hashBlocks n) : keccakEvaluations X ≤ n := by
  have := count_simulateQ_le X n 0 h
  unfold keccakEvaluations
  omega

/-! ## Lengths -/

theorem length_keyedInput (seed : Digest) (x : Bytes) : (keyedInput seed x).length = 272 + x.length := by
  simp only [keyedInput, List.length_append, digestBytes_length, List.length_replicate]

theorem length_K_toBytes (a : K) : (K.toBytes a).length = 8 := by
  simp [K.toBytes, wordBytes]

theorem length_E_toBytes (x : E) : (E.toBytes x).length = 24 := by
  simp [E.toBytes, length_K_toBytes]

theorem length_flatMap_const {β γ : Type} (f : β → List γ) (k : ℕ) (hf : ∀ b, (f b).length = k) :
    ∀ l : List β, (l.flatMap f).length = k * l.length
  | [] => by simp
  | b :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_const f k hf l, List.length_cons]
    ring

theorem length_littleEndianBytes (n : ℕ) (v : BitVec (8 * n)) :
    (HashSig.littleEndianBytes n v).length = n := by
  simp [HashSig.littleEndianBytes]

theorem length_xmssClaims (l : List (HashSig.PublicKey × HashSig.Message)) :
    (claimListPreimage xmssPublicKeyBytes l).length = 64 * l.length :=
  length_flatMap_const _ 64 (fun c ↦ by
    simp [claimBytes, xmssPublicKeyBytes, HashSig.littleEndianBytes]) l

theorem length_sphincsClaims (l : List (Sphincs.PublicKey × HashSig.Message)) :
    (claimListPreimage Sphincs.PublicKey.toBytes l).length = 64 * l.length :=
  length_flatMap_const _ 64 (fun c ↦ by
    simp [claimBytes, Sphincs.PublicKey.toBytes, HashSig.littleEndianBytes]) l

theorem length_nodeCountBytes (n : ℕ) : (nodeCountBytes n).length = 16 := by
  simp [nodeCountBytes, length_K_toBytes]

theorem length_statementPreimageFrom (seed a b : Digest) (s : NodeStatement) (n : ℕ) :
    (statementPreimageFrom seed a b s n).length =
      144 + 24 * (paddedDeferredClaimCells s.deferredClaim).length := by
  simp only [statementPreimageFrom, List.length_append, digestBytes_length,
    length_flatMap_const _ 24 length_E_toBytes, length_nodeCountBytes]
  omega

theorem length_saltedStatementPreimage (seed : Digest) (s : NodeStatement) (n : ℕ) :
    (saltedStatementPreimage seed s n).length =
      144 + 24 * (paddedDeferredClaimCells s.deferredClaim).length :=
  length_statementPreimageFrom _ _ _ _ _

theorem length_daClaimPreimage (claim : DaClaim) : (daClaimPreimage claim).length = 64 := by
  simp [daClaimPreimage, digestBytes_length, length_E_toBytes]

/-! ## Weights of the calls -/

theorem cost_callKeccak256 (x : Bytes) :
    QueryCostAtMost (callKeccak256 x) hashBlocks (keccakBlocks x.length) :=
  isWeightBound_query (spec := KeccakCalls) hashBlocks (.inl x)

theorem cost_callKeccakF1600 (s : KeccakState) :
    QueryCostAtMost (callKeccakF1600 s) hashBlocks 1 :=
  isWeightBound_query (spec := KeccakCalls) hashBlocks (.inr s)

theorem cost_callKeccak256_of_length {x : Bytes} {n : ℕ} (h : x.length = n) :
    QueryCostAtMost (callKeccak256 x) hashBlocks (keccakBlocks n) := by
  have := cost_callKeccak256 x
  rwa [h] at this

theorem cost_keyedHashCall (seed : Digest) (x : Bytes) :
    QueryCostAtMost (keyedHashCall seed x) hashBlocks (keccakBlocks (272 + x.length)) :=
  cost_callKeccak256_of_length (length_keyedInput seed x)

theorem cost_keyedHashCall_of_length (seed : Digest) {x : Bytes} {n : ℕ} (h : x.length = n) :
    QueryCostAtMost (keyedHashCall seed x) hashBlocks (keccakBlocks (272 + n)) := by
  have := cost_keyedHashCall seed x
  rwa [h] at this

theorem cost_statementDigestCall (seed : Digest) (s : NodeStatement) (n : ℕ) :
    QueryCostAtMost (statementDigestCall seed s n) hashBlocks (statementEvaluations s) := by
  unfold statementDigestCall statementEvaluations
  refine ((cost_keyedHashCall_of_length seed (length_xmssClaims s.claims.xmss)).bind fun a ↦
    (cost_keyedHashCall_of_length seed (length_sphincsClaims s.claims.sphincs)).bind fun b ↦
      cost_callKeccak256_of_length (length_statementPreimageFrom seed a b s n)).mono
    (le_of_eq (by ring))

theorem cost_duplex (sp : Sponge) : QueryCostAtMost (duplex callKeccakF1600 sp) hashBlocks 1 := by
  unfold duplex
  exact ((cost_callKeccakF1600 _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono le_rfl

theorem cost_squeeze (sp : Sponge) : QueryCostAtMost (squeeze callKeccakF1600 sp) hashBlocks 1 := by
  unfold squeeze
  exact ((cost_duplex sp).bind fun _ ↦ isWeightBound_pure _ _ 0).mono le_rfl

theorem cost_absorb (sp : Sponge) (x : E) (tag : ℕ) :
    QueryCostAtMost (Compile.absorb callKeccakF1600 sp x tag) hashBlocks 1 := by
  unfold Compile.absorb
  split
  · exact ((cost_duplex sp).bind fun _ ↦ isWeightBound_pure _ _ 0).mono le_rfl
  · exact ((isWeightBound_pure _ _ 0).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by omega)

theorem cost_absorbAllCall :
    ∀ (sp : Sponge) (xs : List E), QueryCostAtMost (absorbAllCall sp xs) hashBlocks xs.length
  | sp, [] => isWeightBound_pure _ _ _
  | sp, x :: xs => by
    unfold absorbAllCall
    rw [List.foldlM_cons]
    exact ((cost_absorb sp x _).bind fun sp' ↦ cost_absorbAllCall sp' xs).mono
      (by simp; omega)

theorem cost_membershipChallengeCall (seed root : Digest) :
    QueryCostAtMost (membershipChallengeCall seed root) hashBlocks challengeEvaluations := by
  unfold membershipChallengeCall challengeEvaluations
  exact ((cost_callKeccakF1600 _).bind fun _ ↦
    (cost_squeeze _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by omega)

theorem cost_mapM {β γ : Type} (f : β → OracleComp KeccakCalls γ) (c : β → ℕ)
    (hf : ∀ b, QueryCostAtMost (f b) hashBlocks (c b)) :
    ∀ l : List β, QueryCostAtMost (l.mapM f) hashBlocks (l.map c).sum
  | [] => isWeightBound_pure _ _ _
  | b :: l => by
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    exact ((hf b).bind fun _ ↦ (cost_mapM f c hf l).bind fun _ ↦ isWeightBound_pure _ _ 0).mono
      (by omega)

/-! ## Collision records -/

theorem cost_collisionCheck (seed : Digest) (r : CollisionRecord) :
    QueryCostAtMost (r.check seed) hashBlocks r.evaluations := by
  cases r with
  | payloads inputs =>
    refine (cost_mapM _ _ (cost_keyedHashCall seed) inputs).mono (le_of_eq ?_)
    simp [CollisionRecord.evaluations, CollisionRecord.strings, Function.comp_def,
      length_keyedInput]
  | statement s n =>
    refine ((cost_keyedHashCall_of_length seed (length_xmssClaims s.claims.xmss)).bind fun a ↦
      (cost_keyedHashCall_of_length seed (length_sphincsClaims s.claims.sphincs)).bind fun b ↦
        (cost_callKeccak256_of_length (length_statementPreimageFrom seed a b s n)).bind fun _ ↦
          isWeightBound_pure _ _ 0).mono (le_of_eq ?_)
    simp only [CollisionRecord.evaluations, CollisionRecord.strings, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, length_keyedInput, length_saltedStatementPreimage,
      length_xmssClaims, length_sphincsClaims]
    ring
  | daClaim claim =>
    refine ((cost_keyedHashCall seed _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (le_of_eq ?_)
    simp [CollisionRecord.evaluations, CollisionRecord.strings, length_keyedInput,
      length_daClaimPreimage]
  | derivedDaClaim root =>
    refine ((cost_membershipChallengeCall seed root).bind fun z ↦
      (cost_keyedHashCall_of_length seed (length_daClaimPreimage ⟨root, z⟩)).bind fun _ ↦
        isWeightBound_pure _ _ 0).mono (le_of_eq ?_)
    simp [CollisionRecord.evaluations, CollisionRecord.strings, length_keyedInput,
      length_daClaimPreimage]
    omega

/-! ## Batching records -/

theorem absorb_of_lt (sp : Sponge) (x : E) (tag : ℕ) (h : sp.pending.length < rateScalars) :
    Compile.absorb callKeccakF1600 sp x tag =
      pure { sp with pending := sp.pending ++ [(x, tag)] } := by
  unfold Compile.absorb
  rw [ite_eq_right (show ¬ sp.pending.length = rateScalars by omega), pure_bind]

theorem cost_roundsCall :
    ∀ (state : KeccakState) (rounds : List (E × E)),
      QueryCostAtMost (roundsCall state rounds) hashBlocks rounds.length
  | _, [] => isWeightBound_pure _ _ _
  | state, round :: rounds => by
    unfold roundsCall
    rw [absorb_of_lt _ _ _ (by simp [rateScalars]), pure_bind,
      absorb_of_lt _ _ _ (by simp [rateScalars]), pure_bind]
    exact ((cost_squeeze _).bind fun p ↦ (cost_roundsCall p.2.state rounds).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono (by simp; omega)

theorem length_childCells (d d' : Digest) (fresh : BytecodeClaim) (carried : DeferredClaim) :
    (Guest.Batch.childCells ⟨d, fresh, carried⟩).length =
      (Guest.Batch.childCells ⟨d', fresh, carried⟩).length := by
  simp [Guest.Batch.childCells, padToRate, ChildClaims.words]

/-- The weight of a child in the batching check: its statement's digest and its cells. -/
def childWeight (child : Child) : ℕ :=
  statementEvaluations child.statement +
    (Guest.Batch.childCells ⟨zeroDigest, child.freshClaim, child.statement.deferredClaim⟩).length

theorem cost_absorbChild (sp : Sponge) (d : Digest) (fresh : BytecodeClaim)
    (carried : DeferredClaim) :
    QueryCostAtMost (absorbAllCall sp (Guest.Batch.childCells ⟨d, fresh, carried⟩)) hashBlocks
      (Guest.Batch.childCells ⟨zeroDigest, fresh, carried⟩).length := by
  have := cost_absorbAllCall sp (Guest.Batch.childCells ⟨d, fresh, carried⟩)
  rwa [length_childCells d zeroDigest] at this

theorem cost_childrenFold (seed : Digest) :
    ∀ (children : List (Child × ℕ)) (sp : Sponge),
      QueryCostAtMost (children.foldlM (fun sponge child ↦ do
          let digest ← statementDigestCall seed child.1.statement child.2
          let claims : ChildClaims :=
            ⟨digest, child.1.freshClaim, child.1.statement.deferredClaim⟩
          absorbAllCall sponge (Guest.Batch.childCells claims)) sp) hashBlocks
        (children.map fun c ↦ childWeight c.1).sum
  | [], sp => isWeightBound_pure _ _ _
  | child :: children, sp => by
    rw [List.foldlM_cons, List.map_cons, List.sum_cons]
    exact ((cost_statementDigestCall seed child.1.statement child.2).bind fun d ↦
      cost_absorbChild sp d child.1.freshClaim child.1.statement.deferredClaim).bind fun sp' ↦
        cost_childrenFold seed children sp'

theorem length_cellsBeforeChallenge (children : List Child) (counts : List ℕ) :
    (Guest.Batch.cellsBeforeChallenge (saltedChildClaims zeroDigest children counts)).length =
      (Guest.Batch.childCountCells (children.zip counts).length).length +
        ((children.zip counts).map fun c ↦ (Guest.Batch.childCells
          ⟨zeroDigest, c.1.freshClaim, c.1.statement.deferredClaim⟩).length).sum := by
  unfold saltedChildClaims
  generalize children.zip counts = ps
  induction ps with
  | nil => simp [Guest.Batch.cellsBeforeChallenge]
  | cons p ps h =>
    obtain ⟨c, k⟩ := p
    simp only [Guest.Batch.cellsBeforeChallenge, List.length_map, List.length_append,
      List.map_cons, List.flatMap_cons, List.sum_cons, List.length_cons] at h ⊢
    rw [length_childCells _ zeroDigest]
    have hc : (Guest.Batch.childCountCells (ps.length + 1)).length =
        (Guest.Batch.childCountCells ps.length).length := by
      simp [Guest.Batch.childCountCells, padToRate]
    rw [hc] at ⊢
    omega

/-- A sum over the first components of a zip is at most the sum over the first list. -/
theorem sum_map_zip_fst_le {α β : Type} (f : α → ℕ) :
    ∀ (l₁ : List α) (l₂ : List β), ((l₁.zip l₂).map fun c ↦ f c.1).sum ≤ (l₁.map f).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l₁, b :: l₂ => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    have := sum_map_zip_fst_le f l₁ l₂
    omega

theorem cost_batchingCheck (seed : Digest) (r : BatchingRecord) :
    QueryCostAtMost (r.check seed) hashBlocks r.evaluations := by
  unfold BatchingRecord.check
  dsimp only
  refine ((cost_callKeccakF1600 _).bind fun state ↦
    (cost_absorbAllCall _ _).bind fun sp ↦
      (cost_childrenFold seed (r.children.zip r.childCounts) sp).bind fun sp ↦
        QueryCostAtMost.bind (b := r.hints.sumcheckMessages.length + 0) (cost_squeeze _)
          fun p ↦ ?_).mono ?_
  · rcases p with ⟨lambda, sp'⟩
    exact (cost_roundsCall _ _).bind fun _ ↦ isWeightBound_pure _ _ 0
  · have hsum : ((r.children.zip r.childCounts).map fun c ↦ childWeight c.1).sum =
        ((r.children.zip r.childCounts).map fun c ↦ statementEvaluations c.1.statement).sum +
          ((r.children.zip r.childCounts).map fun c ↦ (Guest.Batch.childCells
            ⟨zeroDigest, c.1.freshClaim, c.1.statement.deferredClaim⟩).length).sum := by
      unfold childWeight
      rw [List.sum_map_add]
    have hle := sum_map_zip_fst_le (fun c : Child ↦ statementEvaluations c.statement) r.children
      r.childCounts
    unfold BatchingRecord.evaluations BatchingRecord.claims
    rw [length_cellsBeforeChallenge, hsum]
    dsimp only
    omega

/-! ## Matrix records -/

theorem length_pairBytes (a b : Common.DigestBytes) : (LeanDa.pairBytes a b).length = 64 := by
  simp [LeanDa.pairBytes]

theorem length_cellBytes (x : LeanDa.Cell) : (LeanDa.cellBytes x).length = 2048 := by
  rw [LeanDa.cellBytes, length_flatMap_const _ 8 length_K_toBytes, List.length_ofFn]

/-- The keyed hash as leanDA's hash. -/
abbrev keyedDaHash (seed : Digest) (x : Bytes) : OracleComp KeccakCalls Common.DigestBytes :=
  Digest.toBytes <$> keyedHashCall seed x

theorem cost_keyedDaHash (seed : Digest) {x : Bytes} {n : ℕ} (h : x.length = n) :
    QueryCostAtMost (keyedDaHash seed x) hashBlocks (keccakBlocks (272 + n)) :=
  isWeightBound_map _ (cost_keyedHashCall_of_length seed h)

theorem cost_merkleRootM (seed : Digest) :
    ∀ (d : ℕ) (f : ℕ → OracleComp KeccakCalls Common.DigestBytes) (c : ℕ),
      (∀ i, QueryCostAtMost (f i) hashBlocks c) →
        QueryCostAtMost (LeanDa.merkleRootMWithHash (keyedDaHash seed) d f) hashBlocks
          (2 ^ d * (c + 3))
  | 0, f, c, hf => (hf 0).mono (by omega)
  | d + 1, f, c, hf => by
    have hup : ∀ i, QueryCostAtMost (LeanDa.upMWithHash (keyedDaHash seed) f i) hashBlocks
        (c + (c + keccakBlocks (272 + 64))) :=
      fun i ↦ (hf _).bind fun a ↦ (hf _).bind fun b ↦ cost_keyedDaHash seed (length_pairBytes a b)
    have h3 : keccakBlocks (272 + 64) = 3 := rfl
    rw [h3] at hup
    exact (cost_merkleRootM seed d _ _ hup).mono (le_of_eq (by ring))

theorem cost_matrixCheck (seed : Digest) (r : MatrixRecord) :
    QueryCostAtMost (r.check seed) hashBlocks r.evaluations := by
  unfold MatrixRecord.check
  have hleaf : ∀ i j, QueryCostAtMost
      (LeanDa.cellLeavesMWithHash (keyedDaHash seed) (LeanDa.cellsOfRows r.matrix.rows) i j)
      hashBlocks 18 := fun i j ↦ cost_keyedDaHash seed (length_cellBytes _)
  have hblob : ∀ i, QueryCostAtMost
      (LeanDa.blobRootMWithHash (keyedDaHash seed) (LeanDa.cellsOfRows r.matrix.rows) i)
      hashBlocks (2 ^ 7 * (18 + 3)) := fun i ↦ cost_merkleRootM seed 7 _ _ (hleaf i)
  have hcommit := cost_merkleRootM seed (LeanDa.logPaddedRowCount r.matrix.rows.length) _ _ hblob
  refine ((cost_membershipChallengeCall seed r.root).bind fun _ ↦ hcommit.bind fun _ ↦
    isWeightBound_pure _ _ 0).mono ?_
  unfold MatrixRecord.evaluations LeanDa.paddedRowCount
  have h18 : keccakBlocks (272 + 2048) = 18 := rfl
  rw [h18]
  nlinarith [Nat.one_le_two_pow (n := LeanDa.logPaddedRowCount r.matrix.rows.length)]

/-! ## Verifier runs -/

section Verifier

variable (guest : LeanIsaProgram)

/-- **The blocks beyond the first** of a call under the keyed answers: none at the IV input, whose
answer is the seed, and none for Keccak-f[1600]. -/
def keyedExtra : KeccakCalls.Domain → ℕ
  | .inl x => if x = ivInput guest then 0 else (272 + x.length) / 136
  | .inr _ => 0

/-- **The weight of a call under the keyed answers**: none at the IV input, the keyed hash's blocks
elsewhere, one for Keccak-f[1600]. -/
def keyedWeight : KeccakCalls.Domain → ℕ
  | .inl x => if x = ivInput guest then 0 else keccakBlocks (272 + x.length)
  | .inr _ => 1

/-- The blocks beyond the first of an opening's keyed hashes: its leaf's, and two a node. -/
def openingExtra (o : Opening) : ℕ := (272 + (o.leaf.flatMap K.toBytes).length) / 136 + 2 * o.path.length

/-- The blocks beyond the first of the keyed hashes of phases of openings. -/
def openingsExtra (os : List (List Opening)) : ℕ := (os.flatten.map openingExtra).sum

theorem extra_hash (x : Bytes) :
    QueryCostAtMost (callKeccak256 x) (keyedExtra guest) ((272 + x.length) / 136) :=
  (isWeightBound_query (spec := KeccakCalls) (keyedExtra guest) (.inl x)).mono (by
    simp only [keyedExtra]; split <;> omega)

theorem extra_perm (st : KeccakState) :
    QueryCostAtMost (callKeccakF1600 st) (keyedExtra guest) 0 :=
  isWeightBound_query (spec := KeccakCalls) (keyedExtra guest) (.inr st)

theorem extra_duplex (sp : Sponge) :
    QueryCostAtMost (duplex callKeccakF1600 sp) (keyedExtra guest) 0 := by
  unfold duplex
  exact ((extra_perm guest _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono le_rfl

theorem extra_squeeze (sp : Sponge) :
    QueryCostAtMost (squeeze callKeccakF1600 sp) (keyedExtra guest) 0 := by
  unfold squeeze
  exact ((extra_duplex guest sp).bind fun _ ↦ isWeightBound_pure _ _ 0).mono le_rfl

theorem extra_absorb (sp : Sponge) (x : E) (tag : ℕ) :
    QueryCostAtMost (Compile.absorb callKeccakF1600 sp x tag) (keyedExtra guest) 0 := by
  unfold Compile.absorb
  split
  · exact ((extra_duplex guest sp).bind fun _ ↦ isWeightBound_pure _ _ 0).mono le_rfl
  · exact ((isWeightBound_pure _ _ 0).bind fun _ ↦ isWeightBound_pure _ _ 0).mono le_rfl

theorem extra_climb :
    ∀ (node : Digest) (q : ℕ) (path : List Digest),
      QueryCostAtMost (climbWithHash callKeccak256 node q path) (keyedExtra guest)
        (2 * path.length)
  | _, _, [] => isWeightBound_pure _ _ _
  | node, q, sib :: path => by
    unfold climbWithHash
    have hnode : ∀ a b : Digest, (272 + (digestBytes a ++ digestBytes b).length) / 136 = 2 :=
      fun a b ↦ by simp [digestBytes_length]
    dsimp only
    split <;>
    · refine (((extra_hash guest _).mono (le_of_eq (hnode _ _))).bind fun parent ↦
        extra_climb parent (q / 2) path).mono ?_
      rw [List.length_cons]
      omega

theorem extra_openOne (root : Digest) (height width q : ℕ) (o : Opening) :
    QueryCostAtMost (openOneWithHash callKeccak256 root height width q o) (keyedExtra guest)
      (openingExtra o) := by
  unfold openOneWithHash
  split
  · exact ((extra_hash guest _).bind fun leaf ↦ (extra_climb guest leaf q o.path).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono (by unfold openingExtra; omega)
  · exact isWeightBound_pure _ _ _

theorem extra_openAll (root : Digest) (height width : ℕ) :
    ∀ (ps : List ℕ) (os : List Opening),
      QueryCostAtMost (openAllWithHash callKeccak256 root height width ps os) (keyedExtra guest)
        (os.map openingExtra).sum
  | [], os => isWeightBound_pure _ _ _
  | _ :: _, [] => isWeightBound_pure _ _ _
  | q :: qs, o :: os => by
    unfold openAllWithHash
    rw [List.map_cons, List.sum_cons]
    refine (extra_openOne guest root height width q o).bind fun b ↦ ?_
    split
    · exact ((extra_openAll root height width qs os).bind fun _ ↦ isWeightBound_pure _ _ 0).mono
        le_rfl
    · exact isWeightBound_pure _ _ _

theorem extra_openPhase (root : Digest) (height width : ℕ) (ps : List ℕ) (phase : List Opening) :
    QueryCostAtMost (openPhaseWithHash callKeccak256 root height width ps phase)
      (keyedExtra guest) (phase.map openingExtra).sum := by
  unfold openPhaseWithHash
  split
  · refine ((extra_openAll guest root height width ps phase).bind
      (b := 0) fun r ↦ ?_).mono le_rfl
    split <;> exact isWeightBound_pure _ _ _
  · exact isWeightBound_pure _ _ _

theorem bind0 {α β : Type} {oa : OracleComp KeccakCalls α} {ob : α → OracleComp KeccakCalls β}
    {w : KeccakCalls.Domain → ℕ} {b : ℕ} (ha : QueryCostAtMost oa w 0)
    (hb : ∀ x, QueryCostAtMost (ob x) w b) : QueryCostAtMost (oa >>= ob) w b :=
  (ha.bind hb).mono (by omega)

theorem extra_run :
    ∀ (p : VerifierProgram Bool) (s : VerifierProgramState),
      QueryCostAtMost (runWithHash callKeccak256 callKeccakF1600 p s) (keyedExtra guest)
        (openingsExtra s.openings)
  | .ret a, s => isWeightBound_pure _ _ _
  | .fail, s => isWeightBound_pure _ _ _
  | .read k, s => by
    unfold runWithHash
    split
    · exact isWeightBound_pure _ _ _
    · exact bind0 (extra_absorb guest _ _ _) fun sp ↦ extra_run (k _) _
  | .sample k, s => by
    unfold runWithHash
    refine bind0 (extra_squeeze guest _) fun r ↦ ?_
    rcases r with ⟨c, sp⟩
    exact extra_run (k c) _
  | .grind bits k, s => by
    unfold runWithHash
    split
    · exact isWeightBound_pure _ _ _
    · refine bind0 (extra_absorb guest _ _ _) fun sp ↦ bind0 (extra_squeeze guest _) fun r ↦ ?_
      rcases r with ⟨c, sp'⟩
      dsimp only
      split
      · exact extra_run k _
      · exact isWeightBound_pure _ _ _
  | .commit height width k, s => by
    unfold runWithHash
    split
    · refine bind0 (extra_absorb guest _ _ _) fun sp ↦ bind0 (extra_absorb guest _ _ _) fun sp' ↦ ?_
      split
      · exact extra_run k _
      · exact isWeightBound_pure _ _ _
    · exact isWeightBound_pure _ _ _
  | .query i ps k, s => by
    unfold runWithHash
    split
    · next root height width phase rest hr ho =>
      have hs : openingsExtra s.openings = (phase.map openingExtra).sum + openingsExtra rest := by
        rw [ho, openingsExtra, openingsExtra, List.flatten_cons, List.map_append, List.sum_append]
      rw [hs]
      refine (extra_openPhase guest root height width ps phase).bind fun r ↦ ?_
      split
      · exact extra_run (k _) _
      · exact isWeightBound_pure _ _ _
    · exact isWeightBound_pure _ _ _

theorem extra_iv :
    QueryCostAtMost (callKeccak256 (ivInput guest)) (keyedExtra guest) 0 :=
  (isWeightBound_query (spec := KeccakCalls) (keyedExtra guest) (.inl (ivInput guest))).mono
    (by simp [keyedExtra])

theorem extra_seed (input : SecondDigest.PublicInput₂) :
    QueryCostAtMost ((SecondDigest.seedOf₂ guest input).run callKeccak256 callKeccakF1600)
      (keyedExtra guest) 0 := by
  simp only [Seed.run, Seed.hsRun, SecondDigest.seedOf₂, SecondDigest.leanVmSeed₂, bind_assoc,
    pure_bind]
  exact bind0 (extra_iv guest) fun d ↦ extra_perm guest _

theorem extra_verifierComp (input : SecondDigest.PublicInput₂) (π : Proof) :
    QueryCostAtMost (verifierComp (SecondDigest.seedOf₂ guest input)
      (SecondDigest.programOf₂ guest input) π)
      (keyedExtra guest) (openingsExtra π.openings) := by
  unfold verifierComp Rom.verify runProofWithHash
  refine bind0 (extra_seed guest input) fun seed ↦ ((extra_run guest _ _).bind
    (b := 0) fun r ↦ ?_).mono (by rfl)
  split <;> exact isWeightBound_pure _ _ _

theorem cost_one_of_isTotalQueryBound {α : Type} :
    ∀ {X : OracleComp KeccakCalls α} {n : ℕ}, IsTotalQueryBound X n →
      QueryCostAtMost X (fun _ ↦ 1) n := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a => intro _ _; trivial
  | query_bind t k ih =>
    intro n h
    rw [isTotalQueryBound_query_bind_iff] at h
    rw [isWeightBound_query_bind_iff]
    exact ⟨h.1, fun u ↦ ih u (h.2 u)⟩

theorem cost_add {α : Type} {u v : KeccakCalls.Domain → ℕ} :
    ∀ {X : OracleComp KeccakCalls α} {n m : ℕ}, QueryCostAtMost X u n →
      QueryCostAtMost X v m → QueryCostAtMost X (fun t ↦ u t + v t) (n + m) := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a => intro _ _ _ _; trivial
  | query_bind t k ih =>
    intro n m hu hv
    rw [isWeightBound_query_bind_iff] at hu hv ⊢
    refine ⟨by omega, fun x ↦ (ih x (hu.2 x) (hv.2 x)).mono (by omega)⟩

/-- The verifier's calls as calls under the keyed answers. -/
def keyedImpl (seed : Digest) : QueryImpl KeccakCalls (OracleComp KeccakCalls)
  | .inl x => keyedAnswerCall guest seed x
  | .inr st => callKeccakF1600 st

theorem length_leafBytes (o : Opening) : (o.leaf.flatMap K.toBytes).length = 8 * o.leaf.length :=
  length_flatMap_const _ 8 length_K_toBytes _

/-- **A run of the verifier with a second public digest under the keyed answers weighs at most
`proofEvaluations`**: leanVM's `12674` calls, each one and the blocks of its keyed hash beyond the
first. -/
theorem cost_verifyKeyed (seed : Digest) (input : SecondDigest.PublicInput₂) (π : Proof) :
    QueryCostAtMost (Rom.verify (keyedAnswerCall guest seed) callKeccakF1600
      (SecondDigest.seedOf₂ guest input) (SecondDigest.programOf₂ guest input) π) hashBlocks
      (proofEvaluations π) := by
  have hsim : Rom.verify (keyedAnswerCall guest seed) callKeccakF1600
      (SecondDigest.seedOf₂ guest input) (SecondDigest.programOf₂ guest input) π =
        simulateQ (keyedImpl guest seed) (verifierComp (SecondDigest.seedOf₂ guest input)
          (SecondDigest.programOf₂ guest input) π) :=
    (simulateQ_verify (keyedImpl guest seed) _ _ _).symm
  rw [hsim]
  have hq := SecondDigest.isTotalQueryBound_leanVm₂ (bytecodeWords guest)
    (publicInputDigest input.first) (publicInputDigest input.second) π
  rw [leanVmQueryBound_eq] at hq
  have hw : QueryCostAtMost (verifierComp (SecondDigest.seedOf₂ guest input)
      (SecondDigest.programOf₂ guest input) π)
      (keyedWeight guest) (12674 + openingsExtra π.openings) :=
    (cost_add (cost_one_of_isTotalQueryBound hq) (extra_verifierComp guest input π)).mono_weight
      fun t ↦ by
        rcases t with x | st
        · simp only [keyedWeight, keyedExtra]
          split <;> simp [keccakBlocks]
        · simp [keyedWeight, keyedExtra]
  refine (isWeightBound_simulateQ (keyedImpl guest seed) (keyedWeight guest) hashBlocks
    (fun t ↦ ?_) hw).mono ?_
  · rcases t with x | st
    · simp only [keyedImpl, keyedWeight, keyedAnswerCall]
      split
      · exact isWeightBound_pure _ _ _
      · exact cost_keyedHashCall seed x
    · exact cost_callKeccakF1600 st
  · unfold proofEvaluations openingsExtra
    refine Nat.add_le_add_left (List.sum_le_sum fun o _ ↦ ?_) _
    unfold openingExtra keccakBlocks
    rw [length_leafBytes]
    omega

end Verifier

/-! ## The records -/

theorem cost_proofCheck (guest : LeanIsaProgram) (seed : Digest) (r : ProofRecords) :
    QueryCostAtMost (ProofRecords.check guest seed r) hashBlocks
      (((ivInput guest :: r.list).map fun x ↦ keccakBlocks (272 + x.length)).sum +
        (r.proofs.map fun p ↦ statementEvaluations p.1 + proofEvaluations p.2.2).sum) := by
  unfold ProofRecords.check
  refine ((cost_mapM _ (fun x ↦ keccakBlocks (272 + x.length)) (fun x ↦ ?_) _).bind fun _ ↦
    (cost_mapM _ (fun p : NodeStatement × ℕ × Proof ↦
        statementEvaluations p.1 + proofEvaluations p.2.2) (fun p ↦ ?_) _).bind
      fun _ ↦ isWeightBound_pure _ _ 0).mono (by omega)
  · unfold keyedAnswerCall
    split
    · exact isWeightBound_pure _ _ _
    · exact cost_keyedHashCall seed x
  · exact (cost_statementDigestCall seed p.1 p.2.1).bind fun d ↦
      cost_verifyKeyed guest seed _ p.2.2

/-- **The check of the records weighs at most `Records.evaluations`.** -/
theorem cost_recordsCheck (G : SaltedGuest) (salt : Salt) (r : Records) :
    QueryCostAtMost (r.check G salt) hashBlocks (r.evaluations G) := by
  unfold Records.check
  refine ((cost_callKeccak256_of_length (n := 32 + (ivInput G.program).length)
    (by simp [digestBytes_length])).bind fun seed ↦
    (cost_mapM _ _ (cost_collisionCheck seed) r.collisions).bind fun _ ↦
    (cost_proofCheck G.program seed r.proofs).bind fun _ ↦
    (cost_mapM _ _ (cost_batchingCheck seed) r.batchings).bind fun _ ↦
    (cost_mapM _ _ (cost_matrixCheck seed) r.matrices).bind fun _ ↦
    isWeightBound_pure _ _ 0).mono ?_
  unfold Records.evaluations
  dsimp only
  omega

/-- **Checking records evaluates Keccak-f[1600] at most `Records.evaluations` times.** -/
theorem recordsCheckWithinEvaluations : RecordsCheckWithinEvaluations :=
  fun G salt r ↦ keccakEvaluations_le (cost_recordsCheck G salt r)

end
end Recursion.Salted

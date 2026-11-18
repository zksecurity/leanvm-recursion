/-
  RecursionStatement.Ideal

  The five games against an ideal permutation: the experiments and one end statement per game,
  in leanVM's random-permutation model.
-/

module

public import RecursionStatement.Generic
public import RecursionStatement.Games
public import LeanVM.Protocol.EndToEnd.Sound.Statements
public import LeanVM.Protocol.Errors

/-!
# The games against an ideal permutation

Each game of `RecursionStatement/Games.lean` is bounded here in leanVM's random-permutation model
(`Rpm.runAdversaryThen`: an adversary with coins querying `π` and `π⁻¹`, then a computation with
Keccak-256 the sponge over `π` and Keccak-f[1600] `π`), for an adversary that outputs a list of
records of the game's kind, with one budget over the adversary's queries and the experiment's, and
no factor in the number of records. The events are the games' components at the answers the
experiment saw, the list of hash inputs the inputs of the Keccak-256 evaluations of the
adversary's own transcript (`transcriptInputs`, as leanVM's extractor reads it):

* `AwarenessWitnessCIRpm`, awareness and witness correlation intractability together, as one bound:
  `Unlisted`, `IncompleteQueryEscape` or `WitnessEscape` at a record, the experiment verifying the
  first `N` records and recording its answers (`coreCheck`);
* `BatchCIRpm`, batching correlation intractability: the bounded batching's event
  (`BoundedBatchFalse`'s), the experiment running the bounded batching program for fewer than `M`
  children (`bound`); and every node of the tree whose decoding's deferred claim holds and one of
  whose child claims is false is such a record at Keccak for `M = 17`, leanVM's guest soundness
  giving every decoded witness at most `16` children (`nodes`);
* `CollisionRpm`, collision resistance, its three parts: `Collision` for a program, the experiment
  hashing its IV input (`listed`), `HasCollisionWith` among a pair of seeded statements'
  candidates, the experiment hashing their inputs (`statements`), and two different DA claims
  with one digest, the experiment hashing their digests' inputs (`daClaims`);
* `MembershipCIRpm`, membership correlation intractability: a record is a DA root and the rows of a
  matrix of the DA shape (`DaShape`), the experiment computing for each of the first `N` the root
  its rows commit to and the challenge of its root (`membershipCheck`), the event that the rows
  commit to the root, pass the membership test at the challenge, and are not all codewords
  (`MembershipBad`) (`bound`); and every node whose matrix opens a claim with the root's challenge
  while some row is not a codeword (`MembershipBadAt`) gives such a record at Keccak (`nodes`).

Hashing an input costs permutation calls by its length; the collision experiments hash only records
whose inputs have at most `b` bytes.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Node LeanVM.Guest.Batch
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## The experiments -/

/-- **Verify every record, keeping the verdicts.** -/
def verifyEach {X : Type} (σ : Seeds X) (P : VerifierProgram Bool) :
    List (X × Proof) → OracleComp KeccakCalls (List Bool)
  | [] => pure []
  | z :: zs => verifierFam σ P z >>= fun b ↦ (fun bs ↦ b :: bs) <$> verifyEach σ P zs

/-- **Hash every input**, keeping the digests. -/
def hashEach : List Bytes → OracleComp KeccakCalls (List Digest)
  | [] => pure []
  | x :: xs => callKeccak256 x >>= fun d ↦ (fun ds ↦ d :: ds) <$> hashEach xs

/-- The answer table of inputs and their digests. -/
def answersOf (xs : List Bytes) (ds : List Digest) : Bytes → Option Digest :=
  fun x ↦ ((xs.zip ds).find? (·.1 = x)).map (·.2)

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

/-- A core event at a record, at the hash answers `H`, the permutation answers `F` and the list
`L`. -/
def CoreEventAt (z : Statement × Proof) (H : Bytes → Option Digest)
    (F : KeccakState → Option KeccakState) (L : List Bytes) : Prop :=
  Unlisted z.1.1 z.1.2 H F L z.2 ∨ IncompleteQueryEscape z.1.1 z.1.2 H F L z.2 ∨
    WitnessEscape z.1.1 z.1.2 H F L z.2

/-- The hash answers the experiment saw: its own, then the adversary's table. -/
def coreViewHash (ℓV : Log) (t : Bytes → Option Digest) : Bytes → Option Digest :=
  fun x ↦ (lookH ℓV x).or (t x)

/-- **The core's experiment**: verify the first `N` records, recording the answers. -/
def coreCheck (N : ℕ) (zs : List (Statement × Proof)) :
    OracleComp KeccakCalls (List Bool × Log) :=
  withLog (verifyEach leanVmSeeds anyProgram (zs.take N))

/-- The answers the list's experiment reads: its hashes, then the transcript's evaluations. -/
def viewAnswers (xs : List Bytes) (ds : List Digest) (T : PermutationTranscript) :
    Bytes → Option Digest :=
  fun x ↦ (answersOf xs ds x).or (lookupEvaluation (keccakEvaluationsOfTranscript T) x)

/-- The first `N` programs whose IV input has at most `b` bytes. -/
def shortPrograms (b N : ℕ) (ps : List LeanIsaProgram) : List LeanIsaProgram :=
  (ps.take N).filter fun p ↦ decide ((ivInput p).length ≤ b)

/-- The six inputs of a pair of seeded statements' candidates. -/
def candidateInputs (r : Digest × NodeStatement × Digest × NodeStatement) : List Bytes :=
  (collisionCandidates r.1 r.2.1 r.2.2.1 r.2.2.2).flatMap fun p ↦ [p.1, p.2]

/-- A pair of seeded statements, the record of a digest collision. -/
abbrev DigestRecord : Type := Digest × NodeStatement × Digest × NodeStatement

/-- The first `N` records whose candidate inputs have at most `b` bytes. -/
def shortRecords (b N : ℕ) (rs : List DigestRecord) : List DigestRecord :=
  (rs.take N).filter fun r ↦ (candidateInputs r).all fun x ↦ decide (x.length ≤ b)

/-- Their candidate inputs. -/
def shortInputs (b N : ℕ) (rs : List DigestRecord) : List Bytes :=
  (shortRecords b N rs).flatMap candidateInputs

/-- A pair of DA claims, the record of a DA claim collision. -/
abbrev DaClaimRecord : Type := DaClaim × DaClaim

/-- The digests' inputs of the first `N` pairs of DA claims (`daClaimPreimage`, `64` bytes each). -/
def daClaimInputs (N : ℕ) (rs : List DaClaimRecord) : List Bytes :=
  (rs.take N).flatMap fun r ↦ [daClaimPreimage r.1, daClaimPreimage r.2]

/-- A DA root and the rows of a matrix, the record of the membership game. -/
abbrev MembershipRecord : Type := Digest × List (List K)

/-- The shape of a DA matrix (`Da.MatrixWitness.Opens`): `1` to `LeanDa.maxRows` rows of
`2 ^ LeanDa.logM` symbols each. -/
def DaShape (rows : List (List K)) : Prop :=
  1 ≤ rows.length ∧ rows.length ≤ LeanDa.maxRows ∧ ∀ row ∈ rows, row.length = 2 ^ LeanDa.logM

instance (rows : List (List K)) : Decidable (DaShape rows) := by
  unfold DaShape
  infer_instance

/-- The first `N` records whose rows have the DA shape. -/
def daRecords (N : ℕ) (rs : List MembershipRecord) : List MembershipRecord :=
  (rs.take N).filter fun r ↦ decide (DaShape r.2)

/-- LeanDA's hash as a call: Keccak-256, its digest as 32 bytes. -/
def daHash (x : Bytes) : OracleComp KeccakCalls Common.DigestBytes :=
  Digest.toBytes <$> callKeccak256 x

/-- The root a record's rows commit to, and the membership challenge of the record's root. -/
def membershipCheckOne (r : MembershipRecord) : OracleComp KeccakCalls (Common.DigestBytes × E) := do
  let root ← LeanDa.commitCellsMWithHash daHash (LeanDa.cellsOfRows r.2)
  let z ← LeanDa.membershipChallengeMWithHash daHash callKeccakF1600 r.1.toBytes
  pure (root, z)

/-- **The membership experiment**: for each of the first `N` records of the DA shape, the root its
rows commit to and the challenge of its root. -/
def membershipCheck (N : ℕ) (rs : List MembershipRecord) :
    OracleComp KeccakCalls (List (Common.DigestBytes × E)) :=
  (daRecords N rs).mapM membershipCheckOne

/-- **A bad membership record** at the experiment's root and challenge `out`: the rows commit to
the record's root, every row is orthogonal to the challenge's dual codeword, and some row is not a
codeword. -/
def MembershipBad (r : MembershipRecord) (out : Common.DigestBytes × E) : Prop :=
  out.1 = r.1.toBytes ∧
    (∀ row ∈ r.2, LeanDa.innerProduct (LeanDa.dualCodewordAt out.2) (fun b ↦ row.getD b 0) = 0) ∧
    ¬ RowsAreCodewords ⟨r.2⟩

/-- The calls of the membership experiment per record: at most `257` per padded row for the
commitment (`2^lpr r` rows of `128` cells, `255` hashes each, and the tree over them), then the
label's hash and two permutation calls. -/
def membershipQueryBound : ℕ := 257 * LeanDa.maxRows + 3

/-- The permutation calls of the membership experiment per record: a cell's `2048` bytes cost `16`,
every other input one; at most `2177` per padded row, and `3`. -/
def membershipPermCalls : ℕ := 2177 * LeanDa.maxRows + 3

/-- The membership test's error: a row that is not a codeword passes at most `2^14 - 1` of the
`2^192` challenges (`LeanDa.card_acceptSet_le`). -/
noncomputable def membershipε : ℝ≥0∞ := (2 ^ 14 - 1) / 2 ^ 192

/-- The collision and prediction term of the membership game: `65 n / 2^256` bounds the
probability that one fresh answer collides with or predicts one of the values a log of fewer than
`n` entries refers to. -/
noncomputable def membershipFailBound (n : ℕ) : ℝ≥0∞ := ((65 * n : ℕ) : ℝ≥0∞) / 2 ^ 256

/-! ## The end statements -/

/-- **Awareness and witness correlation intractability against an ideal permutation.** -/
def AwarenessWitnessCIRpm : Prop :=
  ∀ (B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState)
      (List (Statement × Proof))) (Q : ℕ),
    Common.QueryCostAtMost B Common.permutationCallCost Q → ∀ N : ℕ,
    Pr{let z ← Rpm.runAdversaryThen B (coreCheck N)}[
      ∃ r ∈ z.1.1.take N, CoreEventAt r
        (coreViewHash z.1.2.2 (lookupEvaluation (keccakEvaluationsOfTranscript z.2)))
        (lookF z.1.2.2) (transcriptInputs z.2)] ≤
      (Q + N * leanVmQueryBound : ℕ) * (εLean + failBound leanVmSeeds (Q + N * leanVmQueryBound)) +
        (N * leanVmQueryBound : ℕ) * (((N * leanVmCost : ℕ) : ℝ≥0∞) / 2 ^ 256) +
        rpmError (Q + N * verifierPermCalls)

/-- **Batching correlation intractability against an ideal permutation**, and the tree's nodes as
its records. -/
structure BatchCIRpm : Prop where
  /-- The bounded batching's event against an ideal permutation, for fewer than `M` children. -/
  bound : ∀ (M : ℕ) (bytecode : List K), bytecode.length = 2 ^ Nat.log2 bytecode.length →
    M ≤ 2 ^ 64 - 1 →
    ∀ (B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (List (Unit × Proof)))
      (Q : ℕ), Common.QueryCostAtMost B Common.permutationCallCost Q → ∀ N : ℕ,
    Pr{let z ← Rpm.runAdversaryThen B
        (fun zs ↦ verifyEach batchSeeds (boundedBatchingProgram M bytecode) (zs.take N))}[
      ∃ p ∈ (z.1.1.take N).zip z.1.2, p.2 = true ∧ SomeChildClaimFalse bytecode M p.1.2] ≤
      (Q + N * batchingQueryBound bytecode M : ℕ) *
          (batchε M + failBound batchSeeds (Q + N * batchingQueryBound bytecode M)) +
        rpmError (Q + N * (batchingQueryBound bytecode M * 2 ^ 32))
  /-- Every node of the tree whose decoding's deferred claim holds and one of whose child claims is
  false is a record of the bounded batching for `17` children, at Keccak. -/
  nodes : ∀ (D : Cost.MachineProgram), GuestKnowledgeSoundness D →
    ∀ (L : List Bytes) (d : ℕ) (s : NodeStatement) (π : Proof), ∀ n ∈ extractTree D L d s π,
    ∀ decoding, n.decoding = some decoding →
      decoding.statement.deferredClaim.HoldsWithShape guestBytecode →
      (¬ ∀ c ∈ childClaimsOf decoding.seed decoding.witness,
        c.freshClaim.Holds guestBytecode ∧ c.carriedClaim.HoldsWithShape guestBytecode) →
      BoundedBatchFalse keccakAnswers keccakPermAnswers 17 guestBytecode
        ⟨batchingStream (childClaimsOf decoding.seed decoding.witness)
          decoding.witness.batchingHints, []⟩

/-- **Collision resistance against an ideal permutation**: for the listed inputs and for the
statement digests' candidates. -/
structure CollisionRpm : Prop where
  /-- A collision among a program's IV input and the listed inputs. -/
  listed :
    ∀ (b : ℕ) (B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState)
        (List LeanIsaProgram)) (Q : ℕ),
      Common.QueryCostAtMost B Common.permutationCallCost Q → ∀ N : ℕ,
      Pr{let z ← Rpm.runAdversaryThen B (fun ps ↦ hashEach ((shortPrograms b N ps).map ivInput))}[
        ∃ prog ∈ shortPrograms b N z.1.1,
          Collision prog (viewAnswers ((shortPrograms b N z.1.1).map ivInput) z.1.2 z.2)
            (transcriptInputs z.2)] ≤
        (Q + N : ℕ) * failBound leanVmSeeds (Q + N) + rpmError (Q + N * (b / 136 + 1))
  /-- A collision among a pair of seeded statements' candidates. -/
  statements :
    ∀ (b : ℕ) (B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState)
        (List DigestRecord)) (Q : ℕ),
      Common.QueryCostAtMost B Common.permutationCallCost Q → ∀ N : ℕ,
      Pr{let z ← Rpm.runAdversaryThen B (fun rs ↦ hashEach (shortInputs b N rs))}[
        ∃ r ∈ shortRecords b N z.1.1, HasCollisionWith (answersOf (shortInputs b N z.1.1) z.1.2)
          (collisionCandidates r.1 r.2.1 r.2.2.1 r.2.2.2)] ≤
        (Q + 6 * N : ℕ) * failBound leanVmSeeds (Q + 6 * N) +
          rpmError (Q + 6 * N * (b / 136 + 1))
  /-- Two different DA claims with one digest. -/
  daClaims :
    ∀ (B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState)
        (List DaClaimRecord)) (Q : ℕ),
      Common.QueryCostAtMost B Common.permutationCallCost Q → ∀ N : ℕ,
      Pr{let z ← Rpm.runAdversaryThen B (fun rs ↦ hashEach (daClaimInputs N rs))}[
        ∃ r ∈ z.1.1.take N, daClaimPreimage r.1 ≠ daClaimPreimage r.2 ∧ ∃ d,
          answersOf (daClaimInputs N z.1.1) z.1.2 (daClaimPreimage r.1) = some d ∧
          answersOf (daClaimInputs N z.1.1) z.1.2 (daClaimPreimage r.2) = some d] ≤
        (Q + 2 * N : ℕ) * failBound leanVmSeeds (Q + 2 * N) + rpmError (Q + 2 * N)

/-- **Membership correlation intractability against an ideal permutation**, and the tree's nodes
as its records. -/
structure MembershipCIRpm : Prop where
  /-- A record whose rows commit to its root, pass the test at its root's challenge and are not all
  codewords, against an ideal permutation. -/
  bound :
    ∀ (B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState)
        (List MembershipRecord)) (Q : ℕ),
      Common.QueryCostAtMost B Common.permutationCallCost Q → ∀ N : ℕ,
      Pr{let z ← Rpm.runAdversaryThen B (membershipCheck N)}[
        ∃ p ∈ (daRecords N z.1.1).zip z.1.2, MembershipBad p.1 p.2] ≤
        (Q + N * membershipQueryBound : ℕ) *
            (membershipε + membershipFailBound (Q + N * membershipQueryBound)) +
          rpmError (Q + N * membershipPermCalls)
  /-- Every node with a bad membership challenge gives a record of the DA shape that is bad at
  Keccak. -/
  nodes : ∀ n : TreeNode, MembershipBadAt n → ∃ r : MembershipRecord, DaShape r.2 ∧
    MembershipBad r (LeanDa.commitCells keccakF1600 (LeanDa.cellsOfRows r.2),
      Da.membershipChallengeOf r.1)

end
end Recursion

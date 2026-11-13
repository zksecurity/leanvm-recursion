/-
  RecursionStatement.Ideal

  The four games against an ideal permutation: the experiments and one end statement per game,
  in leanVM's random-permutation model.
-/

module

public import RecursionStatement.Generic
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
* `CollisionRpm`, collision resistance, its two parts: `Collision` for a program, the experiment
  hashing its IV input (`listed`), and `HasCollisionWith` among a pair of seeded statements'
  candidates, the experiment hashing their inputs (`statements`).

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

end
end Recursion

/-
  Recursion.Extractor.NoQuery

  Programs without an opening: the verifier's front, up to the stacked opening's batching
  challenge, and the moves of the WHIR opening other than the query groups.
-/

module

public import Recursion.Extractor.Programs

/-!
# Programs without an opening

A program **has no query node** (`NoQuery`) when every node of it is a read, a challenge, a proof
of work, a commitment, a return or a rejection. The property is closed under `bind`
(`NoQuery.bind`) and under following a history (`NoQuery.after`), so a program without a query node
reaches no opening along any history (`NoQuery.after_ne_query`).

Every phase of the verifier in front of the stacked opening has no query node: the announced sizes,
the stack's commitment, the bus with its GKR walk, the table sumcheck, the public input, the Keccak
reduction with its layers and openings of `q_keccak`, and ring switching; so has the verifier up to
the batching challenge (`noQuery_openingFront`). In the WHIR opening, the first round polynomial,
the fold rounds, a level's commitment, out-of-domain point, answer and proof of work, the positions'
challenges, and after the last level's query group the query intro polynomial, the tail rounds and
the terminal check have no query node either (`noQuery_finFinish`). The only openings of the
verifier are the query groups' (`queryOpenings`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open VerifierProgram

@[expose] public section

/-- **A program without a query node**: every node is a read, a challenge, a proof of work, a
commitment, a return or a rejection. -/
inductive NoQuery {α : Type} : VerifierProgram α → Prop where
  | ret (a : α) : NoQuery (.ret a)
  | fail : NoQuery .fail
  | read {k : E → VerifierProgram α} : (∀ x, NoQuery (k x)) → NoQuery (.read k)
  | sample {k : E → VerifierProgram α} : (∀ c, NoQuery (k c)) → NoQuery (.sample k)
  | grind {b : ℕ} {k : VerifierProgram α} : NoQuery k → NoQuery (.grind b k)
  | commit {ht w : ℕ} {k : VerifierProgram α} : NoQuery k → NoQuery (.commit ht w k)

namespace NoQuery

variable {α β : Type}

theorem bind {p : VerifierProgram α} (hp : NoQuery p) {f : α → VerifierProgram β}
    (hf : ∀ a, NoQuery (f a)) : NoQuery (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | fail => exact .fail
  | read _ ih => exact .read ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih

theorem bindM {p : VerifierProgram α} (hp : NoQuery p) {f : α → VerifierProgram β}
    (hf : ∀ a, NoQuery (f a)) : NoQuery (p >>= f) :=
  hp.bind hf

theorem pure (a : α) : NoQuery (Pure.pure a : VerifierProgram α) := .ret a

/-- Following a history keeps the property. -/
theorem after {p q : VerifierProgram α} (hp : NoQuery p) :
    ∀ {l : List Ev}, p.after l = some q → NoQuery q := by
  intro l
  induction l generalizing p with
  | nil => intro h; simp only [VerifierProgram.after, Option.some.injEq] at h; exact h ▸ hp
  | cons e l ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | read hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih (hk _) h
    | sample hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih (hk _) h
    | grind hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hk h
      · simp at h
    | commit hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hk h
      · simp at h

theorem ne_query {p : VerifierProgram α} (hp : NoQuery p) (i : ℕ) (ps : List ℕ)
    (k : List (List K) → VerifierProgram α) : p ≠ .query i ps k := by
  rintro rfl
  cases hp

/-- **A program without a query node reaches no opening.** -/
theorem after_ne_query {p : VerifierProgram α} (hp : NoQuery p) {l : List Ev} {i : ℕ}
    {ps : List ℕ} {k : List (List K) → VerifierProgram α} : p.after l ≠ some (.query i ps k) :=
  fun h ↦ (hp.after h).ne_query i ps k rfl

end NoQuery

/-! ## The moves -/

theorem noQuery_readScalar : NoQuery readScalar := .read fun x ↦ .ret x

theorem noQuery_readScalars : ∀ n, NoQuery (readScalars n)
  | 0 => .ret _
  | n + 1 => noQuery_readScalar.bindM fun _ ↦ (noQuery_readScalars n).bindM fun _ ↦ .ret _

theorem noQuery_sampleChallenge : NoQuery sampleChallenge := .sample fun c ↦ .ret c

theorem noQuery_sampleChallenges : ∀ n, NoQuery (sampleChallenges n)
  | 0 => .ret _
  | n + 1 => noQuery_sampleChallenge.bindM fun _ ↦ (noQuery_sampleChallenges n).bindM fun _ ↦
      .ret _

theorem noQuery_grindProofOfWork (b : ℕ) : NoQuery (grindProofOfWork b) := by
  unfold grindProofOfWork
  split
  · exact .ret _
  · exact .grind (.ret _)

theorem noQuery_readCommitment (ht w : ℕ) : NoQuery (readCommitment ht w) := .commit (.ret _)

theorem noQuery_require (c : Prop) [Decidable c] : NoQuery (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split
  · exact .ret _
  · exact .fail

theorem noQuery_liftOption {α : Type} (o : Option α) : NoQuery (liftOption o) := by
  cases o
  · exact .fail
  · exact .ret _

theorem noQuery_sumcheckRoundPoly (n : ℕ) (c : E) (e : Option E) :
    NoQuery (sumcheckRoundPoly n c e) := by
  cases e
  · exact noQuery_readScalar.bindM fun _ ↦ (noQuery_readScalars _).bindM fun _ ↦ .ret _
  · exact (noQuery_readScalars _).bindM fun _ ↦ .ret _

theorem noQuery_sumcheck : ∀ (c : E) (n : ℕ) (es : List (Option E)), NoQuery (sumcheck c n es)
  | _, _, [] => .ret _
  | c, n, e :: es => (noQuery_sumcheckRoundPoly n c e).bindM fun _ ↦
      noQuery_sampleChallenge.bindM fun _ ↦ (noQuery_sumcheck _ n es).bindM fun _ ↦ .ret _

theorem noQuery_sampleQueriesAux (d : ℕ) : ∀ fuel rem, NoQuery (sampleQueriesAux d fuel rem)
  | 0, _ => .ret _
  | fuel + 1, rem => by
    unfold sampleQueriesAux
    split
    · exact .ret _
    · exact noQuery_sampleChallenge.bindM fun _ ↦
        (noQuery_sampleQueriesAux d fuel _).bindM fun _ ↦ .ret _

theorem noQuery_sampleQueries (d t : ℕ) : NoQuery (sampleQueries d t) :=
  noQuery_sampleQueriesAux d t t

/-! ## The front -/

theorem noQuery_readAnnouncedSizes (bytecode : List K) :
    NoQuery (readAnnouncedSizes bytecode) :=
  (noQuery_readScalars _).bindM fun _ ↦ (noQuery_require _).bindM fun _ ↦
    (noQuery_require _).bindM fun _ ↦ (noQuery_liftOption _).bindM fun _ ↦
      (noQuery_require _).bindM fun _ ↦ .ret _

theorem noQuery_commitStack (μ R : ℕ) : NoQuery (commitStack μ R) := by
  refine (noQuery_liftOption _).bindM fun config ↦ ?_
  rcases config with _ | ⟨level, _⟩
  · exact .fail
  · exact noQuery_readCommitment _ _

theorem noQuery_gkrStep (step : ℕ) (s : GkrState) : NoQuery (gkrStep step s) :=
  noQuery_sampleChallenge.bindM fun _ ↦ (noQuery_sumcheck _ _ _).bindM fun _ ↦
    (noQuery_readScalars _).bindM fun _ ↦ (noQuery_readScalars _).bindM fun _ ↦
      (noQuery_readScalars _).bindM fun _ ↦ (noQuery_require _).bindM fun _ ↦
        (noQuery_sampleChallenges _).bindM fun _ ↦ .ret _

theorem noQuery_gkrLayers : ∀ (n : ℕ) (s : GkrState), NoQuery (gkrLayers n s)
  | 0, _ => .ret _
  | 1, s => (noQuery_gkrStep 1 s).bindM fun s' ↦ noQuery_gkrLayers 0 s'
  | n + 2, s => by
    unfold gkrLayers
    split
    · exact (noQuery_gkrStep 1 s).bindM fun s' ↦ noQuery_gkrLayers (n + 1) s'
    · exact (noQuery_gkrStep 2 s).bindM fun s' ↦ noQuery_gkrLayers n s'

theorem noQuery_verifyGkrGrandProducts (d : ℕ) : NoQuery (verifyGkrGrandProducts d) :=
  noQuery_readScalar.bindM fun _ ↦ noQuery_readScalar.bindM fun _ ↦
    (noQuery_gkrLayers _ _).bindM fun _ ↦ .ret _

theorem noQuery_verifyBusBalance (layout : Layout) :
    NoQuery (verifyBusBalance computedBytecodeValue layout) :=
  (noQuery_sampleChallenges _).bindM fun _ ↦ noQuery_sampleChallenge.bindM fun _ ↦
    (noQuery_verifyGkrGrandProducts _).bindM fun _ ↦ (noQuery_require _).bindM fun _ ↦
      (noQuery_readScalars _).bindM fun _ ↦ noQuery_readScalar.bindM fun _ ↦
        noQuery_readScalar.bindM fun _ ↦ (NoQuery.ret _).bindM fun _ ↦ .ret _

theorem noQuery_tableTermsClaims (cp fp point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E) (claims : List ColumnClaim),
      NoQuery (tableTermsClaims cp fp point rows cursor final claims)
  | [], _, _, _ => .ret _
  | (_, _, _, _) :: rest, _, _, _ =>
    (noQuery_readScalars _).bindM fun _ ↦ noQuery_tableTermsClaims cp fp point rest _ _ _

theorem noQuery_tablePhaseClaims (layout : Layout) (bus : BusResult) :
    NoQuery (tablePhaseClaims layout bus) :=
  noQuery_sampleChallenge.bindM fun _ ↦
    ((noQuery_sumcheck _ _ _).bindM fun _ ↦ (noQuery_tableTermsClaims _ _ _ _ _ _ _).bindM
      fun _ ↦ (noQuery_require _).bindM fun _ ↦ .ret _).bindM fun _ ↦ .ret _

theorem noQuery_publicInputPhase (layout : Layout) (d : Digest) :
    NoQuery (publicInputPhase layout d) :=
  noQuery_sampleChallenge.bindM fun _ ↦ .ret _

theorem noQuery_keccakPackRounds : ∀ (rs : List E) (v s : E), NoQuery (keccakPackRounds rs v s)
  | [], _, _ => .ret _
  | _ :: rs, _, _ => (noQuery_sumcheckRoundPoly _ _ _).bindM fun _ ↦
      noQuery_sampleChallenge.bindM fun _ ↦ (noQuery_keccakPackRounds rs _ _).bindM fun _ ↦
        .ret _

theorem noQuery_verifyKeccak (logSteps : ℕ) (inst output : List E) :
    NoQuery (verifyKeccak logSteps inst output) := by
  unfold verifyKeccak
  repeat (first
    | exact NoQuery.ret _
    | exact noQuery_readScalar
    | exact noQuery_sampleChallenge
    | exact noQuery_readScalars _
    | exact noQuery_require _
    | exact noQuery_sumcheck _ _ _
    | exact noQuery_sampleChallenges _
    | exact noQuery_keccakPackRounds _ _ _
    | refine NoQuery.bindM ?_ fun _ ↦ ?_)

theorem noQuery_keccakPhaseClaims (layout : Layout) (claims : List ColumnClaim) :
    NoQuery (keccakPhaseClaims layout claims) :=
  (noQuery_require _).bindM fun _ ↦ (noQuery_verifyKeccak _ _ _).bindM fun _ ↦ .ret _

theorem noQuery_ringSwitch (point s : List E) : NoQuery (ringSwitch point s) :=
  (noQuery_sampleChallenges _).bindM fun _ ↦ .ret _

/-- **The verifier up to the batching challenge has no query node**, for a public-input phase
without one. -/
theorem noQuery_openingFront (bytecode : List K)
    {publicPhase : Layout → VerifierProgram (List ColumnClaim)}
    (hp : ∀ layout, NoQuery (publicPhase layout)) :
    NoQuery (openingFront bytecode publicPhase) :=
  (noQuery_readAnnouncedSizes bytecode).bindM fun _ ↦ (noQuery_commitStack _ _).bindM fun _ ↦
    (noQuery_verifyBusBalance _).bindM fun _ ↦ (noQuery_tablePhaseClaims _ _).bindM fun _ ↦
      (hp _).bindM fun _ ↦ (noQuery_keccakPhaseClaims _ _).bindM fun _ ↦
        (noQuery_ringSwitch _ _).bindM fun _ ↦ noQuery_sampleChallenge.bindM fun _ ↦ .ret _

/-! ## The WHIR opening's moves -/

theorem noQuery_foldRoundsT : ∀ (n : ℕ) (s : WhirStateT) (lf : List E),
    NoQuery (foldRoundsT n s lf)
  | 0, _, _ => .ret _
  | n + 1, _, _ => noQuery_sampleChallenge.bindM fun _ ↦
      (noQuery_sumcheckRoundPoly _ _ _).bindM fun _ ↦ noQuery_foldRoundsT n _ _

theorem noQuery_tailRoundsT : ∀ (n : ℕ) (t : E) (quad : List E), NoQuery (tailRoundsT n t quad)
  | 0, _, _ => .ret _
  | n + 1, _, _ => by
    refine noQuery_sampleChallenge.bindM fun _ ↦ ?_
    split
    · exact .ret _
    · exact (noQuery_sumcheckRoundPoly _ _ _).bindM fun _ ↦
        (noQuery_tailRoundsT n _ _).bindM fun _ ↦ .ret _

/-- After the last level's query group, the verifier opens nothing. -/
theorem noQuery_finFinish (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (r : WhirStateT × List E)
    (res : List E) (qs : List ℕ) (lam : E) (rows : List (List K)) :
    NoQuery (finFinish μ ℓ₀ w i r res qs lam rows) :=
  (noQuery_sumcheckRoundPoly _ _ _).bind fun _ ↦ (noQuery_tailRoundsT _ _ _).bind fun _ ↦
    noQuery_require _

end
end Recursion

/-
  Recursion.Rom.Collision

  The two collision events against two random oracles: a collision among the answers of the log
  is a failure of the log, and failure is a birthday bound.
-/

module

public import RecursionStatement.Generic
public import Recursion.Rom.List
public import Recursion.Rom.Hits
public import LeanVM.Protocol.EndToEnd.Sound.Statements

/-!
# Collisions against two random oracles

leanVM's failure event of a log (`Fail`) includes a fresh hash answer equal to an earlier one, so
two different hash inputs of the log with one answer are a failure (`answersInj_lookH`). With no
doom (`noDoom`), leanVM's potential is the failure's indicator and its step bound is
`failBound σ N` (`pot_logStepBelow`): **`failure_rom`**, the log of an adversary then a
computation of `Q` queries in all fails with probability at most `Q · failBound σ Q`, the birthday
bound `5 Q² / 2^256` at leanVM's seeding (`failBound leanVmSeeds`).

* `listCollision_rom`: an adversary outputs programs; the experiment hashes the first `N`
  programs' IV inputs. The probability that for one of them the IV input and the inputs of the
  adversary's own log hold two different inputs with one answer (`Collision`, at the log's answers)
  is at most `(QA + N) · failBound leanVmSeeds (QA + N)`.
* `digestCollision_rom`: an adversary outputs pairs of seeded statements; the experiment hashes
  the candidates' six inputs of the first `N`. The probability that the candidates of one of them
  hold a collision at the log's answers (`HasCollisionWith`) is at most
  `(QA + 6N) · failBound leanVmSeeds (QA + 6N)`.
-/

namespace Recursion.Rom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Node
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-- **The certificate of no doom.** -/
def noDoom (P : VerifierProgram Bool) : Cert P where
  D _ := False
  ε _ := 0
  read _ _ _ h := h.elim
  grind _ _ h := h.elim
  commit _ _ _ _ h := h.elim
  group _ _ _ _ h := h.elim
  final _ _ h := h

/-- **The log fails rarely**: an adversary of `QA` queries then a computation of `QV` queries
leave a failed log with probability at most `(QA + QV) · failBound σ (QA + QV)`. -/
theorem failure_rom {X α β : Type} (σ : Seeds X) (A : OracleComp KeccakCalls α) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) (V : α → OracleComp KeccakCalls β) (QV : ℕ)
    (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    Pr{let w ← (simulateQ loggedRO (A >>= fun a ↦ (fun b ↦ (a, b)) <$> V a)).run []}[
      Fail σ w.2] ≤ (QA + QV : ℕ) * failBound σ (QA + QV) := by
  have h := prEvent_run_loggedRO_le_of_freshStepBelow (QA + QV)
    (pot_logStepBelow (noDoom anyProgram) σ (εmax := 0) (fun _ ↦ by simp [noDoom]) (QA + QV))
    (A >>= fun a ↦ (fun b ↦ (a, b)) <$> V a) (QA + QV)
    (isTotalQueryBound_bind hA fun a ↦ (isQueryBound_map_iff (V a) _ QV _ _).mpr (hV a)) []
    (by simp) (fun _ ℓ ↦ Fail σ ℓ) (fun w _ hf ↦ by simp [pot, hf])
  rw [pot_nil, zero_add, zero_add] at h
  exact h

/-- Two different hash inputs of the log with one answer are a failure. -/
theorem fail_of_two {X : Type} (σ : Seeds X) {ℓ : Log} {x y : Bytes} {d : Digest} (hne : x ≠ y)
    (hx : lookH ℓ x = some d) (hy : lookH ℓ y = some d) : Fail σ ℓ := by
  by_contra hf
  exact hne (answersInj_lookH hf x y d hx hy)

/-- Hash every input; the answers are not kept. -/
def hashAll : List Bytes → OracleComp KeccakCalls Bool
  | [] => pure true
  | x :: xs => callKeccak256 x >>= fun _ ↦ hashAll xs

theorem isTotalQueryBound_hashAll : ∀ xs : List Bytes, IsTotalQueryBound (hashAll xs) xs.length
  | [] => trivial
  | x :: xs => by
    rw [hashAll, List.length_cons, Nat.add_comm]
    exact isTotalQueryBound_bind (isTotalQueryBound_query_bind_iff.mpr ⟨by omega, fun _ ↦ trivial⟩)
      fun _ ↦ isTotalQueryBound_hashAll xs

/-- **The list's collision against two random oracles.** -/
theorem listCollision_rom (A : OracleComp KeccakCalls (List LeanIsaProgram)) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) (N : ℕ) :
    Pr{let w ← logged2 A (fun ps ↦ hashAll ((ps.take N).map ivInput))}[
      ∃ prog ∈ w.1.1.take N, Collision prog (lookH w.2.2) (hIns w.1.2)] ≤
      (QA + N : ℕ) * failBound leanVmSeeds (QA + N) := by
  have hV : ∀ ps : List LeanIsaProgram,
      IsTotalQueryBound (hashAll ((ps.take N).map ivInput)) N := fun ps ↦
    (isTotalQueryBound_hashAll _).mono (by simp)
  have h := failure_rom leanVmSeeds A QA hA _ N hV
  have e : logExperiment A (fun ps ↦ hashAll ((ps.take N).map ivInput)) =
      (simulateQ loggedRO (A >>= fun a ↦ (fun b ↦ (a, b)) <$>
        hashAll ((a.take N).map ivInput))).run [] := rfl
  rw [← e, logExperiment_eq_logged2, prEvent_map] at h
  refine (prEvent_mono _ _ _ fun w ⟨prog, _, x, _, y, _, hne, d, hx, hy⟩ ↦ ?_).trans h
  exact fail_of_two leanVmSeeds hne hx hy

/-- The six inputs of a pair of seeded statements' candidates. -/
def candidateInputs (r : Digest × NodeStatement × Digest × NodeStatement) : List Bytes :=
  (collisionCandidates r.1 r.2.1 r.2.2.1 r.2.2.2).flatMap fun p ↦ [p.1, p.2]

theorem length_candidateInputs (r : Digest × NodeStatement × Digest × NodeStatement) :
    (candidateInputs r).length = 6 := by
  simp [candidateInputs, collisionCandidates]

/-- **The statement digest's collision against two random oracles.** -/
theorem digestCollision_rom (A : OracleComp KeccakCalls
    (List (Digest × NodeStatement × Digest × NodeStatement))) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) (N : ℕ) :
    Pr{let w ← logExperiment A (fun rs ↦ hashAll ((rs.take N).flatMap candidateInputs))}[
      ∃ r ∈ w.1.1.take N,
        HasCollisionWith (lookH w.2) (collisionCandidates r.1 r.2.1 r.2.2.1 r.2.2.2)] ≤
      (QA + 6 * N : ℕ) * failBound leanVmSeeds (QA + 6 * N) := by
  have hV : ∀ rs : List (Digest × NodeStatement × Digest × NodeStatement),
      IsTotalQueryBound (hashAll ((rs.take N).flatMap candidateInputs)) (6 * N) := fun rs ↦ by
    refine (isTotalQueryBound_hashAll _).mono ?_
    rw [List.length_flatMap]
    calc ((rs.take N).map fun r ↦ (candidateInputs r).length).sum
        = ((rs.take N).map fun _ ↦ 6).sum := by simp [length_candidateInputs]
      _ = (rs.take N).length * 6 := by simp
      _ ≤ 6 * N := by have := List.length_take_le N rs; omega
  have h := failure_rom leanVmSeeds A QA hA _ (6 * N) hV
  refine (prEvent_mono _ _ _ fun w ⟨r, _, p, _, hne, d, hx, hy⟩ ↦ ?_).trans h
  exact fail_of_two leanVmSeeds hne hx hy

end
end Recursion.Rom

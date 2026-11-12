/-
  Recursion.Rpm.DigestCollision

  The statement digest's collision in the random-permutation model, for a list of pairs of seeded
  statements.
-/

import Recursion.Rpm.Hashes
import Recursion.Rom.Collision

/-!
# The statement digest's collision in the random-permutation model

An adversary with coins, querying `π` and `π⁻¹` at most `Q` times, outputs pairs of seeded
statements; the experiment hashes, with Keccak-256 the sponge over `π`, the six candidate inputs
(`collisionCandidates`) of the first `N` pairs whose inputs have at most `b` bytes each, and keeps
the digests. **`digestCollision_rpm`**: the probability that the candidates of one of them hold a
collision at those answers (`HasCollisionWith (answersOf …)`, the tree's `DigestCollisionAtWith`
at the experiment's answers) is at most

  `(Q + 6N) · failBound leanVmSeeds (Q + 6N) + rpmError (Q + 6N · (b / 136 + 1))`,

that is `5 (Q + 6N)² · 2^-256 + (Q + 6N (b/136 + 1))² · 2^-508`. The input length is the hashing's
cost in permutation calls, which the transfer counts: statements without a bound on their claim
lists have no bound on it.
-/

namespace Recursion.Rpm

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Rpm LeanVM.Node Recursion.Rom
open OracleComp OracleSpec
open scoped ENNReal

/-- A pair of seeded statements, the record of a digest collision. -/
abbrev DigestRecord : Type := Digest × NodeStatement × Digest × NodeStatement

/-- The first `N` records whose candidate inputs have at most `b` bytes. -/
def shortRecords (b N : ℕ) (rs : List DigestRecord) : List DigestRecord :=
  (rs.take N).filter fun r ↦ (candidateInputs r).all fun x ↦ decide (x.length ≤ b)

/-- Their candidate inputs. -/
def shortInputs (b N : ℕ) (rs : List DigestRecord) : List Bytes :=
  (shortRecords b N rs).flatMap candidateInputs

theorem length_shortInputs_le (b N : ℕ) (rs : List DigestRecord) :
    (shortInputs b N rs).length ≤ 6 * N := by
  rw [shortInputs, List.length_flatMap]
  calc ((shortRecords b N rs).map fun r ↦ (candidateInputs r).length).sum
      = ((shortRecords b N rs).map fun _ ↦ 6).sum := by simp [length_candidateInputs]
    _ = (shortRecords b N rs).length * 6 := by simp
    _ ≤ 6 * N := by
      have h : (shortRecords b N rs).length ≤ N :=
        (List.length_filter_le _ _).trans (List.length_take_le N rs)
      omega

theorem short_shortInputs (b N : ℕ) (rs : List DigestRecord) :
    ∀ x ∈ shortInputs b N rs, x.length ≤ b := by
  intro x hx
  obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
  have := (List.mem_filter.mp hr).2
  simp only [List.all_eq_true, decide_eq_true_eq] at this
  exact this x hx

/-- **The statement digest's collision for a list of records in the random-permutation model.** -/
theorem digestCollision_rpm (b : ℕ)
    (B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (List DigestRecord))
    (Q : ℕ) (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) (N : ℕ) :
    Pr{let z ← runAdversaryThen B (fun rs ↦ hashEach (shortInputs b N rs))}[
      ∃ r ∈ shortRecords b N z.1.1, HasCollisionWith (answersOf (shortInputs b N z.1.1) z.1.2)
        (collisionCandidates r.1 r.2.1 r.2.2.1 r.2.2.2)] ≤
      (Q + 6 * N : ℕ) * failBound leanVmSeeds (Q + 6 * N) +
        rpmError (Q + 6 * N * (b / 136 + 1)) := by
  set V := fun rs : List DigestRecord ↦ hashEach (shortInputs b N rs)
  set E := fun z : List DigestRecord × List Digest ↦
    ∃ r ∈ shortRecords b N z.1, HasCollisionWith (answersOf (shortInputs b N z.1) z.2)
      (collisionCandidates r.1 r.2.1 r.2.2.1 r.2.2.2)
  obtain ⟨A, hA, h1⟩ := rpmRun_le_det hB V E
  have hcost : ∀ rs, Common.QueryCostAtMost (V rs) hashBlocks (6 * N * (b / 136 + 1)) :=
    fun rs ↦ (cost_hashEach b _ (short_shortInputs b N rs)).mono
      (Nat.mul_le_mul_right _ (length_shortInputs_le b N rs))
  obtain ⟨A', hA', h2⟩ := detRun_le_rom A V (fun rs ↦ duplexVm_hashEach _) hA hcost E
  have hq : ∀ rs, IsTotalQueryBound (V rs) (6 * N) := fun rs ↦
    (isTotalQueryBound_hashEach _).mono (length_shortInputs_le b N rs)
  have h3 := romStep_le_logged A' V E (fun _ ℓ ↦ Fail leanVmSeeds ℓ)
    (fun rs ds ℓ hl ⟨_, _, p, _, hne, d, hx, hy⟩ ↦
      fail_of_two leanVmSeeds hne (lookH_of_answersOf hl hx) (lookH_of_answersOf hl hy))
  have h4 := failure_rom leanVmSeeds A' Q hA' V (6 * N) hq
  exact h1.trans (h2.trans (add_le_add (h3.trans h4) le_rfl))

end Recursion.Rpm

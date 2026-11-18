/-
  Recursion.Rpm.DaClaimCollision

  The DA claims' collision in the random-permutation model, for a list of pairs of DA claims.
-/

import Recursion.Rpm.Hashes
import Recursion.Rom.Collision

/-!
# The DA claims' collision in the random-permutation model

An adversary with coins, querying `π` and `π⁻¹` at most `Q` times, outputs pairs of DA claims; the
experiment hashes, with Keccak-256 the sponge over `π`, the digests' inputs of the first `N` pairs
(`daClaimInputs`, `64` bytes each, one permutation call each), and keeps the digests.
**`daClaimCollision_rpm`**: the probability that the two claims of one pair are different with one
digest at those answers is at most

  `(Q + 2N) · failBound leanVmSeeds (Q + 2N) + rpmError (Q + 2N)`,

that is `5 (Q + 2N)² · 2^-256 + (Q + 2N)² · 2^-508`.
-/

namespace Recursion.Rpm

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Rpm LeanVM.Node Recursion.Rom
open OracleComp OracleSpec
open scoped ENNReal

theorem length_daClaimPreimage (c : DaClaim) : (daClaimPreimage c).length = 64 := by
  have h : (E.toBytes c.membershipChallenge).length = 24 := rfl
  simp [daClaimPreimage, digestBytes_length, h]

theorem length_daClaimInputs_le (N : ℕ) (rs : List DaClaimRecord) :
    (daClaimInputs N rs).length ≤ 2 * N := by
  rw [daClaimInputs, List.length_flatMap]
  have h : (rs.take N).length ≤ N := List.length_take_le N rs
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

theorem short_daClaimInputs (N : ℕ) (rs : List DaClaimRecord) :
    ∀ x ∈ daClaimInputs N rs, x.length ≤ 64 := by
  intro x hx
  obtain ⟨r, -, hx⟩ := List.mem_flatMap.mp hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact (length_daClaimPreimage _).le

/-- **The DA claims' collision for a list of pairs in the random-permutation model.** -/
theorem daClaimCollision_rpm
    (B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (List DaClaimRecord))
    (Q : ℕ) (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) (N : ℕ) :
    Pr{let z ← runAdversaryThen B (fun rs ↦ hashEach (daClaimInputs N rs))}[
      ∃ r ∈ z.1.1.take N, daClaimPreimage r.1 ≠ daClaimPreimage r.2 ∧ ∃ d,
        answersOf (daClaimInputs N z.1.1) z.1.2 (daClaimPreimage r.1) = some d ∧
        answersOf (daClaimInputs N z.1.1) z.1.2 (daClaimPreimage r.2) = some d] ≤
      (Q + 2 * N : ℕ) * failBound leanVmSeeds (Q + 2 * N) + rpmError (Q + 2 * N) := by
  set V := fun rs : List DaClaimRecord ↦ hashEach (daClaimInputs N rs)
  set E := fun z : List DaClaimRecord × List Digest ↦
    ∃ r ∈ z.1.take N, daClaimPreimage r.1 ≠ daClaimPreimage r.2 ∧ ∃ d,
      answersOf (daClaimInputs N z.1) z.2 (daClaimPreimage r.1) = some d ∧
      answersOf (daClaimInputs N z.1) z.2 (daClaimPreimage r.2) = some d
  obtain ⟨A, hA, h1⟩ := rpmRun_le_det hB V E
  have hcost : ∀ rs, Common.QueryCostAtMost (V rs) hashBlocks (2 * N) := fun rs ↦
    (cost_hashEach 64 _ (short_daClaimInputs N rs)).mono
      (by have := length_daClaimInputs_le N rs; norm_num; omega)
  obtain ⟨A', hA', h2⟩ := detRun_le_rom A V (fun rs ↦ duplexVm_hashEach _) hA hcost E
  have hq : ∀ rs, IsTotalQueryBound (V rs) (2 * N) := fun rs ↦
    (isTotalQueryBound_hashEach _).mono (length_daClaimInputs_le N rs)
  have h3 := romStep_le_logged A' V E (fun _ ℓ ↦ Fail leanVmSeeds ℓ)
    (fun rs ds ℓ hl ⟨_, _, hne, d, hx, hy⟩ ↦
      fail_of_two leanVmSeeds hne (lookH_of_answersOf hl hx) (lookH_of_answersOf hl hy))
  have h4 := failure_rom leanVmSeeds A' Q hA' V (2 * N) hq
  exact h1.trans (h2.trans (add_le_add (h3.trans h4) le_rfl))

end Recursion.Rpm

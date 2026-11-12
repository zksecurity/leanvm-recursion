/-
  Recursion.Rpm.Batching

  The batching for a list of proofs in the random-permutation model.
-/

import Recursion.Rpm.Bridge
import Recursion.Rom.Batching
import LeanVM.Guest.Batch.Rpm

/-!
# The batching in the random-permutation model, for a list

An adversary with coins, querying `π` and `π⁻¹` at most `Q` times, outputs a list of batching
proofs; the experiment (`Rpm.runAdversaryThen`, Keccak-256 the sponge over `π`, Keccak-f[1600] `π`)
verifies the first `N` with the bounded batching program and keeps the verdicts. **`batching_rpm`**:
the probability that one of them is accepted with a false child claim among fewer than `M` children
(`SomeChildClaimFalse`) is at most

  `(Q + N · QB) · (batchε M + failBound batchSeeds (Q + N · QB)) + rpmError (Q + N · QB · 2^32)`,

`QB = batchingQueryBound bytecode M`: leanVM's `batch_rpm` at one budget over every proof. The
proof is leanVM's: coins do not help (`rpmRun_le_det`), the transfer to two random oracles
(`detRun_le_rom`) with the list verifier's discipline and cost (`duplexVm_verifyEach`,
`cost_verifyEach`), then the list's random-oracle bound (`romSound_any`) through the ordered log
(`romStep_le_logged`).
-/

namespace Recursion.Rpm

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Rpm LeanVM.Guest.Batch Recursion.Rom
open OracleComp OracleSpec
open scoped ENNReal

/-- **The batching for a list of proofs in the random-permutation model.** -/
theorem batching_rpm {M : ℕ} {bytecode : List K}
    (hb : bytecode.length = 2 ^ Nat.log2 bytecode.length) (hM : M ≤ 2 ^ 64 - 1)
    (B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (List (Unit × Proof)))
    (Q : ℕ) (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) (N : ℕ) :
    Pr{let z ← runAdversaryThen B
        (fun zs ↦ verifyEach batchSeeds (boundedBatchingProgram M bytecode) (zs.take N))}[
      ∃ p ∈ (z.1.1.take N).zip z.1.2, p.2 = true ∧ SomeChildClaimFalse bytecode M p.1.2] ≤
      (Q + N * batchingQueryBound bytecode M : ℕ) *
          (batchε M + failBound batchSeeds (Q + N * batchingQueryBound bytecode M)) +
        rpmError (Q + N * (batchingQueryBound bytecode M * 2 ^ 32)) := by
  set P := boundedBatchingProgram M bytecode
  set V := fun zs : List (Unit × Proof) ↦ verifyEach batchSeeds P (zs.take N)
  set E := fun z : List (Unit × Proof) × List Bool ↦
    ∃ p ∈ (z.1.take N).zip z.2, p.2 = true ∧ SomeChildClaimFalse bytecode M p.1.2
  obtain ⟨A, hA, h1⟩ := rpmRun_le_det hB V E
  have hcost : ∀ zs, Common.QueryCostAtMost (V zs) hashBlocks
      (N * (batchingQueryBound bytecode M * 2 ^ 32)) := fun zs ↦
    (cost_verifyEach batchSeeds P (isWeightBound_batch M bytecode) _).mono
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))
  obtain ⟨A', hA', h2⟩ := detRun_le_rom A V (fun zs ↦ duplexVm_verifyEach batchSeeds P
    (duplexVm_batch M bytecode) _) hA hcost E
  have hq : ∀ zs, IsTotalQueryBound (V zs) (N * batchingQueryBound bytecode M) := fun zs ↦
    (isTotalQueryBound_verifyEach batchSeeds P (isTotalQueryBound_batchFam M bytecode) _).mono
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))
  have h3 := romStep_le_logged A' V E
    (fun zs ℓ ↦ ∃ z ∈ zs.take N, AcceptedWith batchSeeds P
      (fun z _ ↦ SomeChildClaimFalse bytecode M z.2) z ℓ)
    (fun zs bs ℓ hl ⟨p, hp, ht, hf⟩ ↦
      ⟨p.1, (List.of_mem_zip hp).1, verify_of_verifyEach batchSeeds P ℓ _ bs hl p hp ht, hf⟩)
  have h4 := romSound_any P (batchCert hb hM) batchSeeds (fun _ ↦ rootOk_batch M bytecode)
    (batchε M) (batchε_lt_one hM) (batchCert_bound hb hM) A' Q hA' V
    (N * batchingQueryBound bytecode M) hq N _ fun _ _ _ hv hf ↦ doomed_of_falseChildren hb hM hv hf
  exact h1.trans (h2.trans (add_le_add (h3.trans h4) le_rfl))
where
  /-- `2 max(M, 1) / |E| < 1` for `M < 2^64`. -/
  batchε_lt_one {M : ℕ} (hM : M ≤ 2 ^ 64 - 1) : batchε M < 1 := by
    rw [batchε_eq_pow]
    have h1 : ((max M 1 : ℕ) : ℝ≥0∞) ≤ 2 ^ 64 := by
      exact_mod_cast (max_le (by omega) (by norm_num) : max M 1 ≤ 2 ^ 64)
    calc ((max M 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 191 ≤ 2 ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 191 := by gcongr
      _ < 1 := by
        rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_lt_iff (by simp) (by simp), one_mul]
        exact_mod_cast (Nat.pow_lt_pow_right (by norm_num) (by norm_num) : (2 : ℕ) ^ 64 < 2 ^ 191)

end Recursion.Rpm

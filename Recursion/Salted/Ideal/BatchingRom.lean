/-
  Recursion.Salted.Ideal.BatchingRom

  The salted batching game against two random functions.
-/

module

public import Recursion.Salted.Ideal.BatchingRun
public import Recursion.Rom.List
public import LeanVM.Protocol.EndToEnd.Front.LayoutInstance

/-!
# The batching against two random functions

`romSound_exists` is leanVM's random-oracle theorem, through its potential (`pot_logStepBelow`,
`final_ineq`), for an event that names no record: on the final log of a run of at most `N`
queries, some statement and proof are accepted by their seeded verifier with every query answered
by the log while an event implying doom holds of them. Its bound is leanVM's,
`N · (εmax + failBound σ N)`.

**`prob_winsBatching_le`**: a won batching game at the answers of the log is such an acceptance
of the program that accepts on a bad batching challenge (`accepted_of_winsBatching`), whose
certificate's escape bounds are at most `batchε 17` (`badCert_bound`), with doom from the reads of
the children on (`doomed_of_shaped`), at the salted batching's seedings, which have no hash step
(`failBound` `5N/2^256`). So it has probability at most `N · (batchε 17 + 5N/2^256)`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Rom LeanVM.Node LeanVM.Guest.Batch
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-- **leanVM's random-oracle theorem for an acceptance of any statement and proof**: on the final
log of a run of at most `N` queries, the probability that some statement and proof are accepted
by their seeded verifier with every query answered by the log while `bad` holds of them is at most
`N · (εmax + failBound σ N)`, if `bad` on such a record implies, without failure, doom on its
extracted history. -/
theorem romSound_exists {X α : Type} (P : VerifierProgram Bool) (C : Cert P) (σ : Seeds X)
    (hroot : ∀ x, RootOk P (σ.root x)) (εmax : ℝ≥0∞) (hεlt : εmax < 1)
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax)
    (Y : OracleComp KeccakCalls α) (N : ℕ) (hY : IsTotalQueryBound Y N)
    (bad : X × Proof → Log → Prop)
    (hbad : ∀ z ℓ, ¬ Fail σ ℓ →
      verify (lookH ℓ) (lookF ℓ) (σ.seed z.1) (nodeAt P (σ.root z.1)) z.2 = some true →
        bad z ℓ → Doomed C σ z (cacheOf ℓ)) :
    Pr{let w ← (simulateQ loggedRO Y).run []}[∃ z, Rom.AcceptedWith σ P bad z w.2] ≤
      N * (εmax + failBound σ N) := by
  have hε1 : ∀ h, grindBits h = 0 → C.ε h < 1 := fun h hg ↦ by
    have := hε h
    rw [hg, Nat.zero_min, pow_zero, one_mul] at this
    exact this.trans_lt hεlt
  have hb := prEvent_run_loggedRO_le_of_freshStepBelow N (pot_logStepBelow C σ hε N) Y N hY []
    (by simp) (fun _ ℓ ↦ ∃ z, Rom.AcceptedWith σ P bad z ℓ) (fun w _ ⟨z, hv, hz⟩ ↦ by
      by_cases hf : Fail σ w.2
      · simp only [pot, hf, ↓reduceIte, le_refl]
      · exact final_ineq C hf hε1 (hroot _) hv (hbad z w.2 hf hv hz))
  rw [pot_nil, zero_add] at hb
  exact hb

/-- The guest's bytecode has a power of two words. -/
theorem bytecode_pow (G : SaltedGuest) :
    G.bytecode.length = 2 ^ Nat.log2 G.bytecode.length := by
  rw [SaltedGuest.bytecode, LeanVM.Protocol.EndToEnd.Front.length_bytecodeWords, Nat.log2_two_pow]

theorem batchε_lt_one : batchε 17 < 1 := by
  rw [batchε_eq_pow]
  calc ((max 17 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 191 ≤ 2 ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 191 := by
        gcongr
        norm_num
    _ < 1 := by
      rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_lt_iff (by simp) (by simp), one_mul]
      exact_mod_cast (Nat.pow_lt_pow_right (by norm_num) (by norm_num) : (2 : ℕ) ^ 64 < 2 ^ 191)

/-- The failure term of the salted batching's seedings: `5N/2^256`. -/
theorem failBound_saltedBatchSeeds (N : ℕ) :
    failBound saltedBatchSeeds N = ((5 * N : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  simp [failBound, saltedBatchSeeds]

/-- **The salted batching game against two random functions**: on the final log of a run of at
most `N` queries, the game is won at the log's answers with probability at most
`N · (batchε 17 + 5N/2^256)`. -/
theorem prob_winsBatching_le {α : Type} (G : SaltedGuest) (salt : Salt)
    (records : α → List BatchingRecord) (Y : OracleComp KeccakCalls α) (N : ℕ)
    (hY : IsTotalQueryBound Y N) :
    Pr{let w ← (simulateQ loggedRO Y).run []}[
      WinsBatchingWith (lookH w.2) (lookF w.2) G salt (records w.1)] ≤
      N * (batchε 17 + ((5 * N : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hM : (17 : ℕ) ≤ 2 ^ 64 - 1 := by norm_num
  have hb := bytecode_pow G
  rw [← failBound_saltedBatchSeeds]
  refine (prEvent_mono _ _ _ fun w hw ↦ ?_).trans
    (romSound_exists (badBatchingProgram 17 G.bytecode) (badCert hb hM) saltedBatchSeeds
      (fun _ ↦ rootOk_badBatching 17 G.bytecode) (batchε 17) batchε_lt_one (badCert_bound hb hM)
      Y N hY (fun z _ ↦ ShapedStream G.bytecode 17 z.2)
      fun _ _ _ hv hs ↦ doomed_of_shaped hb hM hv hs)
  obtain ⟨z, hv, hs⟩ := accepted_of_winsBatching hw
  exact ⟨z, hv, hs⟩

end
end Recursion.Salted

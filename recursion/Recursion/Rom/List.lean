/-
  Recursion.Rom.List

  leanVM's random-oracle theorem for a list of records: one budget over the adversary's queries
  and every record's verification, no factor in the number of records.
-/

module

public import LeanVM.Protocol.Compile.Rom.Sound

/-!
# The random-oracle theorem for a list of records

leanVM's `Compile.Rom.romSound_log` bounds, for an adversary that outputs one statement and one
proof, the probability that the verifier accepts while the run's extracted history is doomed. Its
potential (`pot`) already reads every statement of the family at once: it sums the escape
probabilities of every group the log has started from a doomed boundary, of any statement, and
`final_ineq` makes it `1` on any final log on which any statement's seeded verifier accepts a
proof whose extracted history is doomed. Only the experiment is of one record.

Here the adversary outputs a list of records, and the experiment verifies the first `N` of them
in turn (`verifyAll`), so the verifier makes at most `N · QV` queries. `romSound_list`: the
probability that some of the `N` records is accepted, with every query answered by the final log,
while an event of the log implying doom holds of it, is at most
`(QA + N · QV) · (εmax + failBound σ (QA + N · QV))`: leanVM's bound at the total budget.
`failure_list` is the same engine with no doom, for the failure event alone.
-/

namespace Recursion.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

variable {X : Type}

/-- **Verify every record**, in order; the verdicts are not kept. -/
def verifyAll (σ : Seeds X) (P : VerifierProgram Bool) : List (X × Proof) → OracleComp KeccakCalls Bool
  | [] => pure true
  | z :: zs => verifierFam σ P z >>= fun _ ↦ verifyAll σ P zs

theorem isTotalQueryBound_pure_true (n : ℕ) :
    IsTotalQueryBound (pure true : OracleComp KeccakCalls Bool) n :=
  trivial

/-- Verifying `n` records costs at most `n` verifications. -/
theorem isTotalQueryBound_verifyAll (σ : Seeds X) (P : VerifierProgram Bool) {QV : ℕ}
    (hV : ∀ z, IsTotalQueryBound (verifierFam σ P z) QV) :
    ∀ zs : List (X × Proof), IsTotalQueryBound (verifyAll σ P zs) (zs.length * QV)
  | [] => isTotalQueryBound_pure_true _
  | z :: zs => by
    rw [verifyAll, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact isTotalQueryBound_bind (hV z) fun _ ↦ isTotalQueryBound_verifyAll σ P hV zs

/-- The first `N` records cost at most `N` verifications. -/
theorem isTotalQueryBound_verifyAll_take (σ : Seeds X) (P : VerifierProgram Bool) {QV : ℕ}
    (hV : ∀ z, IsTotalQueryBound (verifierFam σ P z) QV) (N : ℕ) (zs : List (X × Proof)) :
    IsTotalQueryBound (verifyAll σ P (zs.take N)) (N * QV) :=
  (isTotalQueryBound_verifyAll σ P hV _).mono
    (Nat.mul_le_mul_right _ (List.length_take_le _ _))

/-- The record accepted with every query answered by the log, with the event of the log. -/
def AcceptedWith (σ : Seeds X) (P : VerifierProgram Bool) (bad : X × Proof → Log → Prop)
    (z : X × Proof) (ℓ : Log) : Prop :=
  verify (lookH ℓ) (lookF ℓ) (σ.seed z.1) (nodeAt P (σ.root z.1)) z.2 = some true ∧ bad z ℓ

/-- **leanVM's random-oracle theorem for a list of records, any experiment**: an adversary of `QA`
queries outputs a list of records, then any computation of `QV` queries runs on it; the
probability that one of the first `N` records is accepted by its seeded verifier with every query
answered by the final log while `bad` holds of it is at most `(QA + QV) · (εmax + failBound σ
(QA + QV))`, if `bad` on such a record implies, without failure, doom on its extracted history. -/
theorem romSound_any {β : Type} (P : VerifierProgram Bool) (C : Cert P) (σ : Seeds X)
    (hroot : ∀ x, RootOk P (σ.root x)) (εmax : ℝ≥0∞) (hεlt : εmax < 1)
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax)
    (A : OracleComp KeccakCalls (List (X × Proof))) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (V : List (X × Proof) → OracleComp KeccakCalls β) (QV : ℕ)
    (hV : ∀ zs, IsTotalQueryBound (V zs) QV) (N : ℕ) (bad : X × Proof → Log → Prop)
    (hbad : ∀ z ℓ, ¬ Fail σ ℓ →
      verify (lookH ℓ) (lookF ℓ) (σ.seed z.1) (nodeAt P (σ.root z.1)) z.2 = some true →
        bad z ℓ → Doomed C σ z (cacheOf ℓ)) :
    Pr{let w ← (simulateQ loggedRO (A >>= fun zs ↦ (fun b ↦ (zs, b)) <$> V zs)).run []}[
      ∃ z ∈ w.1.1.take N, AcceptedWith σ P bad z w.2] ≤
      (QA + QV : ℕ) * (εmax + failBound σ (QA + QV)) := by
  have hε1 : ∀ h, grindBits h = 0 → C.ε h < 1 := fun h hg ↦ by
    have := hε h
    rw [hg, Nat.zero_min, pow_zero, one_mul] at this
    exact this.trans_lt hεlt
  have hb := prEvent_run_loggedRO_le_of_freshStepBelow (QA + QV)
    (pot_logStepBelow C σ hε _) (A >>= fun zs ↦ (fun b ↦ (zs, b)) <$> V zs) (QA + QV)
    (isTotalQueryBound_bind hA fun zs ↦ (isQueryBound_map_iff (V zs) _ QV _ _).mpr (hV zs)) []
    (by simp) (fun (r : List (X × Proof) × β) ℓ ↦ ∃ z ∈ r.1.take N, AcceptedWith σ P bad z ℓ)
    (fun w _ ⟨z, _, hv, hz⟩ ↦ by
      by_cases hf : Fail σ w.2
      · simp only [pot, hf, ↓reduceIte, le_refl]
      · exact final_ineq C hf hε1 (hroot _) hv (hbad z w.2 hf hv hz))
  rw [pot_nil, zero_add] at hb
  exact hb

/-- **leanVM's random-oracle theorem for a list of records.** For a verifier program with a doom
certificate and a family of seedings, an adversary of at most `QA` queries that outputs a list of
records, and the experiment verifying its first `N` records: the probability that one of them is
accepted by its seeded verifier with every query answered by the final log while `bad` holds of
it is at most `(QA + N · QV) · (εmax + failBound σ (QA + N · QV))`, if `bad` on such a record
implies, without failure, that a boundary of its extracted history is doomed. -/
theorem romSound_list (P : VerifierProgram Bool) (C : Cert P) (σ : Seeds X)
    (hroot : ∀ x, RootOk P (σ.root x)) (εmax : ℝ≥0∞)
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax)
    (A : OracleComp KeccakCalls (List (X × Proof))) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (QV : ℕ) (hV : ∀ z, IsTotalQueryBound (verifierFam σ P z) QV) (N : ℕ)
    (bad : X × Proof → Log → Prop)
    (hbad : ∀ z ℓ, ¬ Fail σ ℓ →
      verify (lookH ℓ) (lookF ℓ) (σ.seed z.1) (nodeAt P (σ.root z.1)) z.2 = some true →
        bad z ℓ → Doomed C σ z (cacheOf ℓ)) :
    Pr{let w ← logExperiment A (fun zs ↦ verifyAll σ P (zs.take N))}[
      ∃ z ∈ w.1.1.take N, AcceptedWith σ P bad z w.2] ≤
      (QA + N * QV : ℕ) * (εmax + failBound σ (QA + N * QV)) := by
  have hV' := isTotalQueryBound_verifyAll_take σ P hV N
  by_cases hlt : εmax < 1
  · have hε1 : ∀ h, grindBits h = 0 → C.ε h < 1 := fun h hg ↦ by
      have := hε h
      rw [hg, Nat.zero_min, pow_zero, one_mul] at this
      exact this.trans_lt hlt
    have hb := prEvent_run_loggedRO_le_of_freshStepBelow (QA + N * QV)
      (pot_logStepBelow C σ hε _)
      (A >>= fun zs ↦ (fun b ↦ (zs, b)) <$> verifyAll σ P (zs.take N)) (QA + N * QV)
      (isTotalQueryBound_bind hA fun zs ↦
        (isQueryBound_map_iff (verifyAll σ P (zs.take N)) _ (N * QV) _ _).mpr (hV' zs)) []
      (by simp) (fun (r : List (X × Proof) × Bool) ℓ ↦ ∃ z ∈ r.1.take N, AcceptedWith σ P bad z ℓ)
      (fun w _ ⟨z, _, hv, hz⟩ ↦ by
        by_cases hf : Fail σ w.2
        · simp only [pot, hf, ↓reduceIte, le_refl]
        · exact final_ineq C hf hε1 (hroot _) hv (hbad z w.2 hf hv hz))
    rw [pot_nil, zero_add] at hb
    exact hb
  · rw [not_lt] at hlt
    by_cases hQ : QA + N * QV = 0
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun w _ ⟨z, hz, _⟩ ↦ ?_)
        bot_le
      have hN : N ≠ 0 := by
        rintro rfl
        simp at hz
      have hQV : QV = 0 := by
        rcases Nat.eq_zero_of_add_eq_zero hQ with ⟨-, h⟩
        exact (Nat.mul_eq_zero.mp h).resolve_left hN
      exact not_isTotalQueryBound_verifierComp_zero _ _ _ (hQV ▸ hV z)
    · refine (prEvent_le_one _).trans ?_
      calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
        _ ≤ (QA + N * QV : ℕ) * (εmax + failBound σ (QA + N * QV)) :=
          mul_le_mul' (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQ) (hlt.trans le_self_add)

end
end Recursion.Rom

/-
  Recursion.Rpm.Bridge

  The random-oracle experiment of leanVM's transfer (`romStep`), for a computation that keeps its
  outputs, read on the ordered log; and verifying every record with its verdicts kept.
-/

import Recursion.Rom.List
import LeanVM.Protocol.Rpm.Generic

/-!
# From the transfer's experiment to the ordered log

leanVM's transfer to the random-oracle model (`Rpm.detRun_le_rom`) ends at the experiment
`(simulateQ randomOracle A').run ∅ >>= romStep V`, whose event reads the adversary's output and
`V`'s. `romStep_le_logged`: such an event is at most an event of the ordered log of the same run,
if every outcome of `V` that the event allows forces it when `V` is answered from the log
(`simulateQ_look_of_mem_support`).

`verifyEach σ P zs` verifies every record and keeps the verdicts; with the verdicts read from the
log, an accepted record is accepted by its seeded verifier with every query answered by the log
(`verify_of_verifyEach`). It keeps the duplex discipline and costs a verification per record.
-/

namespace Recursion.Rpm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Rpm
open OracleComp OracleSpec
open scoped ENNReal

/-- **The transfer's experiment, on the ordered log.** -/
theorem romStep_le_logged {α β : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls β) (E : α × β → Prop) (G : α → Log → Prop)
    (hEG : ∀ a b ℓ, simulateQ (lookImpl ℓ) (V a) = some b → E (a, b) → G a ℓ) :
    Pr{let z ← (simulateQ KeccakCalls.randomOracle A).run ∅ >>= romStep V}[E z] ≤
      Pr{let w ← (simulateQ loggedRO (A >>= fun a ↦ (fun b ↦ (a, b)) <$> V a)).run []}[
        G w.1.1 w.2] := by
  have e : (simulateQ KeccakCalls.randomOracle A).run ∅ >>= romStep V =
      (fun r ↦ r.1) <$> (simulateQ KeccakCalls.randomOracle
        (A >>= fun a ↦ (fun b ↦ (a, b)) <$> V a)).run ∅ := by
    rw [Rom.run_simulateQ_bind, map_bind]
    refine bind_congr fun p ↦ ?_
    simp only [romStep, simulateQ_map, StateT.run_map, Functor.map_map]
  rw [e, prEvent_map]
  rw [prEvent_run_randomOracle_eq_loggedRO (A >>= fun a ↦ (fun b ↦ (a, b)) <$> V a)
    (fun r _ ↦ E r)]
  refine prEvent_mono_of_support _ _ _ fun w hw hE ↦ ?_
  have h := (simulateQ_look_of_mem_support _ [] w hw).2 w.2 (List.prefix_refl _)
  rw [simulateQ_bind] at h
  obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.mp h
  rw [simulateQ_map] at h
  obtain ⟨b, hb, hab⟩ := Option.map_eq_some_iff.mp h
  rw [← hab] at hE ⊢
  exact hEG a b w.2 hb hE

variable {X : Type}

/-- **Verify every record, keeping the verdicts.** -/
def verifyEach (σ : Seeds X) (P : VerifierProgram Bool) :
    List (X × Proof) → OracleComp KeccakCalls (List Bool)
  | [] => pure []
  | z :: zs => verifierFam σ P z >>= fun b ↦ (fun bs ↦ b :: bs) <$> verifyEach σ P zs

/-- **A verdict read from the log is a verification with the log's answers.** -/
theorem verify_of_verifyEach (σ : Seeds X) (P : VerifierProgram Bool) (ℓ : Log) :
    ∀ (zs : List (X × Proof)) (bs : List Bool), simulateQ (lookImpl ℓ) (verifyEach σ P zs) = some bs →
      ∀ p ∈ zs.zip bs, p.2 = true →
        verify (lookH ℓ) (lookF ℓ) (σ.seed p.1.1) (nodeAt P (σ.root p.1.1)) p.1.2 = some true
  | [], bs, _, p, hp, _ => by simp at hp
  | z :: zs, bs, h, p, hp, hb => by
    rw [verifyEach, simulateQ_bind] at h
    obtain ⟨b, hb1, h⟩ := Option.bind_eq_some_iff.mp h
    rw [simulateQ_map] at h
    obtain ⟨bs', hbs', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [verifierFam, simulateQ_verify] at hb1
    rcases List.mem_cons.mp (by simpa using hp) with rfl | hp'
    · simp only at hb
      rw [hb] at hb1
      exact hb1
    · exact verify_of_verifyEach σ P ℓ zs bs' hbs' p (by simpa using hp') hb

theorem isTotalQueryBound_verifyEach (σ : Seeds X) (P : VerifierProgram Bool) {QV : ℕ}
    (hV : ∀ z, IsTotalQueryBound (verifierFam σ P z) QV) :
    ∀ zs : List (X × Proof), IsTotalQueryBound (verifyEach σ P zs) (zs.length * QV)
  | [] => trivial
  | z :: zs => by
    rw [verifyEach, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact isTotalQueryBound_bind (hV z) fun _ ↦
      (isQueryBound_map_iff _ _ _ _ _).mpr (isTotalQueryBound_verifyEach σ P hV zs)

theorem duplexVm_verifyEach (σ : Seeds X) (P : VerifierProgram Bool)
    (hV : ∀ z, DuplexVm (verifierFam σ P z) []) :
    ∀ zs : List (X × Proof), DuplexVm (verifyEach σ P zs) []
  | [] => trivial
  | z :: zs => (hV z).bind fun _ ↦ by
      rw [map_eq_bind_pure_comp]
      exact (duplexVm_verifyEach σ P hV zs).bind fun _ ↦ trivial

theorem cost_verifyEach (σ : Seeds X) (P : VerifierProgram Bool) {QV : ℕ}
    (hV : ∀ z, Common.QueryCostAtMost (verifierFam σ P z) hashBlocks QV) :
    ∀ zs : List (X × Proof), Common.QueryCostAtMost (verifyEach σ P zs) hashBlocks (zs.length * QV)
  | [] => trivial
  | z :: zs => by
    rw [verifyEach, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (hV z).bind fun _ ↦ Common.isWeightBound_map _ (cost_verifyEach σ P hV zs)

end Recursion.Rpm

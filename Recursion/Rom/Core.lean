/-
  Recursion.Rom.Core

  The core's events against two random oracles, for a list of records, the list of hash inputs
  the adversary's own log.
-/

module

public import Recursion.Rom.List
public import Recursion.Rom.Listed
public import Recursion.Rom.Hits

/-!
# Awareness and escape against two random oracles

In leanVM's two-oracle random-oracle model (Keccak-256 and Keccak-f[1600] independent random
oracles, the step of their proofs before the random-permutation model), an adversary of `QA`
queries outputs a list of records, statements and proofs, and the experiment verifies the first
`N` of them (`verifyAll`, at most `N · 12674` queries). The events are the core's definitions at
the final log's answers (`lookH ℓ`, `lookF ℓ`), the list of hash inputs the adversary's own log
(`hIns ℓ_A`, the inputs of its entries).

**`coreEvents_rom`**: the probability that some record of the first `N` is `Unlisted`, an
`IncompleteQueryEscape` or a `WitnessEscape` is at most

  `(QA + N · 12674) · (2^-128 + failBound (QA + N · 12674)) + N · 12674 · N · leanVmCost / 2^256`.

The first term is leanVM's random-oracle bound at the total budget (`romSound_list`), the second
that a fresh answer of the verifier is a root some record's proof carries
(`prEvent_logged2_hits_le`, over the at most `leanVmCost` roots of each proof, `proofRoots`).
Without both, the listed run is the run of the log (`listed_eq`): so `Unlisted` never holds, and an
escape on the listed history is one on the extracted history of an accepted proof, doom for every
statement (`Sound.doomed_of_doomedRun`).
-/

namespace Recursion.Rom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-- **A core event at a record**, at the answers of the log `ℓ`, the list `L`: unlisted, an escape
at a column query over an incomplete word, or any other escape. -/
def CoreEvent (z : Statement × Proof) (ℓ : Log) (L : List Bytes) : Prop :=
  Unlisted (seededLeanVm z.1.1 z.1.2) (lookH ℓ) (lookF ℓ) L z.2 ∨
    IncompleteQueryEscape (seededLeanVm z.1.1 z.1.2) (lookH ℓ) (lookF ℓ) L z.2 ∨
    WitnessEscape (seededLeanVm z.1.1 z.1.2) (lookH ℓ) (lookF ℓ) L z.2

/-- The roots the first `N` records' proofs can carry. -/
def recordRoots (N : ℕ) (zs : List (Statement × Proof)) : List Digest :=
  (zs.take N).flatMap fun z ↦ proofRoots z.2

theorem length_recordRoots_le (N : ℕ) (zs : List (Statement × Proof)) :
    (recordRoots N zs).length ≤ N * leanVmCost := by
  rw [recordRoots, List.length_flatMap]
  calc ((zs.take N).map fun z ↦ (proofRoots z.2).length).sum
      ≤ ((zs.take N).map fun _ ↦ leanVmCost).sum :=
        List.sum_le_sum fun z _ ↦ length_proofRoots_le z.2
    _ = (zs.take N).length * leanVmCost := by simp
    _ ≤ N * leanVmCost := Nat.mul_le_mul_right _ (List.length_take_le _ _)

/-- **The core's events for a list of records, against two random oracles.** -/
theorem coreEvents_rom (A : OracleComp KeccakCalls (List (Statement × Proof))) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) (N : ℕ) :
    Pr{let w ← logged2 A (fun zs ↦ verifyAll leanVmSeeds anyProgram (zs.take N))}[
      ∃ z ∈ w.1.1.take N, CoreEvent z w.2.2 (hIns w.1.2)] ≤
      (QA + N * leanVmQueryBound : ℕ) *
          (εLean + failBound leanVmSeeds (QA + N * leanVmQueryBound)) +
        (N * leanVmQueryBound : ℕ) * (((N * leanVmCost : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hV : ∀ zs : List (Statement × Proof),
      IsTotalQueryBound (verifyAll leanVmSeeds anyProgram (zs.take N)) (N * leanVmQueryBound) :=
    isTotalQueryBound_verifyAll_take _ _ isTotalQueryBound_leanVmFam N
  have h1 := prEvent_logged2_hits_le A _ _ hV (recordRoots N) (N * leanVmCost)
    (length_recordRoots_le N)
  have h2 := romSound_list anyProgram anyCert leanVmSeeds (fun x ↦ rootOk_stmtHistory x) εLean
    anyCert_bound A QA hA leanVmQueryBound isTotalQueryBound_leanVmFam N
    (fun z ℓ ↦ Fail leanVmSeeds ℓ ∨ Doomed anyCert leanVmSeeds z (cacheOf ℓ))
    (fun _ _ hf _ hb ↦ hb.resolve_left hf)
  rw [logExperiment_eq_logged2, prEvent_map] at h2
  refine (prEvent_mono _ _ _ ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add h2 h1))
  rintro w ⟨z, hz, hev⟩
  by_cases hE1 : ¬ w.1.2 <+: w.2.2 ∨ Hits (recordRoots N w.1.1) w.1.2 w.2.2
  · exact Or.inr hE1
  refine Or.inl ⟨z, hz, ?_⟩
  push Not at hE1
  obtain ⟨hpre, hnh⟩ := hE1
  have htake : w.1.2 = w.2.2.take w.1.2.length := List.prefix_iff_eq_take.mp hpre
  have hacc : Rom.verify (lookH w.2.2) (lookF w.2.2) (Recursion.seedOf z.1.1 z.1.2)
      (Recursion.programOf z.1.1 z.1.2) z.2 = some true := by
    rcases hev with h | h | h
    · exact h.1
    · exact h.1
    · exact h.1
  have hv : verify (lookH w.2.2) (lookF w.2.2) (leanVmSeeds.seed z.1)
      (nodeAt anyProgram (leanVmSeeds.root z.1)) z.2 = some true := by
    simp only [leanVmSeeds, nodeAt_stmtHistory]
    exact hacc
  refine ⟨hv, ?_⟩
  by_cases hf : Fail leanVmSeeds w.2.2
  · exact Or.inl hf
  refine Or.inr ?_
  have hb : RootsBefore z.2 w.2.2 w.1.2.length := fun r hr y hy ↦
    hnh ⟨y, r, List.mem_flatMap.mpr ⟨z, hz, hr⟩, hy⟩
  have hL : hIns w.1.2 = hIns (w.2.2.take w.1.2.length) := by rw [← htake]
  rw [CoreEvent, hL] at hev
  obtain ⟨hl, hhist⟩ := listed_eq (x := z.1) hf hb hacc
  have hdoom : ∀ {h h_e : List Ev}, LeavesDoom (seededLeanVm z.1.1 z.1.2) (lookH w.2.2) (lookF w.2.2)
      (hIns (w.2.2.take w.1.2.length)) z.2 h h_e →
      Doomed anyCert leanVmSeeds z (cacheOf w.2.2) := by
    rintro h h_e ⟨hpe, hbh, hg, hD, -⟩
    rw [hhist] at hpe
    exact doomed_of_doomedRun (x := z.1) hacc ⟨h, hg.1.trans hpe, hbh, hD⟩
  rcases hev with ⟨-, hnot⟩ | ⟨-, h, h_e, hld, -⟩ | ⟨-, h, h_e, hld, -⟩
  · exact absurd hl hnot
  · exact hdoom hld
  · exact hdoom hld

end
end Recursion.Rom

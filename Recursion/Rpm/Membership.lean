/-
  Recursion.Rpm.Membership

  The membership game in the random-permutation model, for a list of records.
-/

import Recursion.Rpm.Bridge
import Recursion.Rom.Membership

/-!
# Membership in the random-permutation model

An adversary with coins, querying `π` and `π⁻¹` at most `Q` times, outputs records, each a DA root
and the rows of a matrix; the experiment (`Rpm.runAdversaryThen`, Keccak-256 the sponge over `π`,
Keccak-f[1600] `π`) computes, for each of the first `N` records of the DA shape, the root its rows
commit to and its root's membership challenge (`membershipCheck`). **`membership_rpm`**: the
probability that for one of them the rows commit to the root, pass the test at the challenge and
are not all codewords is at most

  `(Q + N · QB) · (membershipε + membershipFailBound (Q + N · QB)) + rpmError (Q + N · QP)`,

`QB = membershipQueryBound` the experiment's calls per record and `QP = membershipPermCalls` their
permutation calls. The proof is leanVM's transfer: coins do not help (`rpmRun_le_det`), the
transfer to two random oracles (`detRun_le_rom`) with the experiment's duplex discipline
(`duplexVm_membershipCheck`: the commitment hashes only, the challenge's first permutation call has
a zero capacity and its second keeps the first's answer's) and cost, then the two-oracle bound
(`membership_rom`) through the ordered log (`romStep_le_logged`), at whose good logs no record is
bad (`not_membershipBad_of_good`).
-/

namespace Recursion.Rpm

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Rpm Recursion.Rom
open OracleComp OracleSpec
open scoped ENNReal

theorem length_membershipLabel : LeanDa.membershipLabel.length = 23 := by decide +kernel

theorem hOnly_daHash (a : Bytes) : HOnly (daHash a) := by
  rw [daHash, map_eq_bind_pure_comp]
  exact (hOnly_queryH a).bind fun _ ↦ hOnly_pure _

theorem hOnly_merkleRootM :
    ∀ (d : ℕ) (f : ℕ → OracleComp KeccakCalls Common.DigestBytes), (∀ i, HOnly (f i)) →
      HOnly (LeanDa.merkleRootMWithHash daHash d f)
  | 0, _, hf => hf 0
  | d + 1, _, hf => hOnly_merkleRootM d _ fun _ ↦
      (hf _).bind fun _ ↦ (hf _).bind fun _ ↦ hOnly_daHash _

theorem duplexVm_challenge (R : Common.DigestBytes) :
    DuplexVm (LeanDa.membershipChallengeMWithHash daHash callKeccakF1600 R) [] := by
  unfold LeanDa.membershipChallengeMWithHash LeanDa.Sponge.newWith LeanDa.Sponge.sampleWith
    LeanDa.Sponge.duplexWith daHash
  simp only [bind_map_left, bind_assoc, pure_bind]
  refine (duplexVm_query_bind (.inl LeanDa.membershipLabel) _ []).mpr fun iv ↦ ?_
  refine (duplexVm_query_bind (.inr _) _ []).mpr ⟨Or.inl fun i hi ↦ ?_, fun s ↦ ?_⟩
  · simp only [LeanDa.freshSpongeInput, Fin.getElem_fin, Vector.getElem_ofFn,
      show ¬ (i : ℕ) < 4 by omega, show ¬ (i : ℕ) < 8 by omega, ↓reduceIte]
  refine (duplexVm_query_bind (.inr _) _ _).mpr ⟨Or.inr ⟨s, List.mem_cons_self, fun i hi ↦ ?_⟩,
    fun _ ↦ trivial⟩
  exact LeanDa.duplexInput_high ⟨s, []⟩ i hi i.isLt

theorem duplexVm_checkOne (r : MembershipRecord) : DuplexVm (membershipCheckOne r) [] := by
  refine DuplexVm.bind ?_ fun _ ↦ (duplexVm_challenge _).bind fun _ ↦ trivial
  rw [duplexVm_iff_duplexP]
  refine (HOnly.duplexP ?_ []).mono fun _ _ _ ↦ trivial
  exact hOnly_merkleRootM _ _ fun _ ↦ hOnly_merkleRootM 7 _ fun _ ↦ hOnly_daHash _

theorem duplexVm_mapM : ∀ rs : List MembershipRecord, DuplexVm (rs.mapM membershipCheckOne) []
  | [] => trivial
  | r :: rs => by
    rw [List.mapM_cons]
    exact (duplexVm_checkOne r).bind fun _ ↦ (duplexVm_mapM rs).bind fun _ ↦ trivial

/-- **The experiment follows the duplex discipline.** -/
theorem duplexVm_membershipCheck (N : ℕ) (rs : List MembershipRecord) :
    DuplexVm (membershipCheck N rs) [] :=
  duplexVm_mapM _

/-- The experiment costs at most `membershipPermCalls` permutation calls per record: a cell's
`2048` bytes `16`, a node's `64` bytes and the label's `23` one each. -/
theorem cost_membershipCheck_hashBlocks (N : ℕ) (rs : List MembershipRecord) :
    Common.QueryCostAtMost (membershipCheck N rs) hashBlocks (N * membershipPermCalls) :=
  cost_membershipCheck hashBlocks
    (fun a b ↦ by simp [hashBlocks, LeanDa.length_pairBytes]) 16
    (fun x ↦ by simp [hashBlocks, LeanDa.length_cellBytes])
    (by simp [hashBlocks, length_membershipLabel]) (fun _ ↦ le_rfl) N rs

/-- **Membership correlation intractability for a list of records in the random-permutation
model.** -/
theorem membership_rpm
    (B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (List MembershipRecord))
    (Q : ℕ) (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) (N : ℕ) :
    Pr{let z ← runAdversaryThen B (membershipCheck N)}[
      ∃ p ∈ (daRecords N z.1.1).zip z.1.2, MembershipBad p.1 p.2] ≤
      (Q + N * membershipQueryBound : ℕ) *
          (membershipε + membershipFailBound (Q + N * membershipQueryBound)) +
        rpmError (Q + N * membershipPermCalls) := by
  set E := fun z : List MembershipRecord × List (Common.DigestBytes × E) ↦
    ∃ p ∈ (daRecords N z.1).zip z.2, MembershipBad p.1 p.2
  obtain ⟨A, hA, h1⟩ := rpmRun_le_det hB (membershipCheck N) E
  obtain ⟨A', hA', h2⟩ := detRun_le_rom A (membershipCheck N) (duplexVm_membershipCheck N) hA
    (cost_membershipCheck_hashBlocks N) E
  have h3 := romStep_le_logged A' (membershipCheck N) E (fun _ ℓ ↦ ¬ DaGood ℓ)
    (fun _ _ _ hl ⟨p, hp, hbad⟩ hg ↦ not_membershipBad_of_good hg hl p hp hbad)
  exact h1.trans (h2.trans (add_le_add (h3.trans (membership_rom A' Q hA' N)) le_rfl))

end Recursion.Rpm

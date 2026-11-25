/-
  Recursion.Split.Theorem

  The split-permutation bound on group escapes.
-/

import Recursion.Split.Recover
import Recursion.Split.ProbFlags
import Recursion.Split.ProbTrial
import Recursion.Core
import LeanVM.Guest.Bytecode
import LeanVM.Protocol.Rpm.Cost

/-!
# The split-permutation bound

The engine at leanVM's verifier with one public input: its statements (`leanVmStmts`), its
referee (`leanVmReferee`: the IV, then the verifier with the listed hash) and its reading of the
main log (`leanVmReading`: the adversary's messages and the IV input). On the outputs of the split
experiment the adversary's log answers by the tables and has at most `Q` entries
(`log_of_mem_support`). There a split escape is a flag of the main log or a trial's hit, at one
of the adversary's `Q` half queries or at one of the referee's `verifierQueries` calls after the
IV (`recover`). The flags cost `eOrd` (`flags_le`), each trial `δ + eCouple`
(`trialAt_adversary_le`, `trialAt_referee_le`), and the union bound gives `SplitGroupEscape`.
For `δ ≥ 1` the bound is at least one. For leanVM's guest the IV has `493448` blocks
(`ivBlocks_guest`), and `guestSplitGroupEscape` is the bound for a test family of the guest with
`w = 2^37` and `δ = 2^-128`. This file is not a `module`: it imports leanVM's
random-permutation files, which are not modules.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-- A run's log extends the start by entries the tables answer, at most the cost bound many. -/
theorem log_of_mem_support (T : Tables) {α : Type} (B : OracleComp SplitOracles α) :
    ∀ (Q : ℕ), Common.QueryCostAtMost B halfCost Q → ∀ (ℓ : SplitLog) {z : α × SplitLog},
      z ∈ support ((simulateQ (loggedSplit T) B).run ℓ) →
        ∃ r, z.2 = ℓ ++ r ∧ Consistent T r ∧ r.length ≤ Q := by
  induction B using OracleComp.inductionOn with
  | pure a =>
    intro Q _ ℓ z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[], (List.append_nil _).symm, fun e he ↦ absurd he List.not_mem_nil,
      Nat.zero_le _⟩
  | query_bind t k ih =>
    intro Q hB ℓ z hz
    rw [Common.isWeightBound_query_bind_iff] at hB
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at hz
    obtain ⟨us, hus, hz⟩ := hz
    rcases t with n | q
    · rw [run_loggedSplit_coin, support_map, Set.mem_image] at hus
      obtain ⟨u, -, rfl⟩ := hus
      have hQ : Q - halfCost (.inl n) = Q := by simp only [halfCost, Nat.sub_zero]
      exact ih u Q (hQ ▸ hB.2 u) ℓ hz
    · rw [run_loggedSplit_half, support_pure, Set.mem_singleton_iff] at hus
      subst hus
      have h1 : 1 ≤ Q := hB.1
      obtain ⟨r, hr, hcr, hlr⟩ := ih (T.ans q) (Q - 1) (hB.2 _) _ hz
      refine ⟨(q, T.ans q) :: r, by rw [hr, List.append_assoc, List.singleton_append], ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact hcr e he
      · rw [List.length_cons]; omega

/-- **leanVM's referee**: the IV over the permutation, then leanVM's seeded verifier with the hash
answered by the adversary's listed evaluations. -/
def leanVmReferee (prog : LeanIsaProgram) (z : PublicInput × Proof) (ℓA : SplitLog) :
    OracleComp PSpec Unit :=
  refereeP (ivInput prog) (fun d ↦ dictOf (ivInput prog) (fun _ x ↦ x) d ℓA)
    (fun _ ↦ (seedOf prog z.1, programOf prog z.1)) z.2

/-- **leanVM's reading of the main log**: the adversary's messages, the first `cut` queries, and
the IV input wherever it completes. -/
noncomputable abbrev leanVmReading (prog : LeanIsaProgram) (cut : ℕ) : Reading :=
  hashReading (ivInput prog) (ivInput prog) (fun x ↦ x) (fun x ↦ x) rfl cut

theorem isTotalQueryBound_leanVmReferee (prog : LeanIsaProgram) (z : PublicInput × Proof)
    (ℓA : SplitLog) :
    IsTotalQueryBound (leanVmReferee prog z ℓA) (ivBlocks prog + verifierQueries) :=
  isTotalQueryBound_refereeP _ _ _ _ fun _ ↦ isTotalQueryBound_verifierComp prog z.1 z.2

/-- **The split-permutation bound on group escapes.** -/
theorem splitGroupEscape : SplitGroupEscape := by
  intro prog w δ A Q hA G
  set S := leanVmStmts prog
  set m := ivBlocks prog + verifierQueries
  set n := Q + 2 * ivBlocks prog + 2 * verifierQueries
  have hmn : Q + 2 * m = n := by ring
  have hR := isTotalQueryBound_leanVmReferee prog
  refine le_min (prEvent_le_one _) ?_
  by_cases hδ : δ < 1
  swap
  · rw [not_lt] at hδ
    have h1 : (1 : ℝ≥0∞) ≤ ((Q + verifierQueries : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 1 ≤ Q + verifierQueries by unfold verifierQueries; omega)
    calc Pr{let r ← splitExperiment A}[SplitEscape prog r.2.1.1 (G r.2.1.1) r.1 r.2.2 r.2.1.2]
        ≤ 1 := prEvent_le_one _
      _ = 1 * 1 := (one_mul 1).symm
      _ ≤ ((Q + verifierQueries : ℕ) : ℝ≥0∞) * δ := mul_le_mul' h1 hδ
      _ ≤ _ := le_add_right (le_add_right le_rfl)
  have hev : Pr{let r ← splitExperiment A}[SplitEscape prog r.2.1.1 (G r.2.1.1) r.1 r.2.2 r.2.1.2] ≤
      Pr{let r ← splitExperiment A}[
        Flags (fun x ↦ x) (mainLog r.1 (leanVmReferee prog r.2.1 r.2.2) r.2.2) ∨
        ((∃ s ∈ Finset.range Q, TrialAt (anyTest S G) r.1
            (recAt S.seeds S.P (leanVmReading prog s)) r.2.2 s) ∨
          ∃ c ∈ Finset.range verifierQueries, TrialAt (anyTest S G) r.1
            (recAt S.seeds S.P (leanVmReading prog r.2.2.length))
            (mainLog r.1 (leanVmReferee prog r.2.1 r.2.2) r.2.2)
            (r.2.2.length + 2 * (ivBlocks prog + c)))] := by
    rw [prEvent_splitExperiment, prEvent_splitExperiment]
    gcongr with T
    refine prEvent_mono_of_support _ _ _ fun z hz hE ↦ ?_
    obtain ⟨r, hr, hcr, hlr⟩ := log_of_mem_support T A Q hA [] hz
    rw [List.nil_append] at hr
    obtain ⟨⟨input, π⟩, ℓA⟩ := z
    subst hr
    have hcA : Consistent T ℓA := hcr
    by_cases hf : Flags (fun x ↦ x) (mainLog T (leanVmReferee prog (input, π) ℓA) ℓA)
    · exact Or.inl hf
    right
    obtain ⟨hacc, h, he, hpre, hbd, hge, hDh, hnDhe⟩ := hE
    have hcalls : refereeCalls T (leanVmReferee prog (input, π) ℓA) =
        absorbCalls T.perm ((ivInput prog).length / rate) (Vector.replicate 25 0) (ivInput prog) ++
          verifyCalls (dictOf (ivInput prog) (fun _ x ↦ x)
            (Id.run (keccak256With (fun s ↦ pure (T.perm s)) (ivInput prog))) ℓA) T.perm
            (verifierComp (seedOf prog input) (programOf prog input) π) :=
      refereeCalls_eq _ _ _ _ _
    have hkb : (ivInput prog).length / rate + 1 = ivBlocks prog := rfl
    have htot := pcalls_length_le T.perm _ _ (hR (input, π) ℓA)
    rw [← refereeCalls_def, hcalls, List.length_append, absorbCalls_length, hkb] at htot
    have hdict := dictOf_eq_listedTable hcA prog
    have hlook : lookH (derivedLog (leanVmReading prog ℓA.length)
        (mainLog T (leanVmReferee prog (input, π) ℓA) ℓA)) =
        listedTable prog (splitHash T) (splitListed ℓA) :=
      (lookH_derivedLog_main hcA rfl (fun _ _ ↦ rfl) (fun _ hx ↦ hx) hf
        (fun y hy ↦ by rw [hcalls]; exact List.mem_append_left _ hy)).trans hdict
    have hread : ∀ c j m, (leanVmReading prog c).read j m = some (ivInput prog) →
        m = ivInput prog := fun c j m h ↦ by
      rcases (read_hashReading (fun _ _ ↦ rfl)).mp h with ⟨hm, -⟩ | ⟨-, -, hne, -⟩
      · exact hm
      · exact absurd rfl hne
    rcases recover S G hδ hcA hlr (seededLeanVm prog input) input rfl rfl hacc hpre hbd hge hDh
        hnDhe (leanVmReferee prog (input, π) ℓA) (ivInput prog) _ hcalls (by omega)
        (fun x hx ↦ by
          rw [hcalls, hdict]
          exact List.mem_append_right _ hx)
        (duplexVm_verifierComp prog input π) (leanVmReading prog)
        (fun c c' j m h1 h2 ↦ by simp [leanVmReading, hashReading, h1, h2])
        hread (fun c j ↦ (by simp [leanVmReading, hashReading] :
          (leanVmReading prog c).read j (ivInput prog) = some (ivInput prog))) hf hlook with
      ⟨s, hs, -, -, -, -, ht⟩ | ⟨c, hc1, hc2, ht⟩
    · exact Or.inl ⟨s, Finset.mem_range.mpr hs, ht⟩
    · rw [hkb] at hc1 hc2
      refine Or.inr ⟨c - ivBlocks prog, Finset.mem_range.mpr (by omega), ?_⟩
      rwa [show ivBlocks prog + (c - ivBlocks prog) = c by omega]
  have hF := flags_le (fun x ↦ x) A Q hA (leanVmReferee prog) m hR
  rw [hmn] at hF
  have hT := fun c ↦ trialAt_referee_le A Q hA (leanVmReferee prog) m hR (anyTest S G)
    (fun c ↦ recAt S.seeds S.P (leanVmReading prog c))
    (fun c ℓ x ↦ recAt_shapeOk S.seeds S.P (leanVmReading prog c) ℓ x) (ivBlocks prog + c)
  simp only [hmn] at hT
  refine hev.trans ((prEvent_or_le _ _ _).trans ((add_le_add hF
    ((prEvent_or_le _ _ _).trans (add_le_add
      (prEvent_exists_finset_le_card_mul _ _ _ fun s _ ↦
        trialAt_adversary_le A Q hA n (by omega) (anyTest S G)
          (fun c ↦ recAt S.seeds S.P (leanVmReading prog c))
          (fun c ℓ x ↦ recAt_shapeOk S.seeds S.P (leanVmReading prog c) ℓ x) s)
      (prEvent_exists_finset_le_card_mul _ _ _ fun c _ ↦ hT c)))).trans ?_))
  rw [Finset.card_range, Finset.card_range]
  apply le_of_eq
  push_cast
  ring

/-- The IV of a program has `(9 + 128 · 2^logSize) / 136 + 1` blocks of the byte sponge. -/
theorem ivBlocks_eq (prog : LeanIsaProgram) :
    ivBlocks prog = (9 + 128 * 2 ^ prog.logSize) / 136 + 1 := by
  have h9 : versionTag.length = 9 := by
    simp [versionTag]
    decide +kernel
  rw [ivBlocks, ivInput, List.length_append, h9, Extraction.MerkleProofs.length_flatMap_kBytes,
    LeanVM.Rpm.bytecodeWords_length, ← Nat.mul_assoc]

/-- The guest's IV has `493448` blocks of the byte sponge. -/
theorem ivBlocks_guest : ivBlocks Guest.guestProgram = 493448 := by
  rw [ivBlocks_eq, Guest.guest_logSize]
  norm_num

/-- **The split-permutation bound for leanVM's guest**, for a test family of the guest with
`w = 2^37` and `δ = 2^-128`. -/
theorem guestSplitGroupEscape
    (G : (input : PublicInput) → GroupTest (programOf Guest.guestProgram input) (2 ^ 37)
      ((2 : ℝ≥0∞)⁻¹ ^ 128))
    (A : SplitAdversary) (Q : ℕ) (hA : Common.QueryCostAtMost A halfCost Q) :
    Pr{let r ← splitExperiment A}[
        SplitEscape Guest.guestProgram r.2.1.1 (G r.2.1.1) r.1 r.2.2 r.2.1.2] ≤
      min 1 ((Q + 12674 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ 128 + eOrd (Q + 1012244) +
        (Q + 12674 : ℕ) * eCouple 12675 (Q + 137439991068)) := by
  have h := splitGroupEscape Guest.guestProgram (2 ^ 37) _ A Q hA G
  have hv : verifierQueries = 12674 := rfl
  have hk := ivBlocks_guest
  have hw : (2 : ℕ) ^ 37 = 137438953472 := by norm_num
  have e1 : Q + verifierQueries = Q + 12674 := by omega
  have e2 : Q + 2 * ivBlocks Guest.guestProgram + 2 * verifierQueries = Q + 1012244 := by omega
  have e3 : Q + 2 * ivBlocks Guest.guestProgram + 2 * verifierQueries + 2 ^ 37 +
      2 * (verifierQueries + 1) + 2 = Q + 137439991068 := by
    rw [hw]; omega
  have e4 : verifierQueries + 1 = 12675 := by omega
  rw [e1, e3, e2, e4] at h
  exact h

end Recursion.Split

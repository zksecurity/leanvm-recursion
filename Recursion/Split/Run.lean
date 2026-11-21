/-
  Recursion.Split.Run

  The verifier's run on the derived log: off the flags its permutation calls are forward edges,
  and the run on the derived log is the listed run.
-/

import Recursion.Split.Listing

/-!
# The listed run on the derived log

The listed verifier (the verifier answered by the listed hash and the transcript's permutation)
makes the referee's calls after the IV (`refereeCalls_eq`, `dictOf_eq_listedTable`). Off the flags
each of them completes forward (`listedCalls_fwd`): by leanVM's duplex discipline each has zero
capacity or the capacity of an earlier call's answer (`verifyCalls_cap8`), and the chain lemma
(`fwdEdge_of_chain`) applies along the run. So the derived log answers every query of the listed
run as the listed answers do (`agree_derived`), and the run on the derived log is the listed run
(`verify_derived`, `extractedHistory_derived`). A group of the listed history makes the listed run
complete, so it accepts with the full answers exactly when with the listed ones
(`listed_accepted`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm LeanVM.Protocol.EndToEnd.Sound
open OracleComp OracleSpec

attribute [local irreducible] instFintypeDigest instFintypeKState

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- The listed verifier's permutation calls. -/
noncomputable def listedCalls (T : Tables) (ℓA : SplitLog) (π : Proof) : List KeccakState :=
  verifyCalls (listedTable prog (splitHash T) (splitListed ℓA)) T.perm
    (verifierComp (seedOf prog input) (programOf prog input) π)

variable {prog input}

theorem listedCalls_sub {T : Tables} {ℓA : SplitLog} (hcA : Consistent T ℓA) (π : Proof) :
    ∀ x ∈ listedCalls prog input T ℓA π, x ∈ refereeCalls T prog input π ℓA := by
  intro x hx
  rw [refereeCalls_eq, dictOf_eq_listedTable hcA]
  exact List.mem_append_right _ hx

/-- **The listed run's calls complete forward**, off the flags of the main log. -/
theorem listedCalls_fwd {T : Tables} {ℓA : SplitLog} (hcA : Consistent T ℓA) (π : Proof)
    (hf : ¬ Flags (mainLog T prog (input, π) ℓA)) :
    ∀ x ∈ listedCalls prog input T ℓA π, FwdEdge T (mainLog T prog (input, π) ℓA) x := by
  have hc := consistent_mainLog hcA prog (input, π)
  set cs := listedCalls prog input T ℓA π
  have key : ∀ i (hi : i < cs.length), FwdEdge T (mainLog T prog (input, π) ℓA) cs[i] := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hm := halves_mem_mainLog T prog (input, π) ℓA
        (listedCalls_sub hcA π _ (List.getElem_mem hi))
      refine fwdEdge_of_chain hc hf (mem_uDom_of_mem hm.1) (mem_vDom_of_mem hm.2) ?_
      rcases verifyCalls_cap8 _ T.perm (duplexVm_verifierComp prog input π) i hi with h | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, ih j hj (lt_trans hj hi), h⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact key i hi

/-- **The derived log answers the listed run as the listed answers do.** -/
theorem agree_derived {T : Tables} {ℓA : SplitLog} (hcA : Consistent T ℓA) (π : Proof)
    (hf : ¬ Flags (mainLog T prog (input, π) ℓA)) :
    ∀ t ∈ runInputs prog input (listedTable prog (splitHash T) (splitListed ℓA)) (splitPerm T) π,
      answersImpl (lookH (derivedLog ℓA.length (ivInput prog) (mainLog T prog (input, π) ℓA)))
          (lookF (derivedLog ℓA.length (ivInput prog) (mainLog T prog (input, π) ℓA))) t =
        answersImpl (listedTable prog (splitHash T) (splitListed ℓA)) (splitPerm T) t := by
  intro t ht
  rcases t with x | s
  · simp only [answersImpl]
    rw [lookH_derivedLog_main hcA prog (input, π) hf]
  · simp only [answersImpl, splitPerm]
    have hs : s ∈ listedCalls prog input T ℓA π := by
      simp only [listedCalls, verifyCalls, List.mem_filterMap]
      exact ⟨.inr s, ht, rfl⟩
    exact (lookF_derivedLog (consistent_mainLog hcA prog (input, π)) _ _ s _).mpr
      ⟨listedCalls_fwd hcA π hf s hs, rfl⟩

/-- **The run on the derived log is the listed run.** -/
theorem xverifyM_derived {T : Tables} {ℓA : SplitLog} (hcA : Consistent T ℓA) (π : Proof)
    (hf : ¬ Flags (mainLog T prog (input, π) ℓA)) (Hx : Bytes → Option Digest) :
    xverifyM (m := Option) Hx
        (lookH (derivedLog ℓA.length (ivInput prog) (mainLog T prog (input, π) ℓA)))
        (lookF (derivedLog ℓA.length (ivInput prog) (mainLog T prog (input, π) ℓA)))
        (seedOf prog input) (programOf prog input) π =
      xverifyM (m := Option) Hx (listedTable prog (splitHash T) (splitListed ℓA)) (splitPerm T)
        (seedOf prog input) (programOf prog input) π :=
  xverifyM_congr Hx (agree_derived hcA π hf)

/-! ## The listed run accepts -/

/-- Every query of a computation answered to the end is answered. -/
theorem queriesUnder_answered (impl : QueryImpl KeccakCalls Option) {α : Type} :
    ∀ (oa : OracleComp KeccakCalls α), (simulateQ impl oa).isSome →
      ∀ t ∈ queriesUnder impl oa, (impl t).isSome
  | PFunctor.FreeM.pure _, _, t, ht => by simp [queriesUnder] at ht
  | PFunctor.FreeM.liftBind t' k, h, t, ht => by
    change (impl t' >>= fun u ↦ simulateQ impl (k u)).isSome at h
    rcases hi : impl t' with _ | u
    · rw [hi] at h; simp at h
    · rw [hi] at h
      simp only [queriesUnder, hi, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rw [hi]; rfl
      · exact queriesUnder_answered impl (k u) h t ht

/-- **A listed group makes the listed run accept**: a nonempty listed history is a completed run,
whose verdict is the full run's. -/
theorem listed_accepted {T : Tables} {ℓA : SplitLog} {π : Proof}
    (hacc : Accepted (seededLeanVm prog input) (splitHash T) (splitPerm T) π)
    (hne : listedHistory (seededLeanVm prog input) (splitHash T) (splitPerm T) (splitListed ℓA) π ≠ []) :
    Rom.verify (listedTable prog (splitHash T) (splitListed ℓA)) (splitPerm T) (seedOf prog input)
      (programOf prog input) π = some true := by
  set H := listedTable prog (splitHash T) (splitListed ℓA)
  have hx : (xverifyM (m := Option) H H (splitPerm T) (seedOf prog input) (programOf prog input)
      π).isSome := by
    rw [listedHistory, extractedHistory_eq] at hne
    rcases h : xverifyM (m := Option) H H (splitPerm T) (seedOf prog input) (programOf prog input) π
      with _ | _
    · rw [h] at hne; simp [historyOf] at hne
    · rfl
  have hv : (simulateQ (answersImpl H (splitPerm T))
      (verifierComp (seedOf prog input) (programOf prog input) π)).isSome := by
    rw [simulateQ_verify]
    change (Rom.verify H (splitPerm T) (seedOf prog input) (programOf prog input) π).isSome
    rw [verify_eq_map H]
    rcases h : xverifyM (m := Option) H H (splitPerm T) (seedOf prog input) (programOf prog input) π
      with _ | _
    · rw [h] at hx; cases hx
    · rfl
  have hag : ∀ t ∈ runInputs prog input H (splitPerm T) π,
      answersImpl (splitHash T) (splitPerm T) t = answersImpl H (splitPerm T) t := by
    intro t ht
    have := queriesUnder_answered _ _ hv t ht
    rcases t with x | s
    · simp only [answersImpl] at this ⊢
      simp only [H, listedTable, listedAnswers] at this ⊢
      split
      · rfl
      · rename_i hx'; simp [hx'] at this
    · rfl
  have e := xverifyM_congr H hag
  unfold Accepted at hacc
  rw [verify_eq_map H, e, ← verify_eq_map H] at hacc
  exact hacc

end Recursion.Split

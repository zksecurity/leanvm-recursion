/-
  Recursion.Split.Run

  The verifier's run on the derived log: off the flags its permutation calls are forward edges,
  and the run on the derived log is the listed run.
-/

import Recursion.Split.Listing

/-!
# The listed run on the derived log

Fix a seeded verifier `V`, a hash and a list. The listed verifier (`V` answered by the listed hash
and the transcript's permutation) makes permutation calls (`listedCalls`); when they are among the
referee's calls and `V` follows leanVM's duplex discipline, off the flags each of them completes
forward (`listedCalls_fwd`): each has zero capacity or the capacity of an earlier call's answer
(`verifyCalls_cap8`), and the chain lemma (`fwdEdge_of_chain`) applies along the run. So a derived
log whose hash is the listed one answers every query of the listed run as the listed answers do
(`agree_derived`), and the run on the derived log is the listed run (`xverifyM_derived`). A group of
the listed history makes the listed run complete, so it accepts with the full answers exactly when
with the listed ones (`listed_accepted`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm LeanVM.Protocol.EndToEnd.Sound
open OracleComp OracleSpec

attribute [local irreducible] instFintypeDigest instFintypeKState

variable {named : Bytes → Bytes} (V : SeededVerifier) (hash : Bytes → Option Digest)
  (L : List Bytes) (π : Proof)

/-- The seeded run reads the answers only at the inputs it evaluates. -/
theorem xverifyM_congr' (Hx : Bytes → Option Digest) {σ : Seed} {P : VerifierProgram Bool}
    {hash hash' : Bytes → Option Digest} {perm perm' : KeccakState → Option KeccakState}
    (h : ∀ t ∈ queriesUnder (answersImpl hash perm) (verifierComp σ P π),
      answersImpl hash' perm' t = answersImpl hash perm t) :
    xverifyM (m := Option) Hx hash' perm' σ P π = xverifyM (m := Option) Hx hash perm σ P π := by
  rw [xverifyM_eq_simulateQ, xverifyM_eq_simulateQ]
  refine simulateQ_congr _ fun t ht ↦ h t ?_
  rw [verifierComp, verify_eq_map Hx, queriesUnder_map]
  exact ht

/-- The listed verifier's permutation calls on the tables. -/
noncomputable def listedCalls (T : Tables) : List KeccakState :=
  verifyCalls (listedTable V.prog hash L) T.perm (verifierComp V.seed V.program π)

variable {V hash L π}

/-- **The listed run's calls complete forward**, off the flags of the main log, when they are
among the referee's calls and the verifier follows the duplex discipline. -/
theorem listedCalls_fwd {T : Tables} {ℓA : SplitLog} {r : OracleComp PSpec Unit}
    (hcA : Consistent T ℓA) (hf : ¬ Flags named (mainLog T r ℓA))
    (hsub : ∀ x ∈ listedCalls V hash L π T, x ∈ refereeCalls T r)
    (hdup : DuplexVm (verifierComp V.seed V.program π) []) :
    ∀ x ∈ listedCalls V hash L π T, FwdEdge T (mainLog T r ℓA) x := by
  have hc := consistent_mainLog hcA r
  set cs := listedCalls V hash L π T
  have key : ∀ i (hi : i < cs.length), FwdEdge T (mainLog T r ℓA) cs[i] := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hm := halves_mem_mainLog T r ℓA (hsub _ (List.getElem_mem hi))
      refine fwdEdge_of_chain hc hf (mem_uDom_of_mem hm.1) (mem_vDom_of_mem hm.2) ?_
      rcases verifyCalls_cap8 _ T.perm hdup i hi with h | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, ih j hj (lt_trans hj hi), h⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact key i hi

/-- **The derived log answers the listed run as the listed answers do**, when its hash is the
listed one. -/
theorem agree_derived {T : Tables} {ℓA : SplitLog} {r : OracleComp PSpec Unit} {rd : Reading}
    (hcA : Consistent T ℓA) (hf : ¬ Flags named (mainLog T r ℓA))
    (hsub : ∀ x ∈ listedCalls V hash L π T, x ∈ refereeCalls T r)
    (hdup : DuplexVm (verifierComp V.seed V.program π) [])
    (hlook : lookH (derivedLog rd (mainLog T r ℓA)) = listedTable V.prog hash L) :
    ∀ t ∈ queriesUnder (answersImpl (listedTable V.prog hash L) (splitPerm T))
        (verifierComp V.seed V.program π),
      answersImpl (lookH (derivedLog rd (mainLog T r ℓA)))
          (lookF (derivedLog rd (mainLog T r ℓA))) t =
        answersImpl (listedTable V.prog hash L) (splitPerm T) t := by
  intro t ht
  rcases t with x | s
  · simp only [answersImpl]
    rw [hlook]
  · simp only [answersImpl, splitPerm]
    have hs : s ∈ listedCalls V hash L π T := by
      simp only [listedCalls, verifyCalls, List.mem_filterMap]
      exact ⟨.inr s, ht, rfl⟩
    exact (lookF_derivedLog (consistent_mainLog hcA r) _ s _).mpr
      ⟨listedCalls_fwd hcA hf hsub hdup s hs, rfl⟩

/-- **The run on the derived log is the listed run.** -/
theorem xverifyM_derived {T : Tables} {ℓA : SplitLog} {r : OracleComp PSpec Unit} {rd : Reading}
    (hcA : Consistent T ℓA) (hf : ¬ Flags named (mainLog T r ℓA))
    (hsub : ∀ x ∈ listedCalls V hash L π T, x ∈ refereeCalls T r)
    (hdup : DuplexVm (verifierComp V.seed V.program π) [])
    (hlook : lookH (derivedLog rd (mainLog T r ℓA)) = listedTable V.prog hash L)
    (Hx : Bytes → Option Digest) :
    xverifyM (m := Option) Hx (lookH (derivedLog rd (mainLog T r ℓA)))
        (lookF (derivedLog rd (mainLog T r ℓA))) V.seed V.program π =
      xverifyM (m := Option) Hx (listedTable V.prog hash L) (splitPerm T) V.seed V.program π :=
  xverifyM_congr' π Hx (agree_derived hcA hf hsub hdup hlook)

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
theorem listed_accepted {T : Tables}
    (hacc : Accepted V hash (splitPerm T) π)
    (hne : listedHistory V hash (splitPerm T) L π ≠ []) :
    Rom.verify (listedTable V.prog hash L) (splitPerm T) V.seed V.program π = some true := by
  set H := listedTable V.prog hash L
  have hx : (xverifyM (m := Option) H H (splitPerm T) V.seed V.program π).isSome := by
    rw [listedHistory, extractedHistory_eq] at hne
    rcases h : xverifyM (m := Option) H H (splitPerm T) V.seed V.program π with _ | _
    · rw [h] at hne; simp [historyOf] at hne
    · rfl
  have hv : (simulateQ (answersImpl H (splitPerm T))
      (verifierComp V.seed V.program π)).isSome := by
    rw [simulateQ_verify]
    change (Rom.verify H (splitPerm T) V.seed V.program π).isSome
    rw [verify_eq_map H]
    rcases h : xverifyM (m := Option) H H (splitPerm T) V.seed V.program π with _ | _
    · rw [h] at hx; cases hx
    · rfl
  have hag : ∀ t ∈ queriesUnder (answersImpl H (splitPerm T)) (verifierComp V.seed V.program π),
      answersImpl hash (splitPerm T) t = answersImpl H (splitPerm T) t := by
    intro t ht
    have := queriesUnder_answered _ _ hv t ht
    rcases t with x | s
    · simp only [answersImpl] at this ⊢
      simp only [H, listedTable, listedAnswers] at this ⊢
      split
      · rfl
      · rename_i hx'; simp [hx'] at this
    · rfl
  have e := xverifyM_congr' π H hag
  unfold Accepted at hacc
  rw [verify_eq_map H, e, ← verify_eq_map H] at hacc
  exact hacc

end Recursion.Split

/-
  Recursion.Salted.Ideal.Proof

  The proof check against an ideal permutation: its discipline and its weight.
-/

import Recursion.Salted.Ideal.Transfer
import Recursion.Salted.Ideal.Bounds
import Recursion.Salted.Proof.Final
import Recursion.SecondDigest.Duplex

/-!
# The proof check against an ideal permutation

The proof check (`proofCheck`), which the experiments of awareness run, keeps the discipline and
the weight the transfer of the experiments asks for:

* the check's discipline: the verifier with a second public digest under the keyed answers is its
  seeded verifier with its hash queries answered by computations that only hash
  (`duplexP_simulateQ_hOnly`), so it keeps leanVM's duplex discipline (`duplexVm_verifierComp₂`),
  and so does the check (`duplexVm_proofCheck`);
* the check's weight, at most the records' evaluations less the seed's hash (`cost_proofCheck'`,
  from `cost_proofCheck`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Rpm Recursion.Rpm Recursion.Rom LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The check's discipline -/

/-- **Answering the hash by computations that only hash keeps the discipline.** -/
theorem duplexP_simulateQ_hOnly {α : Type} (impl : QueryImpl KeccakCalls (OracleComp KeccakCalls))
    (hH : ∀ x, HOnly (impl (.inl x))) (hF : ∀ s, impl (.inr s) = callKeccakF1600 s) :
    ∀ (X : OracleComp KeccakCalls α) (h : List KeccakState) (Q : α → List KeccakState → Prop),
      DuplexP X h Q → DuplexP (simulateQ impl X) h Q := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a => intro h Q hX; simpa using hX
  | query_bind t k ih =>
    intro h Q hX
    rw [duplexP_query_bind] at hX
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    rcases t with x | s
    · exact ((hH x).duplexP h).bind fun u h' hh ↦ by
        rw [hh]
        simpa using ih u h Q (hX u)
    · rw [show impl (.inr s) = callKeccakF1600 s from hF s]
      exact (duplexP_queryF_bind _ _ _ _).mpr ⟨hX.1, fun y ↦ ih y _ Q (hX.2 y)⟩

theorem hOnly_keyedAnswerCall (guest : LeanIsaProgram) (seed : Digest) (x : Bytes) :
    HOnly (keyedAnswerCall guest seed x) := by
  unfold keyedAnswerCall
  split
  · exact hOnly_pure _
  · exact hOnly_queryH _

theorem duplexVm_verifyKeyed (guest : LeanIsaProgram) (seed : Digest)
    (input : SecondDigest.PublicInput₂) (π : Proof) :
    DuplexVm (Rom.verify (keyedAnswerCall guest seed) callKeccakF1600
      (SecondDigest.seedOf₂ guest input) (SecondDigest.programOf₂ guest input) π) [] := by
  have hsim : Rom.verify (keyedAnswerCall guest seed) callKeccakF1600
      (SecondDigest.seedOf₂ guest input) (SecondDigest.programOf₂ guest input) π =
        simulateQ (keyedImpl guest seed) (verifierComp (SecondDigest.seedOf₂ guest input)
          (SecondDigest.programOf₂ guest input) π) :=
    (simulateQ_verify (keyedImpl guest seed) _ _ _).symm
  rw [hsim, duplexVm_iff_duplexP]
  refine duplexP_simulateQ_hOnly _ (fun x ↦ hOnly_keyedAnswerCall guest seed x) (fun _ ↦ rfl) _ _ _ ?_
  rw [← duplexVm_iff_duplexP]
  exact SecondDigest.duplexVm_verifierComp₂ _ _ _ π

theorem duplexP_proofRecordsCheck (guest : LeanIsaProgram) (seed : Digest) (r : ProofRecords)
    (h : List KeccakState) : DuplexP (ProofRecords.check guest seed r) h fun _ _ ↦ True := by
  unfold ProofRecords.check
  refine ((hOnly_mapM _ (hOnly_keyedAnswerCall guest seed) _).duplexP h).bind fun _ h' _ ↦ ?_
  refine (duplexP_mapM _ (fun p h'' ↦ ?_) r.proofs h').bind fun _ _ _ ↦ trivial
  refine ((hOnly_statementDigestCall seed p.1 p.2.1).duplexP h'').bind fun d h₃ hh ↦ ?_
  subst hh
  exact ((duplexVm_iff_duplexP _ _).mp ((duplexVm_verifyKeyed guest seed _ p.2.2).of_subset
    (List.nil_subset _)))

theorem duplexVm_proofCheck (G : SaltedGuest) (salt : Salt) (r : Records) :
    DuplexVm (proofCheck G salt r) [] := by
  unfold proofCheck
  refine duplexVm_seedThen G salt _ fun seed ↦ ?_
  rw [duplexVm_iff_duplexP]
  exact (duplexP_proofRecordsCheck G.program seed r.proofs []).bind fun _ _ _ ↦ trivial

/-! ## The check's weight -/

theorem cost_proofCheck' (G : SaltedGuest) (salt : Salt) (r : Records) :
    Common.QueryCostAtMost (proofCheck G salt r) Recursion.Salted.hashBlocks
      (r.evaluations G - seedBlocks G) :=
  cost_seedThen G salt r _ _ (fun seed ↦
    ((cost_proofCheck G.program seed r.proofs).bind fun _ ↦
      Common.isWeightBound_pure _ _ 0).mono le_rfl)
    (by unfold Records.evaluations seedBlocks; dsimp only; omega)

end Recursion.Salted

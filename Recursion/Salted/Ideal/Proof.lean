/-
  Recursion.Salted.Ideal.Proof

  The salted game of a proof's challenge groups against an ideal permutation: the end statement
  `SaltedProofRpm`, proved.
-/

import Recursion.Salted.Ideal.Transfer
import Recursion.Salted.Ideal.Bounds
import Recursion.Salted.Proof.Final
import Recursion.SecondDigest.Duplex

/-!
# The proof game against an ideal permutation

`saltedProofRpm` is `saltedExperiment_le` at the proof check (`proofCheck`), with:

* the check's discipline: the verifier with a second public digest under the keyed answers is its
  seeded verifier with its hash queries answered by computations that only hash
  (`duplexP_simulateQ_hOnly`), so it keeps leanVM's duplex discipline (`duplexVm_verifierComp₂`),
  and so does the check (`duplexVm_proofCheck`);
* the check's weight, at most the records' evaluations less the seed's hash (`cost_proofCheck'`,
  from `cost_proofCheck`);
* the game's event monotone in the answers (`winsProofWith_mono`): the answers under the seed agree
  on the listed inputs where the game answers them, so the list's table, the read history and the
  listed roots are the same with more answers (`listedRoots_mono`);
* the bound on the ordered log of at most `N = Q + w` queries, `N · (2^-128 + 6N/2^256)`
  (`prob_winsProof_le`), within `idealZeroTestBound proofError N` with the transfer's term.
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
  refine ((hOnly_statementDigestCall seed p.1).duplexP h'').bind fun d h₃ hh ↦ ?_
  subst hh
  exact ((duplexVm_iff_duplexP _ _).mp ((duplexVm_verifyKeyed guest seed _ p.2).of_subset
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

/-! ## The event grows with the answers -/

/-- **The listed roots with more permutation answers**, along a run that the list's table accepts. -/
theorem listedRoots_mono {V : SeededVerifier}
    {hash hash' : Bytes → Option Digest} {perm perm' : KeccakState → Option KeccakState}
    {L : List Bytes} {π : Proof} (hL : listedTable V.prog hash' L = listedTable V.prog hash L)
    (hF : Extends perm perm') (hl : Accepted V (listedTable V.prog hash L) perm π) :
    listedRoots V hash' perm' L π = listedRoots V hash perm L π := by
  unfold listedRoots
  rw [hL]
  simp only [Accepted, Rom.verify, bind, Option.bind_eq_some_iff] at hl
  obtain ⟨seed, hs, h⟩ := hl
  simp only [runProofWithHash, bind, Option.bind_eq_some_iff] at h
  obtain ⟨o, ho, h⟩ := h
  rcases o with _ | r
  · simp [pure] at h
  rw [seedRun_mono (fun _ _ h ↦ h) hF hs, hs]
  simp only
  rw [runWithHash_mono (fun _ _ h ↦ h) hF _ _ ho, ho]

/-- **The proof game with more answers**: a win stays a win. -/
theorem winsProofWith_mono {H H' : Bytes → Option Digest} {F F' : KeccakState → Option KeccakState}
    (hH : Extends H H') (hF : Extends F F') {G : SaltedGuest} {salt : Salt} {r : ProofRecords}
    (hw : WinsProofWith H F G salt r) : WinsProofWith H' F' G salt r := by
  obtain ⟨σ, hσ, hall, hcol, p, hp, d, hd, hl, hev⟩ := hw
  have hans : ∀ x, keyedAnswersWith H G σ x ≠ none →
      keyedAnswersWith H' G σ x = keyedAnswersWith H G σ x := by
    intro x hx
    unfold keyedAnswersWith keyedHashWith at hx ⊢
    split
    · rfl
    · rename_i hxi
      simp only [hxi, ↓reduceIte] at hx
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hx
      rw [hv]
      exact hH _ _ hv
  have hagree : ∀ x ∈ ivInput G.program :: r.list,
      keyedAnswersWith H' G σ x = keyedAnswersWith H G σ x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [keyedAnswersWith]
    · exact hans x (hall x hx)
  have htab := listedTable_congr (prog := G.program) hagree
  have hsub : ∀ x v, keyedAnswersWith H G σ x = some v → keyedAnswersWith H' G σ x = some v :=
    fun x v hv ↦ (hans x (by simp [hv])).trans hv
  refine ⟨σ, seedWith_ext hH hσ, fun x hx ↦ by rw [hans x (hall x hx)]; exact hall x hx, ?_, p, hp,
    d, statementDigestWith_ext hH hd, ?_, ?_⟩
  · rintro ⟨x, hx, y, hy, hne, v, h1, h2⟩
    exact hcol ⟨x, hx, y, hy, hne, v, hagree x hx ▸ h1, hagree y hy ▸ h2⟩
  · rw [htab]
    exact accepted_mono (fun _ _ h ↦ h) hF hl
  · have hhist : listedHistory (SecondDigest.seededSecondDigest G.program
        ⟨PublicInput.ofDigest d, PublicInput.ofDigest σ⟩) (keyedAnswersWith H' G σ) F' r.list p.2 =
        listedHistory (SecondDigest.seededSecondDigest G.program
          ⟨PublicInput.ofDigest d, PublicInput.ofDigest σ⟩) (keyedAnswersWith H G σ) F r.list p.2 := by
      unfold listedHistory
      rw [htab]
      exact (extractedHistory_mono hF hl).symm
    have hroots := listedRoots_mono (V := SecondDigest.seededSecondDigest G.program
      ⟨PublicInput.ofDigest d, PublicInput.ofDigest σ⟩) htab hF hl
    rcases hev with ⟨hacc, rest⟩ | ⟨i, ⟨hacc, o, ho, hq⟩, ⟨rt, hrt, hc⟩⟩
    · exact Or.inl ⟨accepted_mono hsub hF hacc, by rw [hhist]; exact rest⟩
    · refine Or.inr ⟨i, ⟨accepted_mono hsub hF hacc, o, by rw [hhist]; exact ho, ?_⟩,
        ⟨rt, by rw [hroots]; exact hrt, by rw [htab]; exact hc⟩⟩
      rw [hhist]
      exact hq

/-! ## The end statement -/

/-- **The game of a proof's challenge groups against an ideal permutation.** -/
theorem saltedProofRpm : SaltedProofRpm := by
  intro G B Q hB w salt
  have h := saltedExperiment_le G B Q hB w salt (proofCheck G salt) (cost_proofCheck' G salt)
    (duplexVm_proofCheck G salt)
    (fun r ℓ ↦ WinsProofWith (lookH ℓ) (lookF ℓ) G salt r.proofs)
    (fun _ _ _ hH hF hw ↦ winsProofWith_mono hH hF hw)
    (((Q + w : ℕ) : ℝ≥0∞) * (proofError + ((6 * (Q + w) : ℕ) : ℝ≥0∞) / 2 ^ 256))
    (fun A QA hA V QV hV hle ↦ prob_winsProof_le G salt (fun a : Records × Unit × Log ↦ a.1.proofs)
      _ (Q + w)
      ((isTotalQueryBound_bind hA fun a ↦
        (isQueryBound_map_iff (V a) _ QV _ _).mpr (hV a)).mono hle))
  exact h.trans (idealZeroTestBound_le _ (by norm_num) _)

end Recursion.Salted

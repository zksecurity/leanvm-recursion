/-
  Recursion.Salted.Proof.Final

  The game of a proof's challenge groups against two random functions: a win makes the potential
  on the derived log one, and the potential rises slowly.
-/

module

public import Recursion.Salted.Proof.Derived
public import RecursionStatement.Salted.Generic
public import Recursion.Extractor.Larger
public import Recursion.Rom.Mono

/-!
# The proof game against two random functions

**`one_le_derivedPot_of_wins`**: if the proof game is won at the answers of a log, the potential on
the log derived under the seed is one. Read under the seed, the log answers as the salted verifier
asks (`keyedAnswersWith` is the derived log's hash answers, `lookH_derive_iv`,
`lookH_derive_keyed`). Without a failure of the derived log its answers are injective, so the list
`L'` of all its hash inputs has no collision and contains the game's list. The event moves to `L'`
(`badGroup_larger`, `queryPassOnLargerList`), whose read history is the verifier's history on the
derived log. There (`one_le_pot_of_event`) a group has a bad end (`badEnd_of_event`); the first one
leaves the doom from a boundary where it holds (`doom_escape_of_bad`). leanVM's escape inequality at
any doom (`final_escape`) gives a record of the potential of term at least one, or a group of escape
one without proof of work, which the doom's group bound excludes.

**`prob_winsProof_le`**: on the final log of a run of at most `N` queries, the game is won with
probability at most `N · (2^-128 + 6N/2^256)` (`derivedPot_logStepBelow`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

theorem listedTable_hIns (prog : LeanIsaProgram) (ℓ : Log) :
    listedTable prog (lookH ℓ) (hIns ℓ) = lookH ℓ := by
  funext x
  simp only [listedTable, listedAnswers]
  split
  · rfl
  · rename_i hx
    by_contra hne
    exact hx (List.mem_cons_of_mem _ ((mem_hIns_iff' ℓ x).2 (Ne.symm hne)))

theorem boundary_stmt (x : SecondDigest.Statement₂) {h : List Ev} (hb : Boundary h) :
    Boundary (SecondDigest.stmtHistory₂ x ++ h) := by
  rcases List.eq_nil_or_concat h with rfl | ⟨h'', e, rfl⟩
  · rw [List.append_nil]; exact (SecondDigest.rootOk_stmtHistory₂ x).2.1
  · rw [List.concat_eq_append] at hb ⊢
    rw [← List.append_assoc]
    exact boundary_append_of hb

theorem noBnd_stmt (x : SecondDigest.Statement₂) {h₁ h₂ : List Ev} (hn : NoBnd h₁ h₂) :
    NoBnd (SecondDigest.stmtHistory₂ x ++ h₁) (SecondDigest.stmtHistory₂ x ++ h₂) := by
  intro n hn1 hn2
  obtain ⟨m, rfl⟩ : ∃ m, n = (SecondDigest.stmtHistory₂ x).length + m := ⟨n - (SecondDigest.stmtHistory₂ x).length, by
    simp at hn1; omega⟩
  rw [List.take_length_add_append]
  intro hb
  exact hn m (by simp at hn1; omega) (by simp at hn2; omega) (boundary_drop hb)

/-- **An event of a proof's challenge groups on all of a log's hash inputs makes the potential
one**: without a failure of the log, if the verifier with a second public digest accepts with the
log's answers, and on the history read through all of the log's hash inputs a group without an
opening has bad challenges or an unsupported member or residual passes a query group, then leanVM's
potential of the doom of a proof's challenge groups on the log is one. -/
theorem one_le_pot_of_event (prog : LeanIsaProgram) (input : SecondDigest.PublicInput₂) {ℓ' : Log}
    {π : Proof} (hf : ¬ Fail SecondDigest.leanVmSeeds₂ ℓ')
    (hacc : Accepted (SecondDigest.seededSecondDigest prog input) (lookH ℓ') (lookF ℓ') π)
    (hev' : BadGroup (SecondDigest.seededSecondDigest prog input) (lookH ℓ') (lookF ℓ') (hIns ℓ') π ∨
      ∃ i, QueryPassAt (SecondDigest.seededSecondDigest prog input) (lookH ℓ') (lookF ℓ') (hIns ℓ')
        π i) :
    1 ≤ pot anyProofDoom SecondDigest.leanVmSeeds₂ SecondDigest.anyProgram₂ ℓ' := by
  have : (SecondDigest.seededSecondDigest prog input).Facts := SecondDigest.secondDigestFacts prog input
  set L' := hIns ℓ'
  have hinj := answersInj_lookH hf
  have hcol' : ¬ Collision prog (lookH ℓ') L' := by
    rintro ⟨x, -, y, -, hne, v, hx, hy⟩
    exact hne (hinj x y v hx hy)
  have htab : listedTable prog (lookH ℓ') L' = lookH ℓ' := listedTable_hIns prog ℓ'
  have hl' : Accepted (SecondDigest.seededSecondDigest prog input) (listedTable prog (lookH ℓ') L') (lookF ℓ') π := by
    rw [htab]; exact hacc
  obtain ⟨h₁, h₂, hp, hb, hg, hD, hD'⟩ :=
    doom_escape_of_bad (SecondDigest.seededSecondDigest prog input) (badEnd_of_event (SecondDigest.seededSecondDigest prog input) hacc hl' hcol' hev')
  -- leanVM's escape inequality on the log
  set x : SecondDigest.Statement₂ := (prog, input)
  have hv : Rom.verify (lookH ℓ') (lookF ℓ') (SecondDigest.leanVmSeeds₂.seed x)
      (nodeAt SecondDigest.anyProgram₂ (SecondDigest.leanVmSeeds₂.root x)) π = some true := by
    simp only [SecondDigest.leanVmSeeds₂, SecondDigest.nodeAt_stmtHistory₂]
    exact hacc
  have hhist : listedHistory (SecondDigest.seededSecondDigest prog input) (lookH ℓ') (lookF ℓ') L' π =
      extractedHistory (lookH ℓ') (lookF ℓ') (SecondDigest.seedOf₂ prog input) (SecondDigest.programOf₂ prog input) π := by
    unfold listedHistory; rw [htab]
  have hfrom : extractedFrom (lookH ℓ') (lookF ℓ') (SecondDigest.leanVmSeeds₂.seed x)
      (nodeAt SecondDigest.anyProgram₂ (SecondDigest.leanVmSeeds₂.root x)) (SecondDigest.leanVmSeeds₂.root x) π =
        SecondDigest.stmtHistory₂ x ++ listedHistory (SecondDigest.seededSecondDigest prog input) (lookH ℓ') (lookF ℓ') L' π := by
    rw [hhist]
    simp only [SecondDigest.leanVmSeeds₂, SecondDigest.nodeAt_stmtHistory₂]
    exact extractedFrom_eq _ _ _ _ _ _ hacc
  have hax := SecondDigest.after_stmtHistory₂ x
  have hafterH : (SecondDigest.programOf₂ prog input).after (listedHistory (SecondDigest.seededSecondDigest prog input) (lookH ℓ') (lookF ℓ') L' π) =
      some (.ret true) := (after_extractedHistory _ _ hl').1
  obtain ⟨hg1, hg2, p₂, ha₂, hm₂⟩ := hg
  rcases final_escape (σ := SecondDigest.leanVmSeeds₂) (P := SecondDigest.anyProgram₂) anyProofDoom hf (x := x) (π := π)
      (SecondDigest.rootOk_stmtHistory₂ x) hv (hb := SecondDigest.stmtHistory₂ x ++ h₁) (h_b := SecondDigest.stmtHistory₂ x ++ h₂)
      (by rw [hfrom, after_drop hax, hafterH]; rfl)
      ((List.prefix_append_right_inj _).2 hg1) (by rw [hfrom]; exact (List.prefix_append_right_inj _).2 hp)
      (by simp [SecondDigest.leanVmSeeds₂]) (boundary_stmt x hb) (noBnd_stmt x hg2)
      (by rw [after_drop hax]; exact ha₂) hm₂ ((anyProofDoom_iff x h₁).2 hD)
      (fun h ↦ hD' ((anyProofDoom_iff x h₂).1 h)) with ⟨κ, hκ, hterm⟩ | ⟨p₀, hr₀, ha₀, hg₀, he₀⟩
  · simp only [pot, hf, ↓reduceIte]
    refine le_min le_rfl (hterm.trans ?_)
    exact List.single_le_sum (fun _ _ ↦ zero_le) _ (List.mem_map.2 ⟨κ, hκ, rfl⟩)
  · exfalso
    have := anyProofDoom_group hr₀ (boundary_stmt x hb) ha₀ ((anyProofDoom_iff x h₁).2 hD)
    rw [hg₀, he₀, Nat.zero_min, pow_zero, one_mul] at this
    exact absurd this (not_le.2 (pow_lt_one₀ (by simp) (ENNReal.inv_lt_one.mpr (by norm_num))
      (by norm_num)))

/-- **A won proof game makes the potential on the derived log one.** -/
theorem one_le_derivedPot_of_wins (G : SaltedGuest) (salt : Salt) (ℓ : Log) (r : ProofRecords)
    (hw : WinsProofWith (lookH ℓ) (lookF ℓ) G salt r) :
    1 ≤ derivedPot (digestBytes salt ++ ivInput G.program) (ivInput G.program) ℓ := by
  obtain ⟨σ, hσ, hall, hcol, ⟨stmt, cnt, π⟩, hmem, d, hd, hl, hev⟩ := hw
  set s₀ := digestBytes salt ++ ivInput G.program with hs₀
  set iv := ivInput G.program with hiv
  have hσ' : lookH ℓ s₀ = some σ := hσ
  set ℓ' := derive s₀ iv (some σ) ℓ with hℓ'
  have hpot : derivedPot s₀ iv ℓ = pot anyProofDoom SecondDigest.leanVmSeeds₂ SecondDigest.anyProgram₂ ℓ' := by
    unfold derivedPot; rw [hσ']
  rw [hpot]
  by_cases hf : Fail SecondDigest.leanVmSeeds₂ ℓ'
  · simp only [pot, hf, ↓reduceIte, le_refl]
  have hs : ∀ σ x, s₀ ≠ keyedInput σ x := fun σ x ↦ saltString_ne_keyedInput _ salt σ x
  have hans : keyedAnswersWith (lookH ℓ) G σ = lookH ℓ' := by
    funext x
    unfold keyedAnswersWith keyedHashWith
    split
    · rename_i hx
      rw [hx, lookH_derive_iv, hσ']
    · rename_i hx
      rw [lookH_derive_keyed hs σ ℓ hx]
  have hF : lookF ℓ = lookF ℓ' := (lookF_derive _ ℓ).symm
  simp only [hans, hF] at hall hcol hl hev
  set input : SecondDigest.PublicInput₂ := ⟨PublicInput.ofDigest d, PublicInput.ofDigest σ⟩
  set prog := G.program
  have : (SecondDigest.seededSecondDigest prog input).Facts := SecondDigest.secondDigestFacts prog input
  set L := r.list
  set L' := hIns ℓ'
  have hinj := answersInj_lookH hf
  have hLL : L ⊆ L' := fun x hx ↦ (mem_hIns_iff' ℓ' x).2 (hall x hx)
  have hcol' : ¬ Collision prog (lookH ℓ') L' := by
    rintro ⟨x, -, y, -, hne, v, hx, hy⟩
    exact hne (hinj x y v hx hy)
  have hacc : Accepted (SecondDigest.seededSecondDigest prog input) (lookH ℓ') (lookF ℓ') π := by
    refine Recursion.Rom.accepted_mono (fun x v h ↦ ?_) (fun _ _ h ↦ h) hl
    simp only [listedTable, listedAnswers] at h
    split at h
    · exact h
    · cases h
  have hev' : BadGroup (SecondDigest.seededSecondDigest prog input) (lookH ℓ') (lookF ℓ') L' π ∨
      ∃ i, QueryPassAt (SecondDigest.seededSecondDigest prog input) (lookH ℓ') (lookF ℓ') L' π i := by
    rcases hev with ⟨-, h, h_e, hpre, hb, hg, hbad⟩ | ⟨i, hQ, hW⟩
    · obtain ⟨h', h'_e, hpre', -, -, -, hb', hg', -, hbad'⟩ :=
        badGroup_larger (SecondDigest.seededSecondDigest prog input) (lookH ℓ') (lookF ℓ') L L' π h h_e hLL hcol' hpre hb hg hbad
      exact Or.inl ⟨hacc, h', h'_e, hpre', hb', hg', hbad'⟩
    · rcases (queryPassOnLargerList (SecondDigest.seededSecondDigest prog input) (lookH ℓ') (lookF ℓ') L L' π i hLL hcol' hl hQ
        hW).2 with h | h
      · exact Or.inr ⟨i, h⟩
      · exact Or.inl h
  exact one_le_pot_of_event prog input hf hacc hev'

/-- **The proof game against two random functions**: on the final log of a run of at most `N`
queries, the game is won at the log's answers with probability at most `N · (2^-128 + 6N/2^256)`. -/
theorem prob_winsProof_le {α : Type} (G : SaltedGuest) (salt : Salt) (records : α → ProofRecords)
    (Y : OracleComp KeccakCalls α) (N : ℕ) (hY : IsTotalQueryBound Y N) :
    Pr{let w ← (simulateQ loggedRO Y).run []}[
      WinsProofWith (lookH w.2) (lookF w.2) G salt (records w.1)] ≤
      N * ((2 : ℝ≥0∞)⁻¹ ^ 128 + ((6 * N : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hb := prEvent_run_loggedRO_le_of_freshStepBelow N
    (derivedPot_logStepBelow (s₀ := digestBytes salt ++ ivInput G.program) (iv := ivInput G.program)
      (fun σ x ↦ saltString_ne_keyedInput _ salt σ x) N) Y N hY [] (by simp)
    (fun a ℓ ↦ WinsProofWith (lookH ℓ) (lookF ℓ) G salt (records a))
    (fun z _ hw ↦ one_le_derivedPot_of_wins G salt z.2 (records z.1) hw)
  rw [derivedPot_nil, zero_add] at hb
  exact hb

end
end Recursion.Salted

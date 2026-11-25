/-
  Recursion.Salted.Proof.Final

  The events of a proof's challenge groups against two random functions: an event at the answers of
  a log without a failure makes the potential on the log one.
-/

module

public import Recursion.Salted.Proof.Derived
public import RecursionStatement.Salted.Generic
public import Recursion.Extractor.Larger
public import Recursion.Rom.Mono

/-!
# The events of a proof's challenge groups against two random functions

**`one_le_pot_of_event`**: on a log without a failure, where the verifier with a second public
digest accepts at the log's answers and a group without an opening has bad challenges or an
unsupported member or residual passes a query group, on the list of all the log's hash inputs, the
potential on the log is one. A group has a bad end (`badEnd_of_event`); the first one leaves the
doom from a boundary where it holds (`doom_escape_of_bad`). leanVM's escape inequality at any doom
(`final_escape`) gives a record of the potential of term at least one, or a group of escape one
without proof of work, which the doom's group bound excludes. Awareness's bound reads its proof
events through it.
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

end
end Recursion.Salted

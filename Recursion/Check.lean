/-
  Recursion.Check

  The escape checker decides `CompleteEscape`, given a doom predicate that agrees
  with leanVM's on the listed history.
-/

module

public import RecursionStatement.Check
public import Recursion.Core

/-!
# The escape checker, proved

* `historyC_eq`: without a collision among the listed inputs, the computed listed history is the
  listed history: the computed words are leanVM's extracted ones (`listedWordC_eq_extract`, from
  `descend_of_openOne` and `openOne_of_descend`).
* `completeB_iff`: the top-down descent reaching a leaf at every position is completeness
  (`descend_of_openOne`, `openOne_of_descend`).
* `boundaryB_iff`, `groupEndB_iff`, `opensB_iff`, `collisionB_iff`: the other checks.
* `escapeCheckDecides`: the checker decides `CompleteEscape`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The computed history -/

/-- With the extracted words, the run with given words is leanVM's run with its history. -/
theorem xrunW_extract (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)
    {α : Type} (p : VerifierProgram α) :
    ∀ (s : VerifierProgramState) (h : List Ev), xrunW H F (extract H) p s h = xrun H F p s h := by
  induction p with
  | ret a => intro s h; rfl
  | fail => intro s h; rfl
  | read k ih =>
    intro s h
    rcases hs : s.stream with _ | ⟨x, xs⟩ <;> simp only [xrunW, xrun, hs, ih]
  | sample k ih => intro s h; simp only [xrunW, xrun, ih]
  | grind b k ih =>
    intro s h
    rcases hs : s.stream with _ | ⟨x, xs⟩ <;> simp only [xrunW, xrun, hs, ih]
  | commit ht w k ih =>
    intro s h
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩ <;> simp only [xrunW, xrun, hs]
    congr 1; funext sp0; congr 1; funext sp1
    rcases digestFromHalves (x0, x1) with _ | root <;> simp only [ih]
  | query i ps k ih =>
    intro s h
    rcases hr : s.roots[i]? with _ | ⟨root, ht, w⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩ <;> simp only [xrunW, xrun, hr, ho]
    rcases openPhaseWithHash H root ht w ps phase with _ | _ | rows <;> simp only [ih]

/-- Without a collision, the computed words are the extracted ones: the descent reaches the leaf of
an accepted opening, and no leaf where there is none. -/
theorem listedWordC_eq_extract {H : Bytes → Option Digest} {keys : List Bytes}
    (hinj : AnswersInj H) (hc : Extraction.MerkleProofs.KeysCover H keys) :
    listedWordC H keys = extract H := by
  funext r ht w v
  unfold listedWordC extract pickLeaf
  split
  · rename_i h
    rw [Extraction.MerkleProofs.descend_of_openOne (fun x y v hx hy ↦ hinj x y v hx hy) hc w v
      (Classical.choose_spec h)]
    rfl
  · rename_i h
    rcases hd : Extraction.MerkleProofs.descend (Extraction.answerPairs H keys) w ht r v with _ | l
    · rfl
    · obtain ⟨o, ho, -⟩ := Extraction.MerkleProofs.openOne_of_descend hc w v hd
      exact absurd ⟨o, ho⟩ h

/-- No collision among the listed inputs makes the answers the list explains injective. -/
theorem answersInj_of_not_collision {prog : LeanIsaProgram} {hash : Bytes → Option Digest}
    {L : List Bytes} (h : ¬ Collision prog hash L) : AnswersInj (listedTable prog hash L) := by
  intro x y v hx hy
  by_contra hne
  obtain ⟨hxL, hx⟩ := listedAnswers_eq_some.mp hx
  obtain ⟨hyL, hy⟩ := listedAnswers_eq_some.mp hy
  exact h ⟨x, hxL, y, hyL, hne, v, hx, hy⟩

variable {prog : LeanIsaProgram} {input : PublicInput}

/-- **The computed listed history is the listed history**, without a collision. -/
theorem historyC_eq {hash : Bytes → Option Digest} {perm : KeccakState → Option KeccakState}
    {L : List Bytes} {π : Proof} (h : ¬ Collision prog hash L) :
    historyC prog input hash perm L π = listedHistory prog input hash perm L π := by
  rw [historyC, listedWordC_eq_extract (answersInj_of_not_collision h)
    (keysCover_listedAnswers _ _)]
  simp only [listedHistory, extractedHistory, extractedFrom, xrunW_extract]
  rcases (seedOf prog input).run (listedTable prog hash L) perm with _ | seed
  · rfl
  · simp only
    split <;> simp_all

/-! ## The checks -/

theorem boundaryB_iff (h : List Ev) : boundaryB h = true ↔ Boundary h := by
  unfold boundaryB Boundary
  split
  · simp
  · split <;> simp_all

theorem moveB_iff (p : VerifierProgram Bool) : moveB p = true ↔ Move p := by
  cases p with
  | ret a => cases a <;> simp [moveB, Move]
  | _ => simp [moveB, Move]

theorem groupEndB_iff (P : VerifierProgram Bool) {h h_e : List Ev} (hp : h <+: h_e) :
    groupEndB P h h_e = true ↔ GroupEnd P h h_e := by
  have hnb : (List.range (h_e.length + 1)).all
      (fun n ↦ !(decide (h.length < n)) || !boundaryB (h_e.take n)) = true ↔ NoBnd h h_e := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_false_iff_not, not_lt, Bool.not_eq_eq_eq_not, Bool.not_true, NoBnd]
    constructor
    · intro hall n h1 h2 hb
      rcases hall n (by omega) with h3 | h3
      · omega
      · rw [(boundaryB_iff _).mpr hb] at h3
        cases h3
    · intro hall n _
      by_cases h1 : h.length < n
      · right
        have := hall n h1 (by omega)
        rw [← boundaryB_iff] at this
        simpa using this
      · left; omega
  unfold groupEndB GroupEnd
  rw [Bool.and_eq_true, hnb]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hp, h1, ?_⟩
    split at h2
    · rename_i p hpa
      exact ⟨p, hpa, (moveB_iff p).mp h2⟩
    · cases h2
  · rintro ⟨-, h1, p, hpa, hm⟩
    refine ⟨h1, ?_⟩
    rw [hpa]
    exact (moveB_iff p).mpr hm

/-- **Completeness, computed**, with injective answers and keys covering them. -/
theorem completeB_iff {H : Bytes → Option Digest} {keys : List Bytes} (hinj : AnswersInj H)
    (hc : Extraction.MerkleProofs.KeysCover H keys) (r : Digest × ℕ × ℕ) :
    completeB (Extraction.answerPairs H keys) r = true ↔ Complete H r := by
  simp only [completeB, List.all_eq_true, List.mem_range, Complete]
  refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hs
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨o, ho, -⟩ := Extraction.MerkleProofs.openOne_of_descend hc r.2.2 v hl
    exact ⟨o, ho⟩
  · rintro ⟨o, ho⟩
    rw [Extraction.MerkleProofs.descend_of_openOne (fun x y v hx hy ↦ hinj x y v hx hy) hc
      r.2.2 v ho]
    rfl

theorem opensB_iff (h h_e : List Ev) : opensB h h_e = true ↔ OpensColumns h h_e := by
  simp only [opensB, List.any_eq_true, OpensColumns]
  constructor
  · rintro ⟨e, he, hq⟩
    cases e <;> simp at hq
    exact ⟨_, he⟩
  · rintro ⟨rows, hr⟩
    exact ⟨_, hr, rfl⟩

theorem sameDigestB_iff (hash : Bytes → Option Digest) (x y : Bytes) :
    sameDigestB hash x y = true ↔ ∃ d, hash x = some d ∧ hash y = some d := by
  rcases hx : hash x with _ | d <;> rcases hy : hash y with _ | d' <;>
    simp [sameDigestB, hx, hy, eq_comm]

theorem collisionB_iff (hash : Bytes → Option Digest) (L : List Bytes) :
    collisionB prog hash L = true ↔ Collision prog hash L := by
  simp only [collisionB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, sameDigestB_iff,
    Collision]

/-! ## The checker -/

/-- **The escape checker decides `CompleteEscape`**, for a doom predicate that
agrees with leanVM's on the listed history when the list has no collision. -/
theorem escapeCheck_iff (d : List Ev → Bool) (prog : LeanIsaProgram) (input : PublicInput)
    (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof)
    (hd : ¬ Collision prog hash L → ∀ h, h <+: listedHistory prog input hash perm L π →
      (d h = true ↔ (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h)) :
    escapeCheck prog input d hash perm L π = true ↔
      ¬ Collision prog hash L ∧ CompleteEscape prog input hash perm L π := by
  by_cases hcol : Collision prog hash L
  · have : collisionB prog hash L = true := (collisionB_iff hash L).mpr hcol
    simp [escapeCheck, this, hcol]
  have hd := hd hcol
  have hb : collisionB prog hash L = false := by
    rw [← Bool.not_eq_true, collisionB_iff]
    exact hcol
  have hinj := answersInj_of_not_collision hcol
  have hcov : Extraction.MerkleProofs.KeysCover (listedTable prog hash L) (ivInput prog :: L) :=
    keysCover_listedAnswers hash (ivInput prog :: L)
  simp only [escapeCheck, hb, Bool.not_false, Bool.true_and, historyC_eq hcol,
    List.any_eq_true, List.mem_inits, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, decide_eq_true_eq]
  simp only [hcol, not_false_eq_true, true_and, CompleteEscape, LeavesDoom, CompleteAt, Accepted]
  constructor
  · rintro ⟨hacc, h_e, hpe, h, hp, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
    refine ⟨hacc, h, h_e, ⟨hpe, (boundaryB_iff h).mp h1, (groupEndB_iff _ hp).mp h2,
      (hd h (hp.trans hpe)).mp h3, fun hD ↦ ?_⟩, fun ho r hr ↦ ?_⟩
    · rw [← hd h_e hpe] at hD
      rw [hD] at h4
      cases h4
    · rcases h5 with h5 | h5
      · rw [(opensB_iff h h_e).mpr ho] at h5
        cases h5
      · exact (completeB_iff hinj hcov r).mp (h5 r hr)
  · rintro ⟨hacc, h, h_e, ⟨hpe, h1, h2, h3, h4⟩, h5⟩
    refine ⟨hacc, h_e, hpe, h, h2.1, ⟨⟨⟨⟨(boundaryB_iff h).mpr h1, (groupEndB_iff _ h2.1).mpr h2⟩,
      (hd h (h2.1.trans hpe)).mpr h3⟩, ?_⟩, ?_⟩⟩
    · cases hdh : d h_e
      · rfl
      · exact absurd ((hd h_e hpe).mp hdh) h4
    · by_cases ho : OpensColumns h h_e
      · exact .inr fun r hr ↦ (completeB_iff hinj hcov r).mpr (h5 ho r hr)
      · refine .inl ?_
        cases hb : opensB h h_e
        · rfl
        · exact absurd ((opensB_iff h h_e).mp hb) ho

/-- **The escape checker decides `CompleteEscape`.** -/
theorem escapeCheckDecides (d : List Ev → Bool) (prog : LeanIsaProgram) (input : PublicInput)
    (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof)
    (hd : ∀ h, h <+: listedHistory prog input hash perm L π →
      (d h = true ↔ (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h)) :
    escapeCheck prog input d hash perm L π = true ↔
      ¬ Collision prog hash L ∧ CompleteEscape prog input hash perm L π :=
  escapeCheck_iff d prog input hash perm L π fun _ ↦ hd

end
end Recursion

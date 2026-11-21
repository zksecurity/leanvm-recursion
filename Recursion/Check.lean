/-
  Recursion.Check

  The escape checker decides `WitnessEscape`, given a doom predicate that agrees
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
* `groupEndB_unique`: a boundary's group has one end in a history: past a prefix at which the
  verifier waits for a prover move, one more event is that move, a boundary
  (`boundaryB_of_move`). So `groupEndAt` finds it (`groupEndAt_eq_some_iff`), and reading the
  groups from the boundaries is reading every pair of prefixes (`escapeCheck_eq`).
* `escapeCheckDecides`: the checker decides `WitnessEscape`.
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
    historyC prog input hash perm L π = listedHistory (seededLeanVm prog input) hash perm L π := by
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

/-! ## The groups -/

/-- A history ending in a prover move is a boundary. -/
theorem boundaryB_snoc (l : List Ev) (ev : Ev) (hev : ∀ c, ev ≠ Ev.sample c)
    (hq : ∀ rows, ev ≠ Ev.query rows) : boundaryB (l ++ [ev]) = true := by
  rw [boundaryB_iff]
  unfold Boundary
  split
  · rename_i h; simp at h
  · rw [List.getLast?_append, List.getLast?_singleton, Option.some_or]
    cases ev with
    | sample c => exact absurd rfl (hev c)
    | query rows => exact absurd rfl (hq rows)
    | _ => trivial

/-- **At a move, the next event is a prover move**: one more event along the program from a
prefix at which it waits for a prover move makes a boundary. -/
theorem boundaryB_of_move {P : VerifierProgram Bool} {l : List Ev} {p : VerifierProgram Bool}
    (hp : P.after l = some p) (hm : moveB p = true) {ev : Ev} {q : VerifierProgram Bool}
    (hq : P.after (l ++ [ev]) = some q) : boundaryB (l ++ [ev]) = true := by
  rw [VerifierProgram.after_append, hp, Option.bind_some] at hq
  refine boundaryB_snoc l ev (fun c he ↦ ?_) fun rows he ↦ ?_ <;> subst he <;>
    cases p <;> simp_all [moveB, VerifierProgram.after]

/-- **A boundary's group has one end** in a history. -/
theorem groupEndB_unique {P : VerifierProgram Bool} {hist : List Ev} {n e₁ e₂ : ℕ} (h₁ : n ≤ e₁)
    (he₂ : e₂ ≤ hist.length) (g₁ : groupEndB P (hist.take n) (hist.take e₁) = true)
    (g₂ : groupEndB P (hist.take n) (hist.take e₂) = true) (hlt : e₁ < e₂) : False := by
  unfold groupEndB at g₁ g₂
  rw [Bool.and_eq_true] at g₁ g₂
  obtain ⟨-, g₁⟩ := g₁
  obtain ⟨hall, g₂⟩ := g₂
  rcases hp₁ : P.after (hist.take e₁) with _ | p₁
  · rw [hp₁] at g₁; cases g₁
  rw [hp₁] at g₁
  rcases hp₂ : P.after (hist.take e₂) with _ | p₂
  · rw [hp₂] at g₂; cases g₂
  have hlt' : e₁ < hist.length := by omega
  have hsucc : hist.take (e₁ + 1) = hist.take e₁ ++ [hist[e₁]] := List.take_succ_eq_append_getElem hlt'
  have hsplit : hist.take e₂ = hist.take (e₁ + 1) ++ (hist.drop (e₁ + 1)).take (e₂ - (e₁ + 1)) := by
    rw [← List.take_add, Nat.add_sub_cancel' (by omega)]
  have hq : ∃ q, P.after (hist.take (e₁ + 1)) = some q := by
    rw [hsplit, VerifierProgram.after_append] at hp₂
    rcases hq : P.after (hist.take (e₁ + 1)) with _ | q
    · rw [hq] at hp₂; cases hp₂
    · exact ⟨q, rfl⟩
  obtain ⟨q, hq⟩ := hq
  rw [hsucc] at hq
  have hb := boundaryB_of_move hp₁ g₁ hq
  rw [← hsucc] at hb
  have := List.all_eq_true.1 hall (e₁ + 1) (by rw [List.mem_range, List.length_take]; omega)
  rw [List.take_take, Nat.min_eq_left (by omega), List.length_take, hb] at this
  simp only [Bool.not_true, Bool.or_false, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at this
  omega

/-- **The end of a boundary's group is the one `groupEndAt` finds.** -/
theorem groupEndAt_eq_some_iff {P : VerifierProgram Bool} {hist : List Ev} {n e : ℕ} :
    groupEndAt P hist n = some e ↔
      n ≤ e ∧ e ≤ hist.length ∧ groupEndB P (hist.take n) (hist.take e) = true := by
  unfold groupEndAt
  constructor
  · intro h
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
    exact ⟨hm.2, by omega, hp⟩
  · rintro ⟨hn, he, hg⟩
    rcases hf : ((List.range (hist.length + 1)).filter fun e ↦ decide (n ≤ e)).find?
        (fun e ↦ groupEndB P (hist.take n) (hist.take e)) with _ | e'
    · rw [List.find?_eq_none] at hf
      exact absurd hg (by simpa using hf e (by simp [List.mem_filter, List.mem_range]; omega))
    · have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
      congr 1
      rcases lt_trichotomy e' e with h | h | h
      · exact (groupEndB_unique hm.2 he hp hg h).elim
      · exact h
      · exact (groupEndB_unique hn (by omega) hg hp h).elim

/-- **Reading the groups from the boundaries is reading every pair of prefixes.** -/
theorem any_groupEndAt_iff (P : VerifierProgram Bool) (hist : List Ev) (dn : List Ev → Bool)
    (G : List Ev → List Ev → Bool) :
    ((List.range (hist.length + 1)).any fun n ↦ boundaryB (hist.take n) && dn (hist.take n) &&
        match groupEndAt P hist n with
        | some e => G (hist.take n) (hist.take e)
        | none => false) = true ↔
      (hist.inits.any fun h_e ↦ h_e.inits.any fun h ↦
        boundaryB h && groupEndB P h h_e && dn h && G h h_e) = true := by
  simp only [List.any_eq_true, List.mem_range, List.mem_inits, Bool.and_eq_true]
  constructor
  · rintro ⟨n, -, ⟨hb, hd⟩, hm⟩
    rcases he : groupEndAt P hist n with _ | e
    · rw [he] at hm; cases hm
    rw [he] at hm
    obtain ⟨hne, hel, hg⟩ := groupEndAt_eq_some_iff.1 he
    refine ⟨hist.take e, List.take_prefix _ _, hist.take n, ?_, ⟨⟨⟨hb, hg⟩, hd⟩, hm⟩⟩
    rw [show hist.take n = (hist.take e).take n by rw [List.take_take, Nat.min_eq_left hne]]
    exact List.take_prefix _ _
  · rintro ⟨h_e, hpe, h, hp, ⟨⟨⟨hb, hg⟩, hd⟩, hm⟩⟩
    have hle := hp.length_le
    have hel := hpe.length_le
    have he : h_e = hist.take h_e.length := List.prefix_iff_eq_take.1 hpe
    have hh : h = hist.take h.length := List.prefix_iff_eq_take.1 (hp.trans hpe)
    refine ⟨h.length, by omega, ⟨hh ▸ hb, hh ▸ hd⟩, ?_⟩
    rw [groupEndAt_eq_some_iff.2 ⟨hle, hel, by rw [← hh, ← he]; exact hg⟩]
    dsimp only
    rw [← hh, ← he]
    exact hm

/-! ## The checker -/

/-- The escape checker over every pair of prefixes of the computed listed history. -/
theorem escapeCheck_eq (d : List Ev → Bool) (prog : LeanIsaProgram) (input : PublicInput)
    (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof) :
    escapeCheck prog input d hash perm L π = (!collisionB prog hash L &&
      decide (Rom.verify hash perm (seedOf prog input) (programOf prog input) π = some true) &&
      (historyC prog input hash perm L π).inits.any fun h_e ↦ h_e.inits.any fun h ↦
        boundaryB h && groupEndB (programOf prog input) h h_e && d h && (!d h_e &&
          (!opensB h h_e || ((listedRoots (seededLeanVm prog input) hash perm L π).take (commits h).length).all
            (completeB (Extraction.answerPairs (listedTable prog hash L) (ivInput prog :: L)))))) := by
  unfold escapeCheck
  dsimp only
  congr 1
  exact Bool.eq_iff_iff.2 (any_groupEndAt_iff (programOf prog input)
    (historyC prog input hash perm L π) d fun h h_e ↦ !d h_e &&
      (!opensB h h_e || ((listedRoots (seededLeanVm prog input) hash perm L π).take (commits h).length).all
        (completeB (Extraction.answerPairs (listedTable prog hash L) (ivInput prog :: L)))))

/-- **The escape checker decides `WitnessEscape`**, for a doom predicate that
agrees with leanVM's on the listed history when the list has no collision. -/
theorem escapeCheck_iff (d : List Ev → Bool) (prog : LeanIsaProgram) (input : PublicInput)
    (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof)
    (hd : ¬ Collision prog hash L → ∀ h, h <+: listedHistory (seededLeanVm prog input) hash perm L π →
      (d h = true ↔ (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h)) :
    escapeCheck prog input d hash perm L π = true ↔
      ¬ Collision prog hash L ∧ WitnessEscape (seededLeanVm prog input) hash perm L π := by
  by_cases hcol : Collision prog hash L
  · have : collisionB prog hash L = true := (collisionB_iff hash L).mpr hcol
    simp [escapeCheck_eq, this, hcol]
  have hd := hd hcol
  have hb : collisionB prog hash L = false := by
    rw [← Bool.not_eq_true, collisionB_iff]
    exact hcol
  have hinj := answersInj_of_not_collision hcol
  have hcov : Extraction.MerkleProofs.KeysCover (listedTable prog hash L) (ivInput prog :: L) :=
    keysCover_listedAnswers hash (ivInput prog :: L)
  simp only [escapeCheck_eq, hb, Bool.not_false, Bool.true_and, historyC_eq hcol, ← Bool.and_assoc,
    List.any_eq_true, List.mem_inits, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, decide_eq_true_eq]
  simp only [hcol, not_false_eq_true, true_and, WitnessEscape, LeavesDoom, CompleteAt, Accepted]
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

/-- **The escape checker decides `WitnessEscape`.** -/
theorem escapeCheckDecides (d : List Ev → Bool) (prog : LeanIsaProgram) (input : PublicInput)
    (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof)
    (hd : ∀ h, h <+: listedHistory (seededLeanVm prog input) hash perm L π →
      (d h = true ↔ (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h)) :
    escapeCheck prog input d hash perm L π = true ↔
      ¬ Collision prog hash L ∧ WitnessEscape (seededLeanVm prog input) hash perm L π :=
  escapeCheck_iff d prog input hash perm L π fun _ ↦ hd

end
end Recursion

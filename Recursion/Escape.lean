/-
  Recursion.Escape

  Runs of the verifier program: prefixes of reachable histories, the end of a group of challenges,
  and the extracted history of a compiled run.
-/

module

public import RecursionStatement.Events
public import LeanVM.Protocol.EndToEnd.Sound.Runs
public import LeanVM.Protocol.EndToEnd.Sound.Extractor

/-!
# Reachable histories and group ends

The group of challenges that starts at the boundary `h` ends at `h_e` (`GroupEnd`,
`RecursionStatement.Events`) at the first history at or past `h` at which the program makes a
prover move or accepts. Between them the run only samples and opens (`NoBnd`); the next boundary
is `h_e` followed by the move.

* `reachable_of_prefix`, `after_of_prefix`, `wellShaped_of_reachable`: prefixes of reachable
  histories.
* `exists_groupEnd`: on an accepting run, every boundary's group has an end.
* `reachable_xrun`: with injective hash answers, a compiled run continuing an interactive run, from
  a state that holds the roots of its commitments, extends it to an interactive run.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom

@[expose] public section

/-! ## Interactive runs -/

section Runs

variable {P : VerifierProgram Bool}

theorem reachable_of_snoc {h : List Ev} {e : Ev} (hr : P.Reachable (h ++ [e])) :
    P.Reachable h := by
  generalize hx : h ++ [e] = x at hr
  cases hr with
  | nil => simp at hx
  | read _ hr _ => exact (List.append_inj' hx rfl).1 ▸ hr
  | sample _ hr _ => exact (List.append_inj' hx rfl).1 ▸ hr
  | grind hr _ => exact (List.append_inj' hx rfl).1 ▸ hr
  | commit _ hr _ _ => exact (List.append_inj' hx rfl).1 ▸ hr
  | query hr _ _ => exact (List.append_inj' hx rfl).1 ▸ hr

/-- Prefixes of interactive runs are interactive runs. -/
theorem reachable_of_prefix {h h' : List Ev} (hr : P.Reachable h') (hp : h <+: h') :
    P.Reachable h := by
  obtain ⟨t, rfl⟩ := hp
  induction t using List.reverseRecOn with
  | nil => simpa using hr
  | append_singleton t e ih =>
    rw [← List.append_assoc] at hr
    exact ih (reachable_of_snoc hr)

/-- A committed word of an interactive run is partly shaped. -/
theorem wellShaped_of_reachable {h : List Ev} {ht w : ℕ} {W : Word}
    (hr : P.Reachable (h ++ [Ev.commit ht w W])) : PartShaped w W := by
  generalize hx : h ++ [Ev.commit ht w W] = x at hr
  cases hr with
  | nil => simp at hx
  | commit word _ _ hw =>
    have he := (List.append_inj' hx rfl).2
    simp only [List.cons.injEq, Ev.commit.injEq, and_true] at he
    obtain ⟨-, rfl, rfl⟩ := he
    exact hw
  | read _ _ _ => have := (List.append_inj' hx rfl).2; simp at this
  | sample _ _ _ => have := (List.append_inj' hx rfl).2; simp at this
  | grind _ _ => have := (List.append_inj' hx rfl).2; simp at this
  | query _ _ _ => have := (List.append_inj' hx rfl).2; simp at this

/-- A history that runs on has a program at each of its prefixes. -/
theorem after_of_prefix {h hist : List Ev} {q : VerifierProgram Bool}
    (ha : P.after hist = some q) (hp : h <+: hist) : ∃ p, P.after h = some p := by
  obtain ⟨t, rfl⟩ := hp
  rw [VerifierProgram.after_append] at ha
  rcases hh : P.after h with _ | p
  · rw [hh] at ha; simp at ha
  · exact ⟨p, rfl⟩

/-- A proper prefix extends by the next event to a prefix. -/
theorem snoc_prefix {h hist : List Ev} (hp : h <+: hist) (hne : h ≠ hist) :
    ∃ e, h ++ [e] <+: hist := by
  obtain ⟨t, rfl⟩ := hp
  rcases t with _ | ⟨e, t⟩
  · simp at hne
  · exact ⟨e, t, by simp⟩

/-- At a node that is no move, an accepting history goes on by a sample or an opening, and
the history after it is no boundary. -/
theorem not_boundary_of_not_move {h hist : List Ev} {p : VerifierProgram Bool} {e : Ev}
    (hacc : P.after hist = some (.ret true)) (hp : h ++ [e] <+: hist)
    (ha : P.after h = some p) (hm : ¬ Move p) : ¬ Boundary (h ++ [e]) := by
  obtain ⟨q, hq⟩ := after_of_prefix hacc hp
  rw [VerifierProgram.after_append_single e ha] at hq
  cases p with
  | ret a => cases a <;> simp_all [Move, VerifierProgram.after]
  | fail => simp [VerifierProgram.after] at hq
  | read k => exact absurd trivial hm
  | grind b k => exact absurd trivial hm
  | commit ht w k => exact absurd trivial hm
  | sample k =>
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq
    exact not_boundary_append_sample h _
  | query i ps k =>
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq
    exact not_boundary_append_query h _

/-- **The group ends**: on an accepting history, from any point `h'` of the group started at
`h`, the run reaches the group's end. -/
theorem exists_groupEnd {hist : List Ev} (hacc : P.after hist = some (.ret true)) {h : List Ev} :
    ∀ (n : ℕ) (h' : List Ev), hist.length - h'.length < n → h' <+: hist → h <+: h' →
      NoBnd h h' → ∃ h_e, h' <+: h_e ∧ h_e <+: hist ∧ GroupEnd P h h_e
  | 0, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, h', hn, hp', hh', hnb => by
    obtain ⟨p, ha⟩ := after_of_prefix hacc hp'
    by_cases hm : Move p
    · exact ⟨h', List.prefix_refl _, hp', hh', hnb, p, ha, hm⟩
    · have hne : h' ≠ hist := by
        rintro rfl
        rw [hacc] at ha
        cases ha
        exact hm trivial
      obtain ⟨e, he⟩ := snoc_prefix hp' hne
      have hnb' := noBnd_trans hnb
        (noBnd_append_single (not_boundary_of_not_move hacc he ha hm)) (List.prefix_append _ _)
      obtain ⟨h_e, h1, h2, h3⟩ := exists_groupEnd hacc n (h' ++ [e])
        (by have := he.length_le; simp at this ⊢; omega) he
        (hh'.trans (List.prefix_append _ _)) hnb'
      exact ⟨h_e, (List.prefix_append _ _).trans h1, h2, h3⟩

end Runs

/-! ## Extracted histories -/

section Extracted

variable {H : Bytes → Option Digest} {F : KeccakState → Option KeccakState}
  {P : VerifierProgram Bool}

/-- With injective hash answers, a compiled run continuing an interactive run, from a state that
holds the roots of its commitments, extends it to an interactive run. -/
theorem reachable_xrun (hH : AnswersInj H) :
    ∀ (p : VerifierProgram Bool) (s : VerifierProgramState) (h : List Ev) {a : Bool}
      {s' : VerifierProgramState} {hist : List Ev},
      xrun H F p s h = some (a, s', hist) → RootsInv H s h → P.Reachable h →
        P.after h = some p → P.Reachable hist
  | .ret a, s, h, _, _, _, hx, _, hr, _ => by
    simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hx
    rw [← hx.2.2]
    exact hr
  | .fail, s, h, _, _, _, hx, _, _, _ => by simp [xrun] at hx
  | .read k, s, h, _, _, _, hx, hR, hr, ha => by
    simp only [xrun] at hx
    split at hx
    · simp at hx
    · rename_i x xs _
      simp only [Option.bind_eq_some_iff] at hx
      obtain ⟨sp, -, hx⟩ := hx
      exact reachable_xrun hH (k x) _ _ hx (rootsInv_append_read hR x sp xs) (hr.read x ha)
        (after_read_step ha x)
  | .sample k, s, h, _, _, _, hx, hR, hr, ha => by
    simp only [xrun, Option.bind_eq_some_iff] at hx
    obtain ⟨r, -, hx⟩ := hx
    exact reachable_xrun hH (k r.1) _ _ hx (rootsInv_append_sample hR r.1 r.2) (hr.sample r.1 ha)
      (after_sample_step ha r.1)
  | .grind bits k, s, h, _, _, _, hx, hR, hr, ha => by
    simp only [xrun] at hx
    split at hx
    · simp at hx
    · rename_i n xs _
      simp only [Option.bind_eq_some_iff] at hx
      obtain ⟨sp, -, r, -, hx⟩ := hx
      split at hx
      · exact reachable_xrun hH k _ _ hx (rootsInv_append_grind hR bits r.2 xs) (hr.grind ha)
          (after_grind_step ha)
      · simp at hx
  | .commit ht w k, s, h, _, _, _, hx, hR, hr, ha => by
    simp only [xrun] at hx
    split at hx
    · rename_i x0 x1 xs _
      simp only [Option.bind_eq_some_iff] at hx
      obtain ⟨sp0, -, sp1, -, hx⟩ := hx
      split at hx
      · rename_i root _
        exact reachable_xrun hH k _ _ hx (rootsInv_append_commit hR root ht w sp1 xs)
          (hr.commit (extract H root ht w) ha (partShaped_extract _ _ _ _))
          (after_commit_step ha _)
      · simp at hx
    · simp at hx
  | .query i ps k, s, h, _, _, _, hx, hR, hr, ha => by
    simp only [xrun] at hx
    split at hx
    · next root ht w phase rest hroot _ =>
      split at hx
      · next rows ho =>
        exact reachable_xrun hH (k rows) _ _ hx (rootsInv_append_query hR rows rest)
          (hr.query ha (answer_of_openPhase hH hR hroot ho)) (after_query_step ha rows)
      · simp at hx
    · simp at hx

end Extracted

end
end Recursion

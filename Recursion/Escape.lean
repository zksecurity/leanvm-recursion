/-
  Recursion.Escape

  Escape from doom: on an accepted run, a doomed boundary implies a group of challenges that
  starts in doom and ends outside it.
-/

module

public import RecursionStatement.Events
public import LeanVM.Protocol.EndToEnd.Sound.Runs
public import LeanVM.Protocol.EndToEnd.Sound.Extractor

/-!
# Escape from doom

leanVM's random-oracle theorem (`LeanVM.Protocol.Compile.Rom.final_ineq`) follows an accepted
run group by group: prover moves keep doom (`Cert.read`, `Cert.grind`, `Cert.commit`) and the
verdict refutes it (`Cert.final`), so from a doomed boundary some group of challenges leaves doom.
That step is a case split inside `Compile.Rom.from_boundary`, threaded through the log's
invariants. Here it is a lemma of its own, about histories alone.

The group of challenges that starts at the boundary `h` ends at `h_e` (`GroupEnd`,
`RecursionStatement.Events`) at the first history at or past `h` at which the program makes a
prover move or accepts. Between them the run only samples and opens (`NoBnd`); the next boundary
is `h_e` followed by the move.

* `escape_of_reachable`: an accepting interactive run with a doomed boundary has an escape.
* `reachable_extractedHistory`: with injective hash answers, the extracted history of an accepted
  compiled run is an interactive run (openings read the extracted words, `answer_of_openPhase`).
* `escape_of_doomedRun`: hence an accepted compiled run whose extracted history has a doomed
  boundary has an escape, its challenges the permutation answers and its openings the hash
  answers.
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

/-- From a doomed boundary at or past `h₀`, some group leaves doom. -/
theorem escape_from (C : Cert P) {hist : List Ev} (hr : P.Reachable hist)
    (hacc : P.after hist = some (.ret true)) {h₀ : List Ev} :
    ∀ (n : ℕ) (h : List Ev), hist.length - h.length < n → h <+: hist → h₀.length ≤ h.length →
      Boundary h → C.D h →
      ∃ h h_e, h₀.length ≤ h.length ∧ h_e <+: hist ∧ Boundary h ∧ GroupEnd P h h_e ∧ C.D h ∧
        ¬ C.D h_e
  | 0, _, hn, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, h, hn, hp, hl, hb, hD => by
    obtain ⟨h_e, -, hpe, hg⟩ := exists_groupEnd hacc (hist.length - h.length + 1) h
      (Nat.lt_succ_self _) hp (List.prefix_refl _) (noBnd_refl h)
    by_cases hDe : C.D h_e
    · obtain ⟨hhe, -, p, ha, hm⟩ := hg
      have hre := reachable_of_prefix hr hpe
      by_cases hret : p = .ret true
      · subst hret
        exact absurd hDe (C.final hre ha)
      have hne : h_e ≠ hist := by
        rintro rfl
        rw [hacc] at ha
        cases ha
        exact hret rfl
      obtain ⟨e, he⟩ := snoc_prefix hpe hne
      obtain ⟨q, hq⟩ := after_of_prefix hacc he
      rw [VerifierProgram.after_append_single e ha] at hq
      have hre' := reachable_of_prefix hr he
      have hlen : h.length ≤ h_e.length := hhe.length_le
      have hlen' := he.length_le
      simp only [List.length_append, List.length_singleton] at hlen'
      have step : Boundary (h_e ++ [e]) → C.D (h_e ++ [e]) →
          ∃ h h_e, h₀.length ≤ h.length ∧ h_e <+: hist ∧ Boundary h ∧ GroupEnd P h h_e ∧
            C.D h ∧ ¬ C.D h_e := fun hb' hD' ↦
        escape_from C hr hacc n (h_e ++ [e]) (by simp; omega) he (by simp; omega) hb' hD'
      cases p with
      | ret a => cases a <;> simp_all [Move]
      | fail => exact absurd hm id
      | sample k => exact absurd hm id
      | query i ps k => exact absurd hm id
      | read k =>
        cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq
        exact step (boundary_append_read _ _) (C.read _ hre ha hDe)
      | grind b k =>
        cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq
        rename_i b'
        by_cases hbb : b = b'
        · subst hbb
          exact step (boundary_append_grind _ _) (C.grind hre ha hDe)
        · simp [hbb] at hq
      | commit ht w k =>
        cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq
        rename_i ht' w' W
        by_cases hs : ht = ht' ∧ w = w'
        · obtain ⟨rfl, rfl⟩ := hs
          exact step (boundary_append_commit _ _ _ _)
            (C.commit W hre ha (wellShaped_of_reachable hre') hDe)
        · simp [hs] at hq
    · exact ⟨h, h_e, hl, hpe, hb, hg, hD, hDe⟩

/-- **Escape from doom on an interactive run.** On an accepting interactive run, a doomed
boundary is followed by a group that starts at a doomed boundary and ends outside doom. -/
theorem escape_of_reachable (C : Cert P) {hist : List Ev} (hr : P.Reachable hist)
    (hacc : P.after hist = some (.ret true)) {h₀ : List Ev} (hp : h₀ <+: hist)
    (hb : Boundary h₀) (hD : C.D h₀) :
    ∃ h h_e, h₀.length ≤ h.length ∧ h_e <+: hist ∧ Boundary h ∧ GroupEnd P h h_e ∧ C.D h ∧
      ¬ C.D h_e :=
  escape_from C hr hacc _ h₀ (Nat.lt_succ_self _) hp le_rfl hb hD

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

/-- **The extracted history of an accepted run is an interactive run**, when the hash answers
are injective. -/
theorem reachable_extractedHistory {σ : Seed} {π : Proof} (hH : AnswersInj H)
    (hv : Rom.verify H F σ P π = some true) : P.Reachable (extractedHistory H F σ P π) := by
  obtain ⟨seed, s, -, hx⟩ := xrun_of_verify hv
  exact reachable_xrun hH P _ [] hx (by simp [RootsInv, commits]) .nil
    (by simp [VerifierProgram.after])

/-- **Escape from doom on an accepted run.** With injective hash answers, if a boundary of the
extracted history of an accepted run is doomed, some group of the history, at or past it, starts
at a doomed boundary and ends outside doom. -/
theorem escape_of_doomedRun (C : Cert P) {σ : Seed} {π : Proof} (hH : AnswersInj H)
    (hv : Rom.verify H F σ P π = some true) {h₀ : List Ev}
    (hp : h₀ <+: extractedHistory H F σ P π) (hb : Boundary h₀) (hD : C.D h₀) :
    ∃ h h_e, h₀.length ≤ h.length ∧ h_e <+: extractedHistory H F σ P π ∧ Boundary h ∧
      GroupEnd P h h_e ∧ C.D h ∧ ¬ C.D h_e :=
  escape_of_reachable C (reachable_extractedHistory hH hv)
    (LeanVM.Protocol.EndToEnd.Sound.after_extractedHistory H F hv).1 hp hb hD

end Extracted

end
end Recursion

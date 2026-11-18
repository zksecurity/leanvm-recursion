/-
  Recursion.Split.AnyTest

  A group test for each statement of one program, read as a group test of leanVM's program of
  every statement.
-/

module

public import Recursion.Split.Interface

/-!
# A test of every statement

leanVM's random-oracle theorem decodes the runs of every statement with one program,
`anyProgram`, which reads the statement (`stmtHistory`) and then runs that statement's verifier.
A family of group tests over the public inputs of one program `prog` is a group test of
`anyProgram` (`anyTest`): doom at a history is the test's doom past the root of a statement of
`prog`, and false elsewhere (`anyTestD_iff`), as leanVM's `anyCert` does with certificates. The
batch, the locality and the sparsity are the statement's, past its root.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

@[expose] public section

attribute [local irreducible] instFintypeDigest instFintypeKState

variable (prog : LeanIsaProgram)

/-- The root of a statement of `prog`. -/
abbrev rootOf (input : PublicInput) : List Ev := stmtHistory (prog, input)

theorem after_rootOf (input : PublicInput) :
    anyProgram.after (rootOf prog input) = some (programOf prog input) :=
  after_stmtHistory (prog, input)

theorem after_rootOf_append (input : PublicInput) (h : List Ev) :
    anyProgram.after (rootOf prog input ++ h) = (programOf prog input).after h := by
  rw [after_append_eq, after_rootOf, Option.bind_some]

theorem rootOf_ne_nil (input : PublicInput) : rootOf prog input ≠ [] := by
  simp [rootOf, stmtHistory, stmtScalars]

theorem boundary_rootOf (input : PublicInput) : Boundary (rootOf prog input) :=
  boundary_map_read (by simp [stmtScalars])

theorem boundary_rootOf_append {input : PublicInput} {h : List Ev} :
    Boundary (rootOf prog input ++ h) ↔ Boundary h := by
  rcases List.eq_nil_or_concat h with rfl | ⟨h', e, rfl⟩
  · simp only [List.append_nil]
    exact ⟨fun _ ↦ trivial, fun _ ↦ boundary_rootOf prog input⟩
  · rw [List.concat_eq_append, ← List.append_assoc]
    cases e with
    | read x => exact ⟨fun _ ↦ boundary_append_read _ _, fun _ ↦ boundary_append_read _ _⟩
    | grind b => exact ⟨fun _ ↦ boundary_append_grind _ _, fun _ ↦ boundary_append_grind _ _⟩
    | commit ht w W =>
      exact ⟨fun _ ↦ boundary_append_commit _ _ _ _, fun _ ↦ boundary_append_commit _ _ _ _⟩
    | sample c =>
      exact ⟨fun h ↦ absurd h (not_boundary_append_sample _ _),
        fun h ↦ absurd h (not_boundary_append_sample _ _)⟩
    | query rows =>
      exact ⟨fun h ↦ absurd h (not_boundary_append_query _ _),
        fun h ↦ absurd h (not_boundary_append_query _ _)⟩

theorem take_rootOf_append {input : PublicInput} {h : List Ev} {n : ℕ}
    (hn : (rootOf prog input).length ≤ n) :
    (rootOf prog input ++ h).take n = rootOf prog input ++ h.take (n - (rootOf prog input).length) := by
  rw [List.take_append, List.take_of_length_le hn]

theorem noBnd_rootOf_append {input : PublicInput} {h h' : List Ev} :
    NoBnd (rootOf prog input ++ h) (rootOf prog input ++ h') ↔ NoBnd h h' := by
  constructor
  · intro hnb n h1 h2 hb
    apply hnb (n + (rootOf prog input).length) (by simp; omega) (by simp; omega)
    rw [take_rootOf_append prog (by omega), Nat.add_sub_cancel, boundary_rootOf_append]
    exact hb
  · intro hnb n h1 h2 hb
    simp only [List.length_append] at h1 h2
    rw [take_rootOf_append prog (by omega), boundary_rootOf_append] at hb
    exact hnb (n - (rootOf prog input).length) (by omega) (by omega) hb

theorem rootOf_inj {input input' : PublicInput} {h : List Ev} (h1 : rootOf prog input <+: h)
    (h2 : rootOf prog input' <+: h) : input = input' := by
  have := stmt_eq_of_prefix h1 h2
  exact (Prod.mk.inj this).2

variable {w : ℕ} {δ : ℝ≥0∞}

/-- Doom of every statement of `prog`: past a statement's root, the statement's test. -/
def anyTestD (G : (input : PublicInput) → GroupTest (programOf prog input) w δ) (T : Tables)
    (h : List Ev) : Prop :=
  ∃ input h', h = rootOf prog input ++ h' ∧ (G input).D T h'

theorem anyTestD_iff (G : (input : PublicInput) → GroupTest (programOf prog input) w δ)
    (T : Tables) (input : PublicInput) (h : List Ev) :
    anyTestD prog G T (rootOf prog input ++ h) ↔ (G input).D T h := by
  constructor
  · rintro ⟨input', h', he, hD⟩
    have : input' = input :=
      rootOf_inj prog (List.prefix_append (rootOf prog input') h') (he ▸ List.prefix_append _ _)
    subst this
    rwa [List.append_cancel_left he]
  · intro hD; exact ⟨input, h, rfl, hD⟩

open Classical in
/-- The batch of the group from a history: its statement's, past its root. -/
noncomputable def anyTestKeys (G : (input : PublicInput) → GroupTest (programOf prog input) w δ)
    (h : List Ev) : Finset HalfQuery :=
  if hx : ∃ input, rootOf prog input <+: h then
    (G hx.choose).keys (h.drop (rootOf prog hx.choose).length)
  else ∅

theorem anyTestKeys_eq (G : (input : PublicInput) → GroupTest (programOf prog input) w δ)
    (input : PublicInput) (h : List Ev) :
    anyTestKeys prog G (rootOf prog input ++ h) = (G input).keys h := by
  classical
  have hx : ∃ input', rootOf prog input' <+: rootOf prog input ++ h :=
    ⟨input, List.prefix_append _ _⟩
  rw [anyTestKeys, dite_eq_left_of_eq_true (eq_true hx)]
  have : hx.choose = input := rootOf_inj prog hx.choose_spec (List.prefix_append _ _)
  rw [this, List.drop_left]

theorem reachable_of_rootOf {input : PublicInput} {h : List Ev}
    (hr : anyProgram.Reachable (rootOf prog input ++ h)) : (programOf prog input).Reachable h :=
  reachable_drop (after_rootOf prog input) (commits_stmtHistory _) hr h rfl

/-- **A test of every statement**: the family's tests past the statements' roots. -/
noncomputable def anyTest (G : (input : PublicInput) → GroupTest (programOf prog input) w δ) :
    GroupTest anyProgram w δ where
  D := anyTestD prog G
  keys := anyTestKeys prog G
  card_keys := by
    intro h hr hb
    by_cases hx : ∃ input, rootOf prog input <+: h
    · obtain ⟨input, t, rfl⟩ := hx
      rw [anyTestKeys_eq]
      exact (G input).card_keys t (reachable_of_rootOf prog hr)
        ((boundary_rootOf_append prog).mp hb)
    · classical
      rw [anyTestKeys, dite_eq_right_of_eq_false (eq_false hx)]
      simp
  reads := by
    intro h hr hb T T' hT h' hh' hnb
    by_cases hx : ∃ input, rootOf prog input <+: h
    · obtain ⟨input, hi⟩ := hx
      obtain ⟨t, rfl⟩ := hi
      obtain ⟨t', rfl⟩ := hh'
      rw [List.append_assoc, anyTestD_iff, anyTestD_iff]
      refine (G input).reads t (reachable_of_rootOf prog hr) ((boundary_rootOf_append prog).mp hb)
        T T' (fun q hq ↦ hT q (by rw [anyTestKeys_eq]; exact hq)) (t ++ t')
        (List.prefix_append _ _) ?_
      rw [List.append_assoc] at hnb
      exact (noBnd_rootOf_append prog).mp hnb
    · have hno : ∀ T₀ : Tables, ¬ anyTestD prog G T₀ h' := by
        rintro T₀ ⟨input, t, rfl, -⟩
        by_cases hl : (rootOf prog input).length ≤ h.length
        · exact hx ⟨input, List.prefix_of_prefix_length_le (List.prefix_append _ _) hh' hl⟩
        · apply hnb (rootOf prog input).length (by omega) (by simp)
          rw [List.take_left]
          exact boundary_rootOf prog input
      exact ⟨fun h1 ↦ absurd h1 (hno T), fun h1 ↦ absurd h1 (hno T')⟩
  sparse := by
    intro T h p hr hb ha hD
    obtain ⟨input, t, rfl, hDt⟩ := hD
    rw [esc_drop (h₀ := rootOf prog input) (commits_stmtHistory _) (anyTestD_iff prog G T input),
      grindBits_stmt]
    exact (G input).sparse T (reachable_of_rootOf prog hr) ((boundary_rootOf_append prog).mp hb)
      (by rw [← after_rootOf_append]; exact ha) hDt

end
end Recursion.Split

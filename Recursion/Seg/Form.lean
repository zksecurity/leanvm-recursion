/-
  Recursion.Seg.Form

  Families of executable dooms that read their parameter only through a list: at every point of a
  history, a conjunction over the list with one test.
-/

module

public import RecursionStatement.Doom

/-!
# Conjunctions over a list

A family of Booleans `A θ`, indexed by a parameter `θ : Θ`, has the form `b && (L θ).all f` when one
Boolean `b` and one test `f` give it at every `θ` (`AllForm L A`). A family of history predicates
has this form at every prefix of a history `H` (`FormH L H P`), a family of executable dooms at every
point `(h₀, l)` with `h₀ ++ l` a prefix of `H` (`FormD L H d`). Two parameters with the same list
then give the same value (`AllForm.eq`).

The form is kept by `&&`, by `||` with a constant, by conditions on data, and by the rules `bindB`,
`frameB`, `readB`, `oneB`, `sampleB`, `queryB`, `noMoveB` (`formD_bindB`, ...), which evaluate their
parts at prefixes of the point. A doom that does not depend on the parameter has it (`formD_const`).
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front
open Recursion.Doom

@[expose] public section

variable {Θ γ : Type} (L : Θ → List γ)

/-- **A family of Booleans is a conjunction over `L`**: one Boolean and one test give it at every
parameter. -/
def AllForm (A : Θ → Bool) : Prop := ∃ (b : Bool) (f : γ → Bool), ∀ θ, A θ = (b && (L θ).all f)

/-- **A family of history predicates is a conjunction over `L`** at every prefix of `H`. -/
def FormH (H : List Ev) (P : Θ → List Ev → Bool) : Prop :=
  ∀ h, h <+: H → AllForm L fun θ ↦ P θ h

/-- **A family of executable dooms is a conjunction over `L`** at every point inside `H`. -/
def FormD (H : List Ev) (d : Θ → List Ev → List Ev → Bool) : Prop :=
  ∀ h₀ l, h₀ ++ l <+: H → AllForm L fun θ ↦ d θ h₀ l

variable {L}

/-- Two parameters with the same list give the same value. -/
theorem AllForm.eq {A : Θ → Bool} (hA : AllForm L A) {θ θ' : Θ} (he : L θ = L θ') : A θ = A θ' := by
  obtain ⟨b, f, hf⟩ := hA
  rw [hf θ, hf θ', he]

theorem allForm_const (b : Bool) : AllForm L fun _ : Θ ↦ b :=
  ⟨b, fun _ ↦ true, fun θ ↦ by simp⟩

theorem allForm_all (f : γ → Bool) : AllForm L fun θ ↦ (L θ).all f :=
  ⟨true, f, fun θ ↦ by simp⟩

theorem AllForm.and {A B : Θ → Bool} (hA : AllForm L A) (hB : AllForm L B) :
    AllForm L fun θ ↦ A θ && B θ := by
  obtain ⟨b, f, hf⟩ := hA
  obtain ⟨b', f', hf'⟩ := hB
  refine ⟨b && b', fun x ↦ f x && f' x, fun θ ↦ ?_⟩
  show (A θ && B θ) = _
  rw [hf θ, hf' θ]
  induction L θ with
  | nil => cases b <;> cases b' <;> rfl
  | cons x xs ih =>
    simp only [List.all_cons] at ih ⊢
    cases b <;> cases b' <;> cases f x <;> cases f' x <;> simp_all

theorem AllForm.const_or (c : Bool) {A : Θ → Bool} (hA : AllForm L A) :
    AllForm L fun θ ↦ c || A θ := by
  cases c
  · simpa using hA
  · simpa using allForm_const (L := L) true

theorem AllForm.ite (c : Prop) [Decidable c] {A B : Θ → Bool} (hA : AllForm L A)
    (hB : AllForm L B) : AllForm L fun θ ↦ if c then A θ else B θ := by
  by_cases hc : c
  · simpa [hc] using hA
  · simpa [hc] using hB

theorem AllForm.congr {A B : Θ → Bool} (hA : AllForm L A) (he : ∀ θ, A θ = B θ) : AllForm L B := by
  obtain ⟨b, f, hf⟩ := hA
  exact ⟨b, f, fun θ ↦ (he θ).symm.trans (hf θ)⟩

variable {H : List Ev}

theorem prefix_of_append_prefix {h₀ l l₁ : List Ev} (hl : l₁ <+: l) (hH : h₀ ++ l <+: H) :
    h₀ ++ l₁ <+: H :=
  (List.prefix_append_right_inj h₀ |>.2 hl).trans hH

theorem formD_const (d : List Ev → List Ev → Bool) : FormD L H fun _ : Θ ↦ d :=
  fun _ _ _ ↦ allForm_const _

theorem formH_const (P : List Ev → Bool) : FormH L H fun _ : Θ ↦ P :=
  fun _ _ ↦ allForm_const _

theorem FormH.and {P Q : Θ → List Ev → Bool} (hP : FormH L H P) (hQ : FormH L H Q) :
    FormH L H fun θ h ↦ P θ h && Q θ h :=
  fun h hh ↦ (hP h hh).and (hQ h hh)

theorem FormD.ite (c : Prop) [Decidable c] {d d' : Θ → List Ev → List Ev → Bool}
    (hd : FormD L H d) (hd' : FormD L H d') : FormD L H fun θ ↦ if c then d θ else d' θ := by
  by_cases hc : c
  · simpa [hc] using hd
  · simpa [hc] using hd'

theorem formD_bindB {α : Type} (p : VerifierProgram α) {dS : Θ → List Ev → List Ev → Bool}
    {dF : α → Θ → List Ev → List Ev → Bool} (hS : FormD L H dS)
    (hF : ∀ a, (∃ h₀ l₁, h₀ ++ l₁ <+: H ∧ p.after l₁ = some (.ret a)) → FormD L H (dF a)) :
    FormD L H fun θ ↦ bindB p (dS θ) fun a ↦ dF a θ := by
  intro h₀ l hH
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · exact (hS h₀ l hH).congr fun θ ↦ by simp only [bindB, hs]
  · obtain ⟨rfl, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
    by_cases hl₂ : l₂ = []
    · subst hl₂
      refine (hS h₀ l₁ (by simpa using hH)).congr fun θ ↦ ?_
      simp only [bindB, hs, List.isEmpty_nil, ↓reduceIte]
    · have hF' := hF a ⟨h₀, l₁, prefix_of_append_prefix (List.prefix_append _ _) hH, ha⟩
        (h₀ ++ l₁) l₂ (by simpa using hH)
      refine hF'.congr fun θ ↦ ?_
      have : l₂.isEmpty = false := by simpa using hl₂
      simp only [bindB, hs, this, Bool.false_eq_true, ↓reduceIte]

theorem formD_frameB {j : Θ → List Ev → Bool} {dS : Θ → List Ev → List Ev → Bool}
    (hj : FormH L H j) (hS : FormD L H dS) : FormD L H fun θ ↦ frameB (j θ) (dS θ) :=
  fun h₀ l hH ↦ ((hj h₀ ((List.prefix_append h₀ l).trans hH)).and (hS h₀ l hH)).congr fun _ ↦ rfl

theorem formD_readB {post : Θ → E → List Ev → Bool} (hp : ∀ x, FormH L H fun θ ↦ post θ x) :
    FormD L H fun θ ↦ readB (post θ) := by
  intro h₀ l hH
  rcases l with _ | ⟨e, _ | ⟨e', l'⟩⟩
  · exact allForm_const true
  · cases e
    case read x => exact hp x _ hH
    all_goals exact allForm_const true
  · cases e <;> exact allForm_const true

theorem formD_sampleB {post : Θ → E → List Ev → Bool} (hp : ∀ x, FormH L H fun θ ↦ post θ x) :
    FormD L H fun θ ↦ sampleB (post θ) := by
  intro h₀ l hH
  rcases l with _ | ⟨e, _ | ⟨e', l'⟩⟩
  · exact allForm_const true
  · cases e
    case sample x => exact hp x _ hH
    all_goals exact allForm_const true
  · cases e <;> exact allForm_const true

theorem formD_oneB {post : Θ → List Ev → Bool} (hp : FormH L H post) :
    FormD L H fun θ ↦ oneB (post θ) := by
  intro h₀ l hH
  rcases l with _ | ⟨e, _ | ⟨e', l'⟩⟩
  · exact allForm_const true
  · exact hp _ hH
  · exact allForm_const true

theorem formD_queryB {post : Θ → List (List K) → List Ev → Bool}
    (hp : ∀ rows, FormH L H fun θ ↦ post θ rows) : FormD L H fun θ ↦ queryB (post θ) := by
  intro h₀ l hH
  rcases l with _ | ⟨e, _ | ⟨e', l'⟩⟩
  · exact allForm_const true
  · cases e
    case query rows => exact hp rows _ hH
    all_goals exact allForm_const true
  · cases e <;> exact allForm_const true

theorem formD_noMoveB {α : Type} (p : VerifierProgram α) {post : Θ → α → List Ev → Bool}
    (hp : ∀ a, FormH L H fun θ ↦ post θ a) : FormD L H fun θ ↦ noMoveB p (post θ) := by
  intro h₀ l hH
  rcases hq : p.after l with _ | q
  · exact (allForm_const true).congr fun θ ↦ by simp only [noMoveB, hq]
  · cases q
    case ret a => exact (hp a _ hH).congr fun θ ↦ by simp only [noMoveB, hq]
    all_goals exact (allForm_const true).congr fun θ ↦ by simp only [noMoveB, hq]

theorem formD_noneB : FormD L H fun _ : Θ ↦ noneB := formD_const _

/-! ## The first word of a prefix -/

theorem firstWord_of_prefix {h H : List Ev} (hh : h <+: H) :
    firstWord h = none ∨ firstWord h = firstWord H := by
  rcases hW : firstWord h with _ | W
  · exact .inl rfl
  · obtain ⟨t, rfl⟩ := hh
    exact .inr (firstWord_append hW t).symm

/-- `hdoomB` over a list of candidates of the first word, a conjunction over `L` wherever the
first word of `H` gives one. -/
theorem formH_hdoomB {ι X : Type} {O : ι → Type} (cl : Word → List (∀ i, O i))
    (r : Θ → X → (∀ i, O i) → Bool) (x : X)
    (hr : ∀ W, firstWord H = some W → AllForm L fun θ ↦ (cl W).all fun o ↦ !r θ x o) :
    FormH L H fun θ ↦ hdoomB cl (r θ) x := by
  intro h hh
  rcases firstWord_of_prefix hh with hn | he
  · exact (allForm_const false).congr fun θ ↦ by simp [hdoomB, hn]
  · rcases hW : firstWord h with _ | W
    · exact (allForm_const false).congr fun θ ↦ by simp [hdoomB, hW]
    · exact (hr W (he ▸ hW)).congr fun θ ↦ by simp [hdoomB, hW]

/-- A conjunction over the candidates of the first word from a list source, a conjunction over
`L` wherever the first word of `H` gives one. -/
theorem formH_firstCandsWith {O : Type} (cl : Word → List O) (P : Θ → O → Bool)
    (hr : ∀ W, firstWord H = some W → AllForm L fun θ ↦ (cl W).all (P θ)) :
    FormH L H fun θ h ↦ (firstCandsWith cl h).all (P θ) := by
  intro h hh
  rcases firstWord_of_prefix hh with hn | he
  · exact (allForm_const true).congr fun θ ↦ by simp [firstCandsWith, hn]
  · rcases hW : firstWord h with _ | W
    · exact (allForm_const true).congr fun θ ↦ by simp [firstCandsWith, hW]
    · exact (hr W (he ▸ hW)).congr fun θ ↦ by simp [firstCandsWith, hW]

end
end Recursion.Seg

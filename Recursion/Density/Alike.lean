/-
  Recursion.Density.Alike

  Histories alike up to the committed words, and what of a program does not see the words.
-/

module

public import RecursionStatement.Doom
public import Recursion.Doom.Rules

/-!
# Histories alike up to the words

`SameEv e e'`: the events are equal, or are commitments of the same shape. `SameH h h'`: the
histories are alike event by event. The verifier's programs never read a committed word (a
commitment node continues with the same program whatever the word), so on alike histories a
program is at the same node (`after_sameH`) and returns at the same point with the same value,
splitting the histories into alike parts (`retSplit_sameH`). The shapes of the commitments, hence
`stackShapeB`, `shapeOKB` and whether there is a first word, are alike too.
-/

namespace Recursion.Density

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front Recursion.Doom

@[expose] public section

/-- **Two events alike up to the committed words.** -/
def SameEv : Ev → Ev → Prop
  | e, e' => e = e' ∨ ∃ ht w W W', e = .commit ht w W ∧ e' = .commit ht w W'

/-- **Two histories alike up to the committed words.** -/
def SameH : List Ev → List Ev → Prop := List.Forall₂ SameEv

theorem sameEv_refl (e : Ev) : SameEv e e := .inl rfl

theorem SameEv.symm {e e' : Ev} (h : SameEv e e') : SameEv e' e := by
  rcases h with rfl | ⟨ht, w, W, W', rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨ht, w, W', W, rfl, rfl⟩

theorem sameH_refl (h : List Ev) : SameH h h :=
  List.forall₂_same.2 fun e _ ↦ sameEv_refl e

theorem SameH.symm {h h' : List Ev} (hs : SameH h h') : SameH h' h :=
  List.Forall₂.flip (hs.imp fun _ _ he ↦ he.symm)

theorem SameH.length_eq {h h' : List Ev} (hs : SameH h h') : h.length = h'.length :=
  List.Forall₂.length_eq hs

theorem SameH.append {a a' b b' : List Ev} (ha : SameH a a') (hb : SameH b b') :
    SameH (a ++ b) (a' ++ b') :=
  List.rel_append ha hb

theorem SameH.take {h h' : List Ev} (hs : SameH h h') (n : ℕ) : SameH (h.take n) (h'.take n) :=
  List.forall₂_take n hs

theorem SameH.drop {h h' : List Ev} (hs : SameH h h') (n : ℕ) : SameH (h.drop n) (h'.drop n) :=
  List.forall₂_drop n hs

theorem sameH_nil_left {h' : List Ev} (hs : SameH [] h') : h' = [] :=
  List.forall₂_nil_left_iff.1 hs

/-- **A history alike to a concatenation splits into alike parts.** -/
theorem SameH.split {a b h' : List Ev} (hs : SameH (a ++ b) h') :
    SameH a (h'.take a.length) ∧ SameH b (h'.drop a.length) ∧
      h' = h'.take a.length ++ h'.drop a.length := by
  have h1 := hs.take a.length
  have h2 := hs.drop a.length
  simp only [List.take_left', List.drop_left'] at h1 h2
  exact ⟨h1, h2, (List.take_append_drop _ _).symm⟩

theorem sameH_singleton_read {x : E} {h' : List Ev} (hs : SameH [Ev.read x] h') :
    h' = [Ev.read x] := by
  rcases hs with _ | ⟨he, hn⟩
  rw [sameH_nil_left hn]
  rcases he with rfl | ⟨_, _, _, _, h, _⟩
  · rfl
  · cases h

/-! ## Programs on alike histories -/

variable {α : Type}

theorem after_single_sameEv {e e' : Ev} (he : SameEv e e') (p : VerifierProgram α) :
    p.after [e] = p.after [e'] := by
  rcases he with rfl | ⟨ht, w, W, W', rfl, rfl⟩
  · rfl
  · cases p <;> simp only [VerifierProgram.after]

/-- **A program is at the same node on alike histories.** -/
theorem after_sameH {l l' : List Ev} (hs : SameH l l') :
    ∀ p : VerifierProgram α, p.after l = p.after l' := by
  induction hs with
  | nil => intro p; rfl
  | @cons e e' es es' he _ ih =>
    intro p
    rw [← List.singleton_append, VerifierProgram.after_append, ← List.singleton_append (l := es'),
      VerifierProgram.after_append, after_single_sameEv he]
    congr 1
    funext q
    exact ih q

/-- **A program returns at the same point on alike histories**, with the same value, splitting
them into alike parts. -/
theorem retSplit_sameH {l l' : List Ev} (hs : SameH l l') (p : VerifierProgram α) {a : α}
    {l₁ l₂ : List Ev} (h : p.retSplit l = some (a, l₁, l₂)) :
    p.retSplit l' = some (a, l'.take l₁.length, l'.drop l₁.length) ∧
      SameH l₁ (l'.take l₁.length) ∧ SameH l₂ (l'.drop l₁.length) := by
  obtain ⟨rfl, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 h
  obtain ⟨h1, h2, h3⟩ := hs.split
  refine ⟨VerifierProgram.retSplit_eq_some_iff.2 ⟨h3, ?_⟩, h1, h2⟩
  rw [← after_sameH h1]
  exact ha

theorem retSplit_none_sameH {l l' : List Ev} (hs : SameH l l') (p : VerifierProgram α)
    (h : p.retSplit l = none) : p.retSplit l' = none := by
  rcases h' : p.retSplit l' with _ | ⟨a, l₁, l₂⟩
  · rfl
  · have := (retSplit_sameH hs.symm p h').1
    rw [h] at this
    cases this

/-! ## Shapes on alike histories -/

/-- The shapes of the commitments. -/
def shapes (cs : List (ℕ × ℕ × Word)) : List (ℕ × ℕ) := cs.map fun c ↦ (c.1, c.2.1)

theorem shapes_append (a b : List (ℕ × ℕ × Word)) : shapes (a ++ b) = shapes a ++ shapes b :=
  List.map_append

theorem shapes_single_sameEv {e e' : Ev} (he : SameEv e e') :
    shapes (commits [e]) = shapes (commits [e']) := by
  rcases he with rfl | ⟨ht, w, W, W', rfl, rfl⟩
  · rfl
  · rfl

theorem shapes_sameH {h h' : List Ev} (hs : SameH h h') :
    shapes (commits h) = shapes (commits h') := by
  induction hs with
  | nil => rfl
  | @cons e e' es es' he _ ih =>
    rw [← List.singleton_append, commits_append_hist, shapes_append, ih,
      shapes_single_sameEv he, ← shapes_append, ← commits_append_hist, List.singleton_append]

theorem isSome_firstWord_sameH {h h' : List Ev} (hs : SameH h h') :
    (firstWord h).isSome = (firstWord h').isSome := by
  have := congrArg List.length (shapes_sameH hs)
  simp only [shapes, List.length_map] at this
  unfold firstWord
  rcases hc : commits h with _ | ⟨c, cs⟩ <;> rcases hc' : commits h' with _ | ⟨c', cs'⟩ <;>
    simp_all

theorem commits_eq_nil_sameH {h h' : List Ev} (hs : SameH h h') :
    commits h = [] ↔ commits h' = [] := by
  have := congrArg List.length (shapes_sameH hs)
  simp only [shapes, List.length_map] at this
  rw [← List.length_eq_zero_iff, this, List.length_eq_zero_iff]

/-- The stack's shape, read off the shapes of the commitments. -/
def stackShapeOf (μ R : ℕ) : List (ℕ × ℕ) → Bool
  | [(ht, w)] => decide (ht = μ - EndToEnd.laneBits + R) && decide (w = 2 ^ EndToEnd.laneBits)
  | _ => false

theorem stackShapeB_eq (μ R : ℕ) (h : List Ev) :
    stackShapeB μ R h = stackShapeOf μ R (shapes (commits h)) := by
  unfold stackShapeB
  rcases commits h with _ | ⟨⟨a, b, _⟩, _ | ⟨c, cs⟩⟩ <;> rfl

/-- **The stack's shape is alike on alike histories.** -/
theorem stackShapeB_sameH {h h' : List Ev} (hs : SameH h h') (μ R : ℕ) :
    stackShapeB μ R h = stackShapeB μ R h' := by
  rw [stackShapeB_eq, stackShapeB_eq, shapes_sameH hs]

/-- **`ShapeOK` is alike on commitments of the same shapes.** -/
theorem shapeOKB_shapes {cs cs' : List (ℕ × ℕ × Word)} (h : shapes cs = shapes cs') (i ht wd : ℕ) :
    shapeOKB i ht wd cs = shapeOKB i ht wd cs' := by
  have hl : cs.length = cs'.length := by
    simpa [shapes] using congrArg List.length h
  have hi : (shapes cs)[i]? = (shapes cs')[i]? := by rw [h]
  simp only [shapes, List.getElem?_map] at hi
  unfold shapeOKB
  rw [hl]
  congr 1
  rcases h1 : cs[i]? with _ | ⟨a, b, _⟩ <;> rcases h2 : cs'[i]? with _ | ⟨a', b', _⟩ <;>
    simp_all

end
end Recursion.Density

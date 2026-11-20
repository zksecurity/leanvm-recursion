/-
  Recursion.Extractor.SpecDoom

  The doom of leanVM's specifications at a return and past it, for the rules and the moves the
  WHIR opening is built from.
-/

module

public import Recursion.Extractor.Programs
public import LeanVM.Protocol.EndToEnd.Sound.Frame

/-!
# The doom of a specification at and past a return

leanVM's rule for a sequence (`Spec.bindD`): strictly inside the first program its doom; where the
first program returns, its doom and the start doom of the second; past it, the second's alone.
Here in the forms the proofs use, with the return given by `after` (`bind'_D_after`,
`bind'_D_ret`, `bind'_D_inside`), and for the moves of leanVM's WHIR specification: a scalar, the
start of a round polynomial, a proof of work, a commitment, and a group without a prover move.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open VerifierProgram

@[expose] public section

/-! ## Sequences -/

section Bind

variable {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
  {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {Q : β → List Ev → Prop}
  {εmax Lp Lf T : ENNReal} {S : Spec p Pre Post εmax Lp Lf}
  {F : ∀ a, Spec (f a) (Post a) Q εmax Lf T}

/-- **Past a return of the first program**, the doom of a sequence is the second's. -/
theorem bind'_D_after {h₀ l₁ l₂ : List Ev} {a : α} (ha : p.after l₁ = some (.ret a))
    (hne : l₂ ≠ []) : (S.bind' F).D h₀ (l₁ ++ l₂) ↔ (F a).D (h₀ ++ l₁) l₂ :=
  Spec.bindD_after (retSplit_of_after p l₁ l₂ ha) hne

/-- **At a return of the first program**, the doom of a sequence is the first's and the second's
start doom. -/
theorem bind'_D_ret {h₀ l₁ : List Ev} {a : α} (ha : p.after l₁ = some (.ret a)) :
    (S.bind' F).D h₀ l₁ ↔ S.D h₀ l₁ ∧ (F a).D (h₀ ++ l₁) [] := by
  have hs : p.retSplit l₁ = some (a, l₁, []) := by
    simpa using retSplit_of_after p l₁ [] ha
  rw [Spec.bind', Spec.bind_D, Spec.bindD_some hs]
  simp

/-- **Inside the first program**, the doom of a sequence is the first's. -/
theorem bind'_D_inside {h₀ l : List Ev} (hs : p.retSplit l = none) :
    (S.bind' F).D h₀ l ↔ S.D h₀ l :=
  Spec.bindD_none hs

end Bind

/-! ## Rules that keep the doom -/

theorem mono_D {α : Type} {p : VerifierProgram α} {Pre Pre' : List Ev → Prop}
    {Post Post' : α → List Ev → Prop} {εmax εmax' L L' T T' : ENNReal}
    (S : Spec p Pre Post εmax L T) (hPre : ∀ h, Pre' h → Pre h)
    (hPost : ∀ a h, Post a h → Post' a h) (hε : εmax ≤ εmax') (hL : L ≤ L') (hT : T' ≤ T) :
    (S.mono hPre hPost hε hL hT).D = S.D := rfl

theorem ofNoMove_D {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax e T : ENNReal}
    (hnm : ∀ {h₀ l q}, p.Reach h₀ l → p.after l = some q → ¬ q.IsMove) (he : e < 1)
    (h : ∀ h₀, Pre h₀ → escRet Post h₀ [] p ≤ e) :
    (Spec.ofNoMove (εmax := εmax) (T := T) hnm he h).D = Spec.noMoveD p Post := rfl

/-! ## The moves -/

section Moves

variable {εmax T : ENNReal}

theorem readInv_D_nil (I : CInv) (hT : T ≤ εmax) (h₀ : List Ev) :
    (readInv I hT).D h₀ [] ↔ I (commits h₀) := Iff.rfl

theorem readInv_D_one (I : CInv) (hT : T ≤ εmax) (h₀ : List Ev) (x : E) :
    (readInv I hT).D h₀ [Ev.read x] ↔ I (commits h₀) := by
  show I (commits (h₀ ++ [Ev.read x])) ↔ _
  rw [commits_read]

theorem readNInv_D_nil (I : CInv) (hT : T ≤ εmax) (n : ℕ) (h₀ : List Ev) :
    (readNInv I hT n).D h₀ [] ↔ I (commits h₀) := by
  cases n with
  | zero => exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
  | succ n =>
    rw [readNInv, mono_D, bind'_D_inside (EndToEnd.Sound.retSplit_eq_none_of_after (l := []) rfl
      fun _ h ↦ by cases h)]
    exact readInv_D_nil I hT h₀

theorem grindInv_D_nil (I : CInv) {b : ℕ} (hb : b ≠ 0) (hT : (2 : ENNReal)⁻¹ ^ b * T ≤ εmax)
    (h₀ : List Ev) : (grindInv I hb hT).D h₀ [] ↔ I (commits h₀) := Iff.rfl

theorem grindInv_D_one (I : CInv) {b : ℕ} (hb : b ≠ 0) (hT : (2 : ENNReal)⁻¹ ^ b * T ≤ εmax)
    (h₀ : List Ev) (e : Ev) : (grindInv I hb hT).D h₀ [e] ↔ I (commits (h₀ ++ [e])) := Iff.rfl

theorem commitInv_D_nil (I I' : CInv) (ht wd : ℕ)
    (hI : ∀ cs W, I cs → PartShaped wd W → I' (cs ++ [(ht, wd, W)])) (hT : T ≤ εmax)
    (h₀ : List Ev) : (commitInv I I' ht wd hI hT).D h₀ [] ↔ I (commits h₀) := Iff.rfl

theorem commitInv_D_one (I I' : CInv) (ht wd : ℕ)
    (hI : ∀ cs W, I cs → PartShaped wd W → I' (cs ++ [(ht, wd, W)])) (hT : T ≤ εmax)
    (h₀ : List Ev) (e : Ev) :
    (commitInv I I' ht wd hI hT).D h₀ [e] ↔ I' (commits (h₀ ++ [e])) := Iff.rfl

theorem roundPolyInv_D_nil (I : CInv) (σ : E) (hT : T ≤ εmax) (h₀ : List Ev) :
    (roundPolyInv I σ hT).D h₀ [] ↔ I (commits h₀) := by
  rw [roundPolyInv, bind'_D_inside (EndToEnd.Sound.retSplit_eq_none_of_after (l := []) rfl fun _ h ↦ by
    cases h)]
  exact readInv_D_nil I hT h₀

end Moves

/-! ## Groups without a prover move -/

theorem noMoveD_ret {α : Type} {p : VerifierProgram α} {Post : α → List Ev → Prop}
    {h₀ l : List Ev} {a : α} (h : p.after l = some (.ret a)) :
    Spec.noMoveD p Post h₀ l ↔ Post a (h₀ ++ l) := by
  unfold Spec.noMoveD
  rw [h]

theorem noMoveD_of_not_ret {α : Type} {p : VerifierProgram α} {Post : α → List Ev → Prop}
    {h₀ l : List Ev} {q : VerifierProgram α} (h : p.after l = some q) (hq : ∀ a, q ≠ .ret a) :
    Spec.noMoveD p Post h₀ l := by
  unfold Spec.noMoveD
  rw [h]
  split
  · rename_i a ha
    exact absurd (Option.some.inj ha) (hq a)
  · trivial

section NoMove

variable {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
  {Post : α → List Ev → Prop} {εmax e T : ENNReal}
  {hnm : ∀ {h₀ l q}, p.Reach h₀ l → p.after l = some q → ¬ q.IsMove} {he : e < 1}
  {h : ∀ h₀, Pre h₀ → escRet Post h₀ [] p ≤ e}

/-- **At a return of a group without a prover move**, its doom is the postcondition. -/
theorem ofNoMove_D_ret {h₀ l : List Ev} {a : α} (ha : p.after l = some (.ret a)) :
    (Spec.ofNoMove (εmax := εmax) (T := T) hnm he h).D h₀ l ↔ Post a (h₀ ++ l) :=
  noMoveD_ret ha

/-- **Before a return of a group without a prover move**, its doom holds. -/
theorem ofNoMove_D_of_not_ret {h₀ l : List Ev} {q : VerifierProgram α}
    (ha : p.after l = some q) (hq : ∀ a, q ≠ .ret a) :
    (Spec.ofNoMove (εmax := εmax) (T := T) hnm he h).D h₀ l :=
  noMoveD_of_not_ret ha hq

end NoMove

end
end Recursion

/-
  Recursion.Count.Doom.Rules

  The counted rules compute the rules' doom.
-/

module

public import RecursionStatement.Count.Doom.Rules
public import Recursion.Count.Check
public import Recursion.Count.Ops
import all LeanVM.Protocol.Compile.SpecRules.Basic

/-!
# The counted rules' values

`val₂ d` is the doom a counted doom `d` computes. Each counted rule computes the rule's doom from
its parts' values (`bindB_val₂`, `readB_val₂`, …), each counted program walked at the leanVM
program it erases to (`Erases`), and the counted walk is `retSplit` (`retSplit_val`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front
open Recursion.Counted

@[expose] public section

variable {α : Type}

/-- The doom a counted doom computes. -/
def val₂ (d : List Ev → List Ev → Counted Bool) : List Ev → List Ev → Bool := fun h l ↦ (d h l).val

/-- The predicate a counted predicate computes. -/
def val₁ {β : Type} (P : β → Counted Bool) : β → Bool := fun h ↦ (P h).val

@[simp] theorem val₂_apply (d : List Ev → List Ev → Counted Bool) (h l : List Ev) :
    val₂ d h l = (d h l).val := rfl

@[simp] theorem val₁_apply {β : Type} (P : β → Counted Bool) (h : β) : val₁ P h = (P h).val := rfl

@[simp] theorem val₂_step_bind {β : Type} (x : β) (f : β → List Ev → List Ev → Counted Bool) :
    val₂ (fun h l ↦ (step x >>= fun y ↦ f y h l)) = val₂ (f x) := rfl

@[simp] theorem val₂_priced_bind {β : Type} (n : ℕ) (x : β)
    (f : β → List Ev → List Ev → Counted Bool) :
    val₂ (fun h l ↦ (priced n x >>= fun y ↦ f y h l)) = val₂ (f x) := rfl

theorem retSplit_val : ∀ (p : CProgram α) (l : List Ev),
    (Steps.retSplit p l).val = p.erase.retSplit l
  | .tick n k, l => by
    simp only [Steps.retSplit, bind_val, CProgram.erase_tick]; exact retSplit_val k l
  | .ret _, _ => rfl
  | .fail, [] => rfl
  | .fail, _ :: _ => rfl
  | .read _, [] => rfl
  | .sample _, [] => rfl
  | .grind _ _, [] => rfl
  | .commit _ _ _, [] => rfl
  | .query _ _ _, [] => rfl
  | .read k, e :: es => by
    cases e <;> simp only [Steps.retSplit, CProgram.erase, VerifierProgram.retSplit, bind_val,
      step_val, retSplit_val]
  | .sample k, e :: es => by
    cases e <;> simp only [Steps.retSplit, CProgram.erase, VerifierProgram.retSplit, bind_val,
      step_val, retSplit_val]
  | .grind b k, e :: es => by
    cases e <;> simp only [Steps.retSplit, CProgram.erase, VerifierProgram.retSplit, bind_val,
      step_val]
    split <;> simp only [bind_val, step_val, retSplit_val]
  | .commit h w k, e :: es => by
    cases e <;> simp only [Steps.retSplit, CProgram.erase, VerifierProgram.retSplit, bind_val,
      step_val]
    split <;> simp only [bind_val, step_val, retSplit_val]
  | .query i ps k, e :: es => by
    cases e <;> simp only [Steps.retSplit, CProgram.erase, VerifierProgram.retSplit, bind_val,
      step_val, retSplit_val]

theorem bindB_val₂ (p : CProgram α) {q : VerifierProgram α} [hq : Erases p q]
    (dS : List Ev → List Ev → Counted Bool) (dF : α → List Ev → List Ev → Counted Bool) :
    val₂ (Steps.bindB p dS dF) = Doom.bindB q (val₂ dS) (fun a ↦ val₂ (dF a)) := by
  funext h₀ l
  simp only [val₂, Steps.bindB, Doom.bindB, bind_val, retSplit_val, hq.eq]
  rcases q.retSplit l with _ | ⟨a, l₁, l₂⟩
  · rfl
  · simp only [bind_val]
    split <;> simp only [bind_val, append_val]

theorem noneB_val₂ : val₂ Steps.noneB = Doom.noneB := rfl

theorem frameB_val₂ (j : List Ev → Counted Bool) (dS : List Ev → List Ev → Counted Bool) :
    val₂ (Steps.frameB j dS) = Doom.frameB (val₁ j) (val₂ dS) := by
  funext h₀ l
  simp only [val₂, val₁, Steps.frameB, Doom.frameB, bind_val]
  cases (j h₀).val <;> rfl

theorem readB_val₂ (post : E → List Ev → Counted Bool) :
    val₂ (Steps.readB post) = Doom.readB fun x h ↦ (post x h).val := by
  funext h₀ l
  unfold val₂ Steps.readB Doom.readB
  split <;> simp only [bind_val, append_val, step_val]

theorem oneB_val₂ (post : List Ev → Counted Bool) :
    val₂ (Steps.oneB post) = Doom.oneB (val₁ post) := by
  funext h₀ l
  unfold val₂ Steps.oneB Doom.oneB
  split <;> simp only [bind_val, append_val, step_val, val₁]

theorem sampleB_val₂ (post : E → List Ev → Counted Bool) :
    val₂ (Steps.sampleB post) = Doom.sampleB fun x h ↦ (post x h).val := by
  funext h₀ l
  unfold val₂ Steps.sampleB Doom.sampleB
  split <;> simp only [bind_val, append_val, step_val]

theorem queryB_val₂ (post : List (List K) → List Ev → Counted Bool) :
    val₂ (Steps.queryB post) = Doom.queryB fun x h ↦ (post x h).val := by
  funext h₀ l
  unfold val₂ Steps.queryB Doom.queryB
  split <;> simp only [bind_val, append_val, step_val]

theorem noMoveB_val₂ (p : CProgram α) {q : VerifierProgram α} [hq : Erases p q]
    (post : α → List Ev → Counted Bool) :
    val₂ (Steps.noMoveB p post) = Doom.noMoveB q fun a h ↦ (post a h).val := by
  funext h₀ l
  simp only [val₂, Steps.noMoveB, Doom.noMoveB, bind_val, after_val, hq.eq]
  split <;> (rename_i heq; simp only [bind_val, append_val, step_val, heq])

theorem iteD_val₂ (n : ℕ) (c : Prop) [Decidable c] (X : List Ev → List Ev → Counted Bool) :
    val₂ (Steps.iteD n c X) = if c then val₂ X else fun _ _ ↦ false := by
  funext h₀ l
  by_cases hc : c <;> simp [val₂, Steps.iteD, hc]

theorem iteE_val₂ (n : ℕ) (c : Prop) [Decidable c] (X Y : List Ev → List Ev → Counted Bool) :
    val₂ (Steps.iteE n c X Y) = if c then val₂ X else val₂ Y := by
  funext h₀ l
  by_cases hc : c <;> simp [val₂, Steps.iteE, hc]

theorem iteB_val₂ (c : Counted Bool) (X : List Ev → List Ev → Counted Bool) :
    val₂ (Steps.iteB c X) = if c.val then val₂ X else fun _ _ ↦ false := by
  funext h₀ l
  cases hc : c.val <;> simp [val₂, Steps.iteB, hc]

@[simp] theorem andThen_val (n : ℕ) (a : Bool) (b : Counted Bool) :
    (Steps.andThen n a b).val = (a && b.val) := by
  cases a <;> simp [Steps.andThen]

theorem firstWord_val (h : List Ev) :
    (Steps.firstWord h).val = LeanVM.Protocol.EndToEnd.Front.firstWord h := rfl

theorem hdoomB_val {ι : Type} {O : ι → Type} (cl : Word → Counted (List (∀ i, O i))) {S : Type}
    {r : S → (∀ i, O i) → Counted Bool} {r' : S → (∀ i, O i) → Bool}
    (hr : ∀ x o, (r x o).val = r' x o) (x : S) (h : List Ev) :
    (Steps.hdoomB cl r x h).val = Doom.hdoomB (fun W ↦ (cl W).val) r' x h := by
  simp only [Steps.hdoomB, Doom.hdoomB, bind_val, firstWord_val]
  split <;> (rename_i heq; simp only [bind_val, all_val, step_val, notC_val, hr, heq])

end
end Recursion.Steps

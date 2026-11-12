/-
  RecursionStatement.Doom.Rules

  The executable counterparts of the doom of leanVM's specification rules, and what it means for
  an executable doom to decide a specification's.
-/

module

public import LeanVM.Protocol.Compile.SpecRules.Leaves

/-!
# Executable doom, rule by rule

leanVM's doom certificate is built from specifications (`Compile.Spec`), each rule defining its
doom from those of its parts. Each definition below computes the doom of one rule from computed
dooms of the parts: `bindB` for `Spec.bind` (through the program's `retSplit`), `frameB` for
`Spec.frame`, `readB`, `oneB`, `sampleB`, `queryB` for the reads, commitments and proofs of work,
challenges and openings, `noMoveB` for `Spec.ofNoMove`; `mono`, `retInv` and `congr` keep the doom.

`Decides Dom d p D`: on the non-empty local runs of `p` from a history in `Dom`, `d` is `true`
exactly where `D` holds. At a return of `p` in `p.bind f`, the doom of `f`'s start is implied by
`p`'s (its postcondition, then `f`'s precondition), so the doom of a sequence there is `p`'s
(`bindB`): a specification's doom is read on its non-empty runs only, and a sub-program without
events (a return, a rejection, a requirement) needs no decider.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

variable {α : Type}

/-- **`d` decides the doom `D` of a specification of `p`** on the non-empty local runs of `p`
from a history in `Dom`. -/
def Decides (Dom : List Ev → Prop) (d : List Ev → List Ev → Bool) (p : VerifierProgram α)
    (D : List Ev → List Ev → Prop) : Prop :=
  ∀ h₀ l, Dom h₀ → p.Reach h₀ l → l ≠ [] → (d h₀ l = true ↔ D h₀ l)

/-- The histories at which `p` returns `a` along a run from a history in `Dom`. -/
def RetDom (Dom : List Ev → Prop) (p : VerifierProgram α) (a : α) (h : List Ev) : Prop :=
  ∃ h₀ l, Dom h₀ ∧ p.Reach h₀ l ∧ p.after l = some (.ret a) ∧ h = h₀ ++ l

/-- The doom of a sequence `p.bind f`: `p`'s up to and at its return, `f a`'s after it
(`Spec.bindD`). -/
def bindB (p : VerifierProgram α) (dS : List Ev → List Ev → Bool)
    (dF : α → List Ev → List Ev → Bool) (h₀ l : List Ev) : Bool :=
  match p.retSplit l with
  | none => dS h₀ l
  | some (a, l₁, l₂) => if l₂.isEmpty then dS h₀ l₁ else dF a (h₀ ++ l₁) l₂

/-- The doom of a sub-program without events: never read. -/
def noneB (_ _ : List Ev) : Bool := true

/-- The doom of a framed specification (`Spec.frame`). -/
def frameB (j : List Ev → Bool) (dS : List Ev → List Ev → Bool) (h₀ l : List Ev) : Bool :=
  j h₀ && dS h₀ l

/-- The doom of a read of a scalar (`Spec.readE`). -/
def readB (post : E → List Ev → Bool) (h₀ l : List Ev) : Bool :=
  match l with
  | [Ev.read x] => post x (h₀ ++ [Ev.read x])
  | _ => true

/-- The doom of a commitment or a proof of work (`Spec.commitP`, `Spec.grindP`). -/
def oneB (post : List Ev → Bool) (h₀ l : List Ev) : Bool :=
  match l with
  | [e] => post (h₀ ++ [e])
  | _ => true

/-- The doom of a challenge (`Spec.sampleD`). -/
def sampleB (post : E → List Ev → Bool) (h₀ l : List Ev) : Bool :=
  match l with
  | [Ev.sample c] => post c (h₀ ++ [Ev.sample c])
  | _ => true

/-- The doom of an opening (`Spec.queryD`). -/
def queryB (post : List (List K) → List Ev → Bool) (h₀ l : List Ev) : Bool :=
  match l with
  | [Ev.query rows] => post rows (h₀ ++ [Ev.query rows])
  | _ => true

/-- The doom of a sub-program with no prover move (`Spec.noMoveD`). -/
def noMoveB (p : VerifierProgram α) (post : α → List Ev → Bool) (h₀ l : List Ev) : Bool :=
  match p.after l with
  | some (.ret a) => post a (h₀ ++ l)
  | _ => true

end
end Recursion.Doom

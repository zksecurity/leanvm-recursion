/-
  RecursionStatement.Count.Doom.Rules

  The doom of leanVM's specification rules, counted.
-/

module

public import RecursionStatement.Count.Check
public import RecursionStatement.Count.Ops
public import RecursionStatement.Doom.Relations

/-!
# The rules' doom, counted

Each definition counts the doom of `RecursionStatement/Doom/Rules.lean` and
`RecursionStatement/Doom/Relations.lean` of the same name, from counted dooms of the parts, on the
counted copies of leanVM's programs (`CProgram`, `RecursionStatement/Count/Verifier/`):
`retSplit` walks the program a step per event and the verifier's computation between events at its
operation count; `bindB` walks the first part and reads one of the two dooms, the history extended by the part's
events a step per event before it; the reads append their event. `hdoomB cl r x h` finds the
history's first commitment (a step per event before it), lists the candidates (`cl`, counted), and
asks the counted relation `r` of each. A test before a doom (`iteD`, `iteE`, `andThen`) is priced
by its operation count; a length test against `k` (`lenTest`) visits at most `k + 1` cells.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front
open Recursion.Counted (step priced tick)

@[expose] public section

variable {α : Type}

/-- **`VerifierProgram.retSplit`, counted**: a step per event walked, the verifier's computation
between them, and one per event of the part's history built. -/
def retSplit : CProgram α → List Ev → Counted (Option (α × List Ev × List Ev))
  | .tick n k, l => do
    tick n
    retSplit k l
  | .ret a, l => step (some (a, [], l))
  | .read k, Ev.read x :: es => do
    tick 1
    let r ← retSplit (k x) es
    step (r.map fun s ↦ (s.1, Ev.read x :: s.2.1, s.2.2))
  | .sample k, Ev.sample c :: es => do
    tick 1
    let r ← retSplit (k c) es
    step (r.map fun s ↦ (s.1, Ev.sample c :: s.2.1, s.2.2))
  | .grind b k, Ev.grind b' :: es => do
    tick 1
    if b = b' then do
      let r ← retSplit k es
      step (r.map fun s ↦ (s.1, Ev.grind b' :: s.2.1, s.2.2))
    else step none
  | .commit h w k, Ev.commit h' w' word :: es => do
    tick 1
    if h = h' ∧ w = w' then do
      let r ← retSplit k es
      step (r.map fun s ↦ (s.1, Ev.commit h' w' word :: s.2.1, s.2.2))
    else step none
  | .query _ _ k, Ev.query rows :: es => do
    tick 1
    let r ← retSplit (k rows) es
    step (r.map fun s ↦ (s.1, Ev.query rows :: s.2.1, s.2.2))
  | _, _ => step none

/-- **`bindB`, counted.** -/
def bindB (p : CProgram α) (dS : List Ev → List Ev → Counted Bool)
    (dF : α → List Ev → List Ev → Counted Bool) (h₀ l : List Ev) : Counted Bool := do
  let r ← retSplit p l
  match r with
  | none => dS h₀ l
  | some (a, l₁, l₂) => do
    tick 1
    if l₂.isEmpty then dS h₀ l₁
    else do
      let h ← Counted.append h₀ l₁
      dF a h l₂

/-- **`noneB`, counted.** -/
def noneB (_ _ : List Ev) : Counted Bool := step true

/-- **`frameB`, counted.** -/
def frameB (j : List Ev → Counted Bool) (dS : List Ev → List Ev → Counted Bool) (h₀ l : List Ev) :
    Counted Bool := do
  let b ← j h₀
  if b then dS h₀ l else step false

/-- **`readB`, counted.** -/
def readB (post : E → List Ev → Counted Bool) (h₀ l : List Ev) : Counted Bool :=
  match l with
  | [Ev.read x] => do
    let h ← Counted.append h₀ [Ev.read x]
    post x h
  | _ => step true

/-- **`oneB`, counted.** -/
def oneB (post : List Ev → Counted Bool) (h₀ l : List Ev) : Counted Bool :=
  match l with
  | [e] => do
    let h ← Counted.append h₀ [e]
    post h
  | _ => step true

/-- **`sampleB`, counted.** -/
def sampleB (post : E → List Ev → Counted Bool) (h₀ l : List Ev) : Counted Bool :=
  match l with
  | [Ev.sample c] => do
    let h ← Counted.append h₀ [Ev.sample c]
    post c h
  | _ => step true

/-- **`queryB`, counted.** -/
def queryB (post : List (List K) → List Ev → Counted Bool) (h₀ l : List Ev) : Counted Bool :=
  match l with
  | [Ev.query rows] => do
    let h ← Counted.append h₀ [Ev.query rows]
    post rows h
  | _ => step true

/-- **`noMoveB`, counted.** -/
def noMoveB (p : CProgram α) (post : α → List Ev → Counted Bool) (h₀ l : List Ev) :
    Counted Bool := do
  let r ← after p l
  match r with
  | some (.ret a) => do
    let h ← Counted.append h₀ l
    post a h
  | _ => step true

/-- **The steps per event** of a counted doom on histories of at most `N` events: `64·(3N + 4)`,
the overhead of the sequences between two events, a walk and an extension of at most `3N + 4`
steps each. -/
def doomK (N : ℕ) : ℕ := 64 * (3 * N + 4)

/-- **A length test** against `k` (`l.length = k`, `≤ k` or `< k`): at most `k + 1` cells of `l`
visited, and a comparison. -/
def lenTest (l : List α) (k : ℕ) : ℕ := min l.length (k + 1) + 1

/-- **A test before a doom**: `n` steps, then `X` where `c` holds, `false` elsewhere. -/
def iteD (n : ℕ) (c : Prop) [Decidable c] (X : List Ev → List Ev → Counted Bool) :
    List Ev → List Ev → Counted Bool := fun h₀ l ↦ do
  tick n
  if c then X h₀ l else step false

/-- **A test between two dooms**: `n` steps, then `X` where `c` holds, `Y` elsewhere. -/
def iteE (n : ℕ) (c : Prop) [Decidable c] (X Y : List Ev → List Ev → Counted Bool) :
    List Ev → List Ev → Counted Bool := fun h₀ l ↦ do
  tick n
  if c then X h₀ l else Y h₀ l

/-- **A counted test before a doom**: `X` where `c` is `true`, `false` elsewhere. -/
def iteB (c : Counted Bool) (X : List Ev → List Ev → Counted Bool) :
    List Ev → List Ev → Counted Bool := fun h₀ l ↦ do
  let b ← c
  if b then X h₀ l else step false

/-- **`a && b`**, `a` tested in `n` steps. -/
def andThen (n : ℕ) (a : Bool) (b : Counted Bool) : Counted Bool := do
  tick n
  if a then b else step false

/-- **The history's first commitment**: a step per event up to it. -/
def firstWord (h : List Ev) : Counted (Option Word) :=
  priced (h.length + 1) (LeanVM.Protocol.EndToEnd.Front.firstWord h)

/-- **`hdoomB`, counted**: the candidates of the first commitment, and the counted relation `r`
asked of each. -/
def hdoomB {ι : Type} {O : ι → Type} (cl : Word → Counted (List (∀ i, O i))) {S : Type}
    (r : S → (∀ i, O i) → Counted Bool) (x : S) (h : List Ev) : Counted Bool := do
  let w ← firstWord h
  match w with
  | some W => do
    let cs ← cl W
    Counted.all cs fun o ↦ notC (r x o)
  | none => step false

end
end Recursion.Steps

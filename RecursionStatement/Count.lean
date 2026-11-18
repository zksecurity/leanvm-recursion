/-
  RecursionStatement.Count

  The counting model the witness-CI referee's running time is stated in: counted computations and
  the list operations they are built from.
-/

module

public import Mathlib.Data.List.Basic

/-!
# The counting model

A counted computation (`Counted α`) is a value with the number of steps that computed it. Counted
computations sequence as a writer monad: the steps of `x >>= f` are those of `x` and those of
`f x.val`. A step (`step a`) is one operation of the counted code; `priced n a` is a part priced
`n` as a whole. The list operations below count one step per cell they visit or build, and one at
the end, and evaluate their predicates in order, stopping where Lean's do: `all` at the first
`false`, `any` at the first `true`, `find?` at the first hit. Every counted computation in this
library is stated next to the function it counts; that its value is that function's is proved in
`Recursion/`.
-/

namespace Recursion

@[expose] public section

/-- **A counted computation**: a value and the number of steps that computed it. -/
structure Counted (α : Type) where
  /-- The value. -/
  val : α
  /-- The steps. -/
  steps : ℕ

namespace Counted

instance : Monad Counted where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.steps + (f x.val).steps⟩

variable {α β : Type}

/-- **One step** that computes `a`. -/
def step (a : α) : Counted α := ⟨a, 1⟩

/-- **`a`, priced `n`** as a whole. -/
def priced (n : ℕ) (a : α) : Counted α := ⟨a, n⟩

/-- `n` steps. -/
def tick (n : ℕ) : Counted Unit := ⟨(), n⟩

/-! ## Lists -/

/-- `List.all`, stopping at the first `false`. -/
def all : List α → (α → Counted Bool) → Counted Bool
  | [], _ => step true
  | a :: l, p => do
    let b ← p a
    if b then do tick 1; all l p else step false

/-- `List.any`, stopping at the first `true`. -/
def any : List α → (α → Counted Bool) → Counted Bool
  | [], _ => step false
  | a :: l, p => do
    let b ← p a
    if b then step true else do tick 1; any l p

/-- `List.find?`, stopping at the first hit. -/
def find? : List α → (α → Counted Bool) → Counted (Option α)
  | [], _ => step none
  | a :: l, p => do
    let b ← p a
    if b then step (some a) else do tick 1; find? l p

/-- `List.map`. -/
def map (f : α → Counted β) : List α → Counted (List β)
  | [] => step []
  | a :: l => do
    let b ← f a
    let bs ← map f l
    step (b :: bs)

/-- `List.filter`. -/
def filter (p : α → Counted Bool) : List α → Counted (List α)
  | [] => step []
  | a :: l => do
    let b ← p a
    let rest ← filter p l
    step (if b then a :: rest else rest)

/-- `List.foldl`. -/
def foldl (f : β → α → Counted β) : β → List α → Counted β
  | b, [] => step b
  | b, a :: l => do
    let b' ← f b a
    tick 1
    foldl f b' l

/-- `List.range n`: `n + 1` steps. -/
def range (n : ℕ) : Counted (List ℕ) := priced (n + 1) (List.range n)

/-- `List.take n l`: a step per cell taken, and one. -/
def take (n : ℕ) (l : List α) : Counted (List α) := priced (min n l.length + 1) (l.take n)

/-- `List.drop n l`: a step per cell dropped, and one. -/
def drop (n : ℕ) (l : List α) : Counted (List α) := priced (min n l.length + 1) (l.drop n)

/-- `l₁ ++ l₂`: a step per cell of `l₁`, and one. -/
def append (l₁ l₂ : List α) : Counted (List α) := priced (l₁.length + 1) (l₁ ++ l₂)

/-- `List.length`: a step per cell, and one. -/
def length (l : List α) : Counted ℕ := priced (l.length + 1) l.length

/-- `List.getLast?`: a step per cell, and one. -/
def getLast? (l : List α) : Counted (Option α) := priced (l.length + 1) l.getLast?

end Counted

end
end Recursion

/-
  RecursionStatement.Count.Program

  Counted verifier programs: leanVM's verifier language with the computation between events
  counted.
-/

module

public import RecursionStatement.Count
public import Statement.LeanVmVerifier

/-!
# Counted verifier programs

leanVM's verifier language (`VerifierProgram`) is a free monad over the verifier's five transcript
operations; what the verifier computes between two of them is hidden in the continuations. A
counted program (`CProgram α`) has the same operations and one more node, `tick n k`: `n` steps of
computation, then `k`. A counted computation enters a program as `lift c`, its steps then its
value. Its erasure (`erase`) drops the ticks: every counted program of this library is stated
next to the leanVM program it counts, and that its erasure is that program is proved in
`Recursion/`. Sequencing is free, as in `Counted`.

**Pacing.** `Paced p c Q`: along every run of `p` from a credit of `c` steps, each event adds
`gapMax` steps of credit and each tick spends its steps, never more than the credit left; a return
`a` with credit `d` left satisfies `Q a d`. So the ticks up to any point of a run of a program paced
from `c` are at most `c + gapMax·e`, `e` the events before it: the verifier computes at most
`gapMax` steps per event. Pacing also bounds the shapes the program reads: its commitments have
rows of at most `256` words, its openings at most `256` positions, and it is paced on every opening
of at most `256` rows of at most `256` words (`RowsShaped`).
-/

namespace Recursion

open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **A counted verifier program**: leanVM's verifier language with ticks of computation. -/
inductive CProgram (α : Type) : Type where
  /-- Return `a`. -/
  | ret (a : α)
  /-- Reject. -/
  | fail
  /-- Read the next prover scalar. -/
  | read (k : E → CProgram α)
  /-- Sample a challenge. -/
  | sample (k : E → CProgram α)
  /-- Check a proof of work of `bits` bits. -/
  | grind (bits : ℕ) (k : CProgram α)
  /-- Read a Merkle root of a matrix of `2^height` rows of `width` words. -/
  | commit (height width : ℕ) (k : CProgram α)
  /-- Open rows of the `i`-th commitment at `positions`. -/
  | query (i : ℕ) (positions : List ℕ) (k : List (List K) → CProgram α)
  /-- `n` steps of computation, then `k`. -/
  | tick (n : ℕ) (k : CProgram α)

namespace CProgram

variable {α β : Type}

/-- Sequencing. -/
def bind : CProgram α → (α → CProgram β) → CProgram β
  | ret a, f => f a
  | fail, _ => fail
  | read k, f => read fun x ↦ (k x).bind f
  | sample k, f => sample fun x ↦ (k x).bind f
  | grind b k, f => grind b (k.bind f)
  | commit h w k, f => commit h w (k.bind f)
  | query i ps k, f => query i ps fun r ↦ (k r).bind f
  | tick n k, f => tick n (k.bind f)

instance : Monad CProgram where
  pure := ret
  bind := bind

/-- **The erasure**: the leanVM program, the ticks dropped. -/
def erase : CProgram α → VerifierProgram α
  | ret a => .ret a
  | fail => .fail
  | read k => .read fun x ↦ (k x).erase
  | sample k => .sample fun x ↦ (k x).erase
  | grind b k => .grind b k.erase
  | commit h w k => .commit h w k.erase
  | query i ps k => .query i ps fun r ↦ (k r).erase
  | tick _ k => k.erase

/-- **A counted computation**: its steps, then its value. -/
def lift (c : Counted α) : CProgram α := tick c.steps (ret c.val)

/-- Read one prover scalar. -/
def readScalar : CProgram E := read ret

/-- Read `n` prover scalars, in order. -/
def readScalars : ℕ → CProgram (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← readScalar
    let xs ← readScalars n
    return x :: xs

/-- Sample one challenge. -/
def sampleChallenge : CProgram E := sample ret

/-- Sample `n` challenges, in order. -/
def sampleChallenges : ℕ → CProgram (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← sampleChallenge
    let xs ← sampleChallenges n
    return x :: xs

/-- Check a proof of work of `bits` bits, the bits tested in a step. -/
def grindProofOfWork (bits : ℕ) : CProgram Unit :=
  tick 1 (if bits = 0 then ret () else grind bits (ret ()))

/-- Read a commitment to a matrix of `2^height` rows of `width` words. -/
def readCommitment (height width : ℕ) : CProgram Unit := commit height width (ret ())

/-- Open rows of the `i`-th commitment. -/
def queryOpenings (i : ℕ) (positions : List ℕ) : CProgram (List (List K)) :=
  query i positions ret

/-- **Reject unless the counted test `c` holds.** -/
def require (c : Counted Bool) : CProgram Unit := do
  let b ← lift c
  if b then ret () else fail

/-- Fail on `none`, a step. -/
def liftOption : Option α → CProgram α
  | none => tick 1 fail
  | some a => tick 1 (ret a)

end CProgram

/-- **The verifier's computation per event**: `2^40` steps. -/
def gapMax : ℕ := 2 ^ 40

/-- Rows of an opening of at most `256` rows of at most `256` words. -/
def RowsShaped (rows : List (List K)) : Prop := rows.length ≤ 256 ∧ ∀ r ∈ rows, r.length ≤ 256

/-- **A paced program**, from a credit of `c` steps: each event adds `gapMax`, each tick spends its
steps; a return leaves `Q a d`. -/
def Paced {α : Type} : CProgram α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, c, Q => Q a c
  | .fail, _, _ => True
  | .read k, c, Q => ∀ x, Paced (k x) (c + gapMax) Q
  | .sample k, c, Q => ∀ x, Paced (k x) (c + gapMax) Q
  | .grind _ k, c, Q => Paced k (c + gapMax) Q
  | .commit _ w k, c, Q => w ≤ 256 ∧ Paced k (c + gapMax) Q
  | .query _ ps k, c, Q => ps.length ≤ 256 ∧ ∀ rows, RowsShaped rows → Paced (k rows) (c + gapMax) Q
  | .tick n k, c, Q => n ≤ c ∧ Paced k (c - n) Q

/-- **A program that pays for itself**: from `L` steps of credit more than `c`, it returns with at
least `c + D` left, its value satisfying `Q`. -/
def Pays {α : Type} (L D : ℕ) (p : CProgram α) (Q : α → Prop) : Prop :=
  ∀ c, Paced p (c + L) fun a d ↦ Q a ∧ c + D ≤ d

end
end Recursion

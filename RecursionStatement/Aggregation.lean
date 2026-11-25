/-
  RecursionStatement.Aggregation

  The adversary's output within a budget, the probability over a uniform draw, and the errors of
  the batching and of the membership test.
-/

module

public import LeanVM.Salted.Hash
public import RecursionStatement.Generic
public import RecursionStatement.Cost
public import LeanDa.Membership
public import Cslib.Probability.PMF

/-!
# The adversary and the errors

**The adversary** is a program `A` of leanVM's cost machine, run within a budget on an input, its
output parsed as a tree output (`A.treeOutput budget input`). `Pr[x | E]` is the probability that a
uniformly random `x` of a finite type has the property `E` (`uniformProbability`).

**The errors.** `batchingError` is the error of leanVM's batching at fewer than `17` children,
`17·2^-191` (`Recursion.batchingError_eq`, from leanVM's `batchε_eq_pow`). `membershipError` is the
error of leanDA's membership test, at most `(2^14 - 1)·2^-192` (`Recursion.membershipError_le`).
Together they are at most `2^-177` (`Recursion.batching_add_membership_le`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open LeanVM.Node
open scoped ENNReal

@[expose] public section

/-! ## The adversary -/

/-- **The probability that a uniformly random element of the finite type `α` has the property
`E`**, such as a salt. -/
noncomputable def uniformProbability {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) : ℝ≥0∞ :=
  let uniform := Cslib.Probability.PMF.uniformOfFintype α
  uniform.toOuterMeasure {x | E x}

/-- `Pr[x | E]`: the probability that a uniformly random `x` has the property `E`. -/
notation3 "Pr[" (...) " | " r:(scoped E => uniformProbability E) "]" => r

/-- A byte: its number modulo `2^8`. -/
instance : Cost.MachineDecoding UInt8 where
  decodeValue | .nat n => some n.toUInt8 | _ => none

/-- A tree output: its statement, its node count, its proof, its list and its DA root. -/
instance : Cost.MachineDecoding TreeOutput where
  decodeValue
    | .constructor 0 [s, n, π, L, r] =>
      do pure ⟨← Cost.decodeValue s, ← Cost.decodeValue n, ← Cost.decodeValue π,
        ← Cost.decodeValue L, ← Cost.decodeValue r⟩
    | _ => none

/-- **A program's output within a budget**: the program run on the input, its output if the run's
price is at most the budget. The run's fuel, a bound on its nested calls, is the budget, as each
call costs at least `1`. -/
def _root_.LeanVM.Cost.MachineProgram.outputWithinBudget (A : Cost.MachineProgram) (budget : ℕ)
    (input : Cost.MachineValue) : Option Cost.MachineValue := do
  let (output, price) ← Cost.runMachineProgram A budget input
  guard (price ≤ budget)
  pure output

/-- **The tree output of a program on an input** (such as a salt and its seed): the program's
output on the encoded input within the budget, parsed as a tree output. -/
def _root_.LeanVM.Cost.MachineProgram.treeOutput (A : Cost.MachineProgram) (budget : ℕ)
    {α : Type} [Cost.MachineEncoding α] (input : α) : Option TreeOutput :=
  (A.outputWithinBudget budget (Cost.encodeValue input)).bind Cost.decodeValue

/-! ## The errors -/

/-- **The batching error**: the largest share of a batching challenge's values that are bad for the
claims of fewer than `17` children, in leanVM's batching of a node's children's claims (leanVM's
`batchε 17`, `2·17/|E|`). -/
noncomputable def batchingError : ℝ≥0∞ := Guest.Batch.batchε 17

/-- **The membership error**: the error of leanDA's membership test, the largest share of the
challenges at which a row that is not a codeword passes it (`LeanDa.acceptSet`). -/
noncomputable def membershipError : ℝ≥0∞ :=
  ⨆ (row : LeanDa.Row) (_ : row ∉ LeanDa.rsCode),
    let accepting := (LeanDa.acceptSet row).card
    (accepting : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)

end
end Recursion

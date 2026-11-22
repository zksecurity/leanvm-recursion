/-
  RecursionStatement.Salted.OracleProgram

  Programs of leanVM's cost machine that may ask for a permutation of the Keccak state, their run
  against a permutation, and their output on a salt within a time.
-/

module

public import RecursionStatement.Salted.Games

/-!
# Oracle programs

**A permutation** (`Permutation`) is a function of the Keccak state; a program asks it forward and
backward, and the backward answer is a preimage (`Function.invFun`), the inverse for a bijection.
Keccak-f[1600] (`keccakF`) is one, and so is every permutation of the Keccak state
(`Equiv.Perm KeccakState`). No proof that Keccak-f[1600] is a bijection is needed.

**An oracle program** (`OracleProgram`) is a program of leanVM's cost machine that may ask for the
permutation. Its run is a sequence of rounds, each a run of the machine. A round ends with a value
that is either the program's result (the constructor `0` with the result as its field) or a call
(the constructor `1` with a query and a continuation as its fields): the query is forward or
backward at a state (`PermutationQuery`), the continuation a closure of the program. The first
round runs function `0` on the input; each next round applies the continuation to the
permutation's answer. A program that never asks is a program of the machine whose result is
wrapped in the constructor `0`.

**Steps.** A round's steps are its price on the machine. A call costs one step, and its
continuation's application costs what the machine charges for applying a closure: its body's price
and one step for each captured value. The unit is the machine's step; nothing is assumed about the
price of computing Keccak-f[1600], so a program makes at most as many permutation calls as it takes
steps, whether it asks or computes the permutation itself.

**The output** of a program on a salt against a permutation `f` within `time` steps
(`P.output G f salt time`): the program run on the salt and its seed under `f`, its result if the
run takes at most `time` steps, parsed. **The checked output** (`P.checkedOutput G f salt time`)
is the result parsed as records, if the run's steps and the permutation calls of checking the
records (`Records.evaluations`) are together at most `time`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Cost Common

@[expose] public section

/-! ## Permutations -/

/-- **A permutation of the Keccak state**, as a program asks it: a function of the state, asked
forward, and backward through a preimage (`permutationAnswer`). -/
abbrev Permutation : Type := KeccakState → KeccakState

/-- **Keccak-f[1600]**, leanVM's `keccakF1600`. -/
abbrev keccakF : Permutation := keccakF1600

/-- **The permutation's answer** to a query: `f x` to a forward query at `x`; to a backward query
at `y`, a state `f` maps to `y` if there is one (`Function.invFun f y`), which for a bijection is
`f⁻¹ y`. -/
noncomputable def permutationAnswer (f : Permutation) : PermutationQuery KeccakState → KeccakState
  | .forward x => f x
  | .inverse y => Function.invFun f y

/-- A query from its encoding: the constructor `0` with the state for a forward query, `1` for a
backward one. -/
instance {S : Type} [MachineDecoding S] : MachineDecoding (PermutationQuery S) where
  decodeValue
    | .constructor 0 [x] => (decodeValue x).map .forward
    | .constructor 1 [y] => (decodeValue y).map .inverse
    | _ => none

/-! ## Oracle programs -/

/-- **An oracle program**: a program of leanVM's cost machine whose rounds end with its result (the
constructor `0` with the result as its field) or with a call for the permutation (the constructor
`1` with a query and a continuation, a closure of the program, as its fields). -/
abbrev OracleProgram : Type := MachineProgram

/-- **The rest of an oracle program's run** against the permutation `f`, from the value a round
ends with and the steps so far, with at most `rounds` more round ends and `fuel` nested calls in a
round: on a result, the result and the steps; on a call, the permutation's answer to the query, the
continuation applied to it (function `function` of the program on the captured values and the
answer), and the rest of the run from the value that round ends with, its steps added: the round's
price, one for each captured value and one for the call. -/
noncomputable def OracleProgram.continueRun (P : OracleProgram) (f : Permutation) (fuel : ℕ) :
    ℕ → MachineValue × ℕ → Option (MachineValue × ℕ)
  | 0, _ => none
  | rounds + 1, (value, steps) =>
    match value with
    | .constructor 0 [result] => some (result, steps)
    | .constructor 1 [query, .closure function captured] => do
      let query : PermutationQuery KeccakState ← decodeValue query
      let answer := encodeValue (permutationAnswer f query)
      let (value, price) ← evaluateFunctionBody P (fuel + 1) function (captured ++ [answer])
      P.continueRun f fuel rounds (value, steps + price + captured.length + 1)
    | _ => none

/-- **An oracle program's run** on an input against the permutation `f`, with `time` bounding the
rounds and the nested calls in a round: function `0` run on the input, then each call answered by
`f` (`continueRun`); the result and the steps. A call costs at least one step, so a run of at most
`time` steps has at most `time + 1` round ends. -/
noncomputable def OracleProgram.run (P : OracleProgram) (f : Permutation) (time : ℕ)
    (input : MachineValue) : Option (MachineValue × ℕ) := do
  let firstRound ← runMachineProgram P time input
  P.continueRun f time (time + 1) firstRound

/-- **The salt's seed under the permutation `f`**: Keccak-256 with Keccak-f[1600] replaced by `f`
of the salt's bytes and the guest's IV input. At `keccakF` it is `seedOfSalt`. -/
def seedUnder (G : SaltedGuest) (f : Permutation) (salt : Salt) : Digest :=
  Id.run (keccak256With (fun state ↦ pure (f state)) (digestBytes salt ++ ivInput G.program))

/-- **A program's output** on a salt against the permutation `f` within `time` steps: the program
run on the salt and its seed under `f`, its result if the run takes at most `time` steps, parsed. -/
noncomputable def OracleProgram.output {α : Type} [MachineDecoding α] (P : OracleProgram)
    (G : SaltedGuest) (f : Permutation) (salt : Salt) (time : ℕ) : Option α := do
  let input := encodeValue (salt, seedUnder G f salt)
  let (result, steps) ← P.run f time input
  guard (steps ≤ time)
  decodeValue result

/-- **A program's checked output** on a salt against the permutation `f` within `time` steps: the
program run on the salt and its seed under `f`, its result parsed as records, if the run's steps
and the permutation calls of checking the records (`Records.evaluations`) are together at most
`time`. -/
noncomputable def OracleProgram.checkedOutput (P : OracleProgram) (G : SaltedGuest)
    (f : Permutation) (salt : Salt) (time : ℕ) : Option Records := do
  let input := encodeValue (salt, seedUnder G f salt)
  let (result, steps) ← P.run f time input
  let records : Records ← decodeValue result
  guard (steps + records.evaluations G ≤ time)
  pure records

end
end Recursion.Salted

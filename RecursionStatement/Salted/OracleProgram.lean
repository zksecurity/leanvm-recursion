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

**Steps.** A round's steps are its price on the machine. A call costs `callPrice` steps, the
*price of a call*, a parameter of the model, and its continuation's application costs what the
machine charges for applying a closure: its body's price and one step for each captured value. The
unit is the machine's step. A call stands for an evaluation of the permutation at `callPrice`
steps, so a program of `time` steps makes at most `time / (callPrice + 1)` calls. Nothing is
assumed or proved about what computing Keccak-f[1600] on the machine costs: a program that computes
it pays the machine's price for it. A statement at a larger `callPrice` is about programs that pay
more for each call; who takes it as a statement about all computations assumes that Keccak-f[1600]
is not computed on the machine in fewer than `callPrice` steps.

**The record of a run** (`P.recordedRun callPrice f time input`): the same run with each call
recorded, its query and the permutation's answer, the latest first. A recorded run asks that every
query be written as the encoding of a state, each lane a number below `2^64`. The adversary's output
(`OracleProgram.outputFor`, `RecursionStatement/Salted/Event.lean`) is read off a recorded run.

These definitions are for a general salted guest `G`, an argument of each. The end statement's
names, without `For` and without the guest argument, are these definitions at the salted guest
(`RecursionStatement/AggregationSoundness.lean`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Cost Common

@[expose] public section

/-! ## Permutations -/

/-- **A permutation of the Keccak state**, as a program asks it: any function of the Keccak state.
A forward query at `x` is answered by `f x`; an inverse query at `y` by a state that `f` maps to `y`
where there is one (`permutationAnswer`), which for a permutation is `f⁻¹ y`. Keccak-f[1600] and
every permutation of the Keccak state are such functions; the theorems average over permutations
only. -/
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

/-- **An oracle program**: a program of leanVM's cost machine that may ask for the permutation. Its
run is a sequence of rounds, each a run of the machine that ends with a value: the program's result
(the constructor `0` with the result as its field), or a call for the permutation (the constructor
`1` with a query and a continuation as its fields, the query forward or backward at a state, the
continuation a closure of the program). A program that never asks returns its result in the
constructor `0`. -/
abbrev OracleProgram : Type := MachineProgram

/-- **The rest of an oracle program's run** against the permutation `f`, from the value a round
ends with and the steps so far. On a result, the result and the steps. On a call, the permutation's
answer to the query, then the next round: the continuation applied to the answer, that is, function
`function` of the program run on the continuation's captured values followed by the answer; then
the rest of the run from the value that round ends with. A call adds to the steps the next round's
price on the machine, one step for each captured value and `callPrice` steps for the call. The
first two are what the machine charges for applying a closure, which puts its captured values in
front of the arguments at one step each; charging the captured values keeps a continuation from
carrying data into every round for free. `fuel` (the nested calls in a round) and `rounds` (the
round ends) are bounds for termination only; `run` sets both from the time, so that they never cut
a run of at most `time` steps. -/
noncomputable def OracleProgram.continueRun (P : OracleProgram) (callPrice : ℕ) (f : Permutation)
    (fuel : ℕ) : ℕ → MachineValue × ℕ → Option (MachineValue × ℕ)
  | 0, _ => none
  | rounds + 1, (value, steps) =>
    match value with
    | .constructor 0 [result] => some (result, steps)
    | .constructor 1 [query, .closure function captured] => do
      let query : PermutationQuery KeccakState ← decodeValue query
      let answer := encodeValue (permutationAnswer f query)
      let (value, price) ← evaluateFunctionBody P (fuel + 1) function (captured ++ [answer])
      P.continueRun callPrice f fuel rounds (value, steps + price + captured.length + callPrice)
    | _ => none

/-- **An oracle program's run** on an input against the permutation `f`, a call at `callPrice`
steps: the first round, function `0` of the program run on the input on leanVM's cost machine, then
each call answered by `f` and the next round run (`continueRun`); the result and the steps, the sum
of the rounds' prices and of the calls' charges. `time` only bounds the run's length for
termination: a round's price is at least the nested calls in it and at least one step, so a run of
at most `time` steps nests at most `time` calls in a round and has at most `time + 1` round ends. -/
noncomputable def OracleProgram.run (P : OracleProgram) (callPrice : ℕ) (f : Permutation)
    (time : ℕ) (input : MachineValue) : Option (MachineValue × ℕ) := do
  let firstRound ← runMachineProgram P time input
  P.continueRun callPrice f time (time + 1) firstRound

/-- **The salt's seed under the permutation `f`**: Keccak-256 with Keccak-f[1600] replaced by `f`
of the salt's bytes and the guest's IV input. At `keccakF` it is `seedOfSalt`. -/
def seedUnder (G : SaltedGuest) (f : Permutation) (salt : Salt) : Digest :=
  Id.run (keccak256With (fun state ↦ pure (f state)) (digestBytes salt ++ ivInput G.program))

/-- **The rest of an oracle program's run with its calls recorded** against the permutation `f`,
from the value a round ends with, the steps so far and the record so far: as `continueRun`, each
call put in front of the record with the permutation's answer to it. The record holds each query as
a state; a call whose query is not the encoding of its state (a lane written as a number of `64` bits
or more, which the query's decoding reads modulo `2^64`) ends the run without a result. -/
noncomputable def OracleProgram.continueRecorded (P : OracleProgram) (callPrice : ℕ)
    (f : Permutation) (fuel : ℕ) :
    ℕ → MachineValue × ℕ × PermutationTranscript → Option (MachineValue × ℕ × PermutationTranscript)
  | 0, _ => none
  | rounds + 1, (value, steps, calls) =>
    match value with
    | .constructor 0 [result] => some (result, steps, calls)
    | .constructor 1 [queryValue, .closure function captured] => do
      let query : PermutationQuery KeccakState ← decodeValue queryValue
      guard (@decide (encodeValue query = queryValue) (Classical.propDecidable _))
      let answer := permutationAnswer f query
      let (value, price) ← evaluateFunctionBody P (fuel + 1) function
        (captured ++ [encodeValue answer])
      P.continueRecorded callPrice f fuel rounds
        (value, steps + price + captured.length + callPrice, (query, answer) :: calls)
    | _ => none

/-- **An oracle program's run with its calls recorded**: the run of `run`, and the record of its
calls, each query with the permutation's answer to it, the latest first. -/
noncomputable def OracleProgram.recordedRun (P : OracleProgram) (callPrice : ℕ) (f : Permutation)
    (time : ℕ) (input : MachineValue) : Option (MachineValue × ℕ × PermutationTranscript) := do
  let (value, steps) ← runMachineProgram P time input
  P.continueRecorded callPrice f time (time + 1) (value, steps, [])

end
end Recursion.Salted

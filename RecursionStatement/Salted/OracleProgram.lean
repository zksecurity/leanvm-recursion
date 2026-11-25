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

**The output** of a program on a salt against a permutation `f` within `time` steps
(`P.outputFor G callPrice f salt time`): the program run on the salt and its seed under `f`, its
result if the run takes at most `time` steps, parsed.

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

/-- **The rest of an oracle program's run** with an oracle, from the value a round ends with and
the steps so far: the oracle's queries `Q`, read off the call's value, answered by `answer`, a query
`q` at `price q` steps. On a result, the result and the steps. On a call, the oracle's answer to the
query, then the next round: the continuation applied to the answer, that is, function `function` of
the program run on the continuation's captured values followed by the answer; then the rest of the
run from the value that round ends with. A call adds to the steps the next round's price on the
machine, one step for each captured value and the query's price. The first two are what the
machine charges for applying a closure, which puts its captured values in front of the arguments
at one step each; charging the captured values keeps a continuation from carrying data into every
round for free. `fuel` (the nested calls in a round) and `rounds` (the round ends) are bounds for
termination only; `runWith` sets both from the time, so that they never cut a run of at most
`time` steps. -/
noncomputable def OracleProgram.continueRunWith (P : OracleProgram) {Q : Type} [MachineDecoding Q]
    (answer : Q → KeccakState) (price : Q → ℕ) (fuel : ℕ) :
    ℕ → MachineValue × ℕ → Option (MachineValue × ℕ)
  | 0, _ => none
  | rounds + 1, (value, steps) =>
    match value with
    | .constructor 0 [result] => some (result, steps)
    | .constructor 1 [query, .closure function captured] => do
      let query : Q ← decodeValue query
      let (value, cost) ← evaluateFunctionBody P (fuel + 1) function
        (captured ++ [encodeValue (answer query)])
      P.continueRunWith answer price fuel rounds
        (value, steps + cost + captured.length + price query)
    | _ => none

/-- **An oracle program's run** with an oracle on an input: the first round, function `0` of the
program run on the input on leanVM's cost machine, then each call answered by the oracle and the
next round run (`continueRunWith`); the result and the steps, the sum of the rounds' prices and of
the calls' charges. `time` only bounds the run's length for termination: a round's price is at
least the nested calls in it and at least one step, so a run of at most `time` steps nests at most
`time` calls in a round and has at most `time + 1` round ends. -/
noncomputable def OracleProgram.runWith (P : OracleProgram) {Q : Type} [MachineDecoding Q]
    (answer : Q → KeccakState) (price : Q → ℕ) (time : ℕ) (input : MachineValue) :
    Option (MachineValue × ℕ) := do
  let firstRound ← runMachineProgram P time input
  P.continueRunWith answer price time (time + 1) firstRound

/-- **The rest of an oracle program's run** against the permutation `f`, a call at `callPrice`
steps: the rest of its run with the queries forward or backward at a state (`PermutationQuery`),
answered by `f`, each at `callPrice` steps (`continueRunWith`). -/
noncomputable def OracleProgram.continueRun (P : OracleProgram) (callPrice : ℕ) (f : Permutation)
    (fuel : ℕ) : ℕ → MachineValue × ℕ → Option (MachineValue × ℕ) :=
  P.continueRunWith (Q := PermutationQuery KeccakState) (permutationAnswer f) (fun _ ↦ callPrice)
    fuel

/-- **An oracle program's run** on an input against the permutation `f`, a call at `callPrice`
steps: its run with the queries forward or backward at a state answered by `f`, each at
`callPrice` steps (`runWith`). -/
noncomputable def OracleProgram.run (P : OracleProgram) (callPrice : ℕ) (f : Permutation)
    (time : ℕ) (input : MachineValue) : Option (MachineValue × ℕ) :=
  P.runWith (Q := PermutationQuery KeccakState) (permutationAnswer f) (fun _ ↦ callPrice) time
    input

/-- **The salt's seed under the permutation `f`**: Keccak-256 with Keccak-f[1600] replaced by `f`
of the salt's bytes and the guest's IV input. At `keccakF` it is `seedOfSalt`. -/
def seedUnder (G : SaltedGuest) (f : Permutation) (salt : Salt) : Digest :=
  Id.run (keccak256With (fun state ↦ pure (f state)) (digestBytes salt ++ ivInput G.program))

/-- **A program's output** on a salt against the permutation `f` within `time` steps, a call at
`callPrice` steps: the program run on the salt and its seed under `f`, its result if the run takes
at most `time` steps, parsed. The steps that count toward `time` are the run's: its rounds' prices
on leanVM's cost machine and its calls for the permutation at `callPrice` steps each. -/
noncomputable def OracleProgram.outputFor {α : Type} [MachineDecoding α] (P : OracleProgram)
    (G : SaltedGuest) (callPrice : ℕ) (f : Permutation) (salt : Salt) (time : ℕ) : Option α := do
  let input := encodeValue (salt, seedUnder G f salt)
  let (result, steps) ← P.run callPrice f time input
  guard (steps ≤ time)
  decodeValue result

end
end Recursion.Salted

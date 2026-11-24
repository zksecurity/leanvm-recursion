/-
  RecursionStatement.Salted.Record

  The list of hash inputs read off the record of an adversary's calls to the permutation: the
  keyed inputs whose chains of forward calls the record holds.
-/

module

public import RecursionStatement.Salted.OracleProgram

/-!
# The list read off the record of calls

An adversary asks for the permutation through the driver of its run, which records every call with
its answer (`OracleProgram.recordedRun`). The list of hash inputs its proofs rely on is read off
that record.

**The key's state** (`keyStateUnder seed`): the keyed hash under the seed `σ` hashes `x` as
Keccak-256 of `σ ‖ 0^240 ‖ x`, whose first two blocks are the same for every `x`. Every keyed
digest continues from the state after them.

**The answer table** (`answerTable calls`): of the record's forward calls, for each capacity of an
answer (lanes `17` to `24`, read as a number, `capacityKey`), the latest call whose answer has it,
in increasing order of the capacity.

**A chain** to the input `x` of a forward call (`chainLanes calls st n x`) is followed backwards
from `x` through at most `n` calls. The state before `x` is the key's state `st` if `x` has its
capacity, and otherwise the answer of the latest call whose answer has the capacity of `x`. The
chain absorbs, for each call, the rate (lanes `0` to `16`) of its input XOR the rate of the state
before it.

**The list** (`recordList seed record`): for each call of the answer table, the input its chain of
at most four calls from the key's state spells (`chainInput`): the message whose Keccak padding is
the bytes the chain absorbs, if it has `64`, `384` or `512` bytes, the lengths of the verifier's
Merkle nodes and leaves. At most one input is read off each call of the table.

The reading reads the record without regard to the order of the calls. It is a function of the
record alone: an input the adversary hashed by computing Keccak-f itself, without asking for it,
has no chain in the record and is not listed.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash Common

@[expose] public section

/-- **The key's state under `seed`**: the keyed hash's two key blocks, the seed's `32` bytes and
`104` zeros, then `136` zeros, each absorbed by Keccak-f[1600] from the zero state. Every keyed
digest continues from it. -/
def keyStateUnder (seed : Digest) : KeccakState :=
  let permute : KeccakState → Id KeccakState := fun s ↦ pure (keccakF1600 s)
  Id.run (absorbBlockWith permute (Id.run (absorbBlockWith permute (Vector.replicate 25 0)
    (digestBytes seed ++ List.replicate 104 0))) (List.replicate 136 0))

/-- **The forward calls of a record**, each its input and its answer, in the record's order. -/
def forwardCalls : PermutationTranscript → List (KeccakState × KeccakState)
  | [] => []
  | (.forward x, y) :: record => (x, y) :: forwardCalls record
  | (.inverse _, _) :: record => forwardCalls record

/-- **The capacity of a state as a number**: lanes `17` to `24`, the digits in base `2^64`, lane
`17` the lowest. -/
def capacityKey (s : KeccakState) : ℕ :=
  Nat.ofDigits (2 ^ 64) ((List.range 8).map fun i ↦ (Keccak.lane s (17 + i)).toNat)

/-- **The answer table** of forward calls: for each capacity of an answer, in increasing order, the
first call of the list whose answer has that capacity. -/
def answerTable (calls : List (KeccakState × KeccakState)) : List (KeccakState × KeccakState) :=
  let capacities := ((calls.map fun c ↦ capacityKey c.2).dedup).mergeSort
  capacities.filterMap fun k ↦ calls.find? fun c ↦ capacityKey c.2 = k

/-- **The rate of `x` XOR the rate of `s`**: lanes `0` to `16`. -/
def rateXor (s x : KeccakState) : List UInt64 :=
  (List.range 17).map fun i ↦ Keccak.lane s i ^^^ Keccak.lane x i

/-- **The lanes a chain absorbs** from the state `st` to the input `x` of a forward call, through at
most `n` calls of `calls`: the rate of `x` XOR the rate of the state before `x`, after the lanes to
that state. The state before `x` is `st` if `x` has its capacity; otherwise it is the answer of the
first call of `calls` whose answer has the capacity of `x`, and the chain continues to that call's
input. -/
def chainLanes (calls : List (KeccakState × KeccakState)) (st : KeccakState) :
    ℕ → KeccakState → Option (List UInt64)
  | 0, _ => none
  | n + 1, x =>
    if capacityKey x = capacityKey st then some (rateXor st x)
    else (calls.find? fun c ↦ capacityKey c.2 = capacityKey x).bind fun c ↦
      (chainLanes calls st n c.1).map (· ++ rateXor c.2 x)

/-- **The input a chain spells**: the message whose Keccak padding is the bytes of the lanes the
chain absorbs, if it has `64`, `384` or `512` bytes. -/
def chainInput (lanes : List UInt64) : Option Bytes :=
  (keccakUnpadded (lanes.flatMap wordBytes)).filter fun m ↦
    m.length == 64 || m.length == 384 || m.length == 512

/-- **The list read off a record** under `seed`: for each call of the answer table of the record's
forward calls, the input that its chain of at most four calls from the key's state under `seed`
spells. -/
def recordList (seed : Digest) (record : PermutationTranscript) : List Bytes :=
  let calls := forwardCalls record
  (answerTable calls).filterMap fun c ↦
    (chainLanes calls (keyStateUnder seed) 4 c.1).bind chainInput

end
end Recursion.Salted

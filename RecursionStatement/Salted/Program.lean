/-
  RecursionStatement.Salted.Program

  Programs of leanVM's cost machine for the reduction: their bit length, a program shifted into a
  larger one, and the writer of the tree's records.
-/

module

public import RecursionStatement.Salted.Games

/-!
# Programs for the reduction

**The bit length** of a program of leanVM's cost machine (`MachineProgram.bits`) is the length
of its binary encoding `programCode`, in which every number of the program is written out: a
literal's numbers, tags, positions, field and function indices, the operations and the lengths of
lists. A number `n` is written as the count of its binary digits in unary, a zero, then the digits
(`natCode`, `2·⌊log₂ n⌋ + 3` bits for `n ≥ 1`); a term or a value as the number of its kind, then
its parts. A function index, in a call, a closure or a closure value, is written as its distance
from the index of the function whose body holds it, after a bit for the direction (`indexCode`);
the code starts with the count of functions. A program placed at other indices of a larger one,
its indices shifted with it, keeps the code of its bodies. The machine's `MachineProgram.size` is
not such a length: it counts a tag or an index as one, whatever its value.

**A shifted program** (`MachineProgram.shift k P`) is `P` with every function index raised by `k`:
in calls, in closures and in the closures of its literals. Placed at the indices `k` to
`k + |P| - 1` of a larger program, it runs as `P` does, its closures' indices raised by `k`.

**The records writer** (`recordsWriter`) is a program of six functions. Function `0` takes a tree
output's encoding and a tree's encoding and returns the encoding of the tree's records
(`treeRecords`, `RecursionStatement/Salted/Statement.lean`); functions `1` to `4` walk the tree's
list of nodes, one for each part of the records, and function `5` adds a node's collision records to
a list. It reads fields and builds constructors around them, so each node costs it a number of
steps that does not depend on the node's size.

**The records' weight** (`Records.weight`) bounds the evaluations of Keccak-f[1600] that checking
the records takes, besides those of the seed and of the IV input: a weight for each listed input,
statement, proof, batching record and matrix record, read off the lengths of their lists.

**The records checker** (`recordsChecker`) is a program of sixteen functions. Function `0` takes
records and a bound and returns the records if their weight is at most the bound, and fails
otherwise; the others walk the records' lists and add their weights.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost

@[expose] public section

/-! ## The bit length -/

/-- **The code of a number**: as many ones as it has binary digits, a zero, then its binary digits,
least significant first. -/
def natCode (n : ℕ) : List Bool := List.replicate n.bits.length true ++ false :: n.bits

/-- The number of a primitive operation. -/
def operationIndex : PrimitiveOperation → ℕ
  | .bitwiseAnd => 0 | .bitwiseOr => 1 | .bitwiseXor => 2 | .shiftLeft => 3 | .shiftRight => 4
  | .add => 5 | .truncatedSubtract => 6 | .equal => 7 | .lessThan => 8 | .multiply => 9
  | .divide => 10 | .modulo => 11 | .carrylessMultiply => 12 | .arraySize => 13 | .arrayGet => 14
  | .arraySet => 15 | .arrayPush => 16 | .arrayOfList => 17 | .arrayToList => 18
  | .arrayAppend => 19 | .arrayExtract => 20 | .arrayReplicate => 21

/-- **The code of a function index** `f` in the body of function `self`: a bit for the direction,
then the code of the distance from `self` to `f`. -/
def indexCode (self f : ℕ) : List Bool :=
  if self ≤ f then false :: natCode (f - self) else true :: natCode (self - f)

mutual

/-- **The code of a value** in the body of function `self`: its kind's number, then a number's
code, or a tag's code, or a function index's code (`indexCode`), the count of its parts and their
codes. -/
def valueCode (self : ℕ) : MachineValue → List Bool
  | .nat n => natCode 0 ++ natCode n
  | .constructor tag fields =>
    natCode 1 ++ natCode tag ++ natCode fields.length ++ valuesCode self fields
  | .array entries =>
    natCode 2 ++ natCode entries.toList.length ++ valuesCode self entries.toList
  | .closure f captured =>
    natCode 3 ++ indexCode self f ++ natCode captured.length ++ valuesCode self captured

/-- The codes of values, one after the other. -/
def valuesCode (self : ℕ) : List MachineValue → List Bool
  | [] => []
  | v :: vs => valueCode self v ++ valuesCode self vs

end

mutual

/-- **The code of a term** in the body of function `self`: its kind's number, then the codes of its
numbers and of its parts, a list of parts preceded by its length's code, a function index by
`indexCode`. -/
def termCode (self : ℕ) : Term → List Bool
  | .position i => natCode 0 ++ natCode i
  | .literal v => natCode 1 ++ valueCode self v
  | .primitive o ts =>
    natCode 2 ++ natCode (operationIndex o) ++ natCode ts.length ++ termsCode self ts
  | .constructor tag ts => natCode 3 ++ natCode tag ++ natCode ts.length ++ termsCode self ts
  | .field i t => natCode 4 ++ natCode i ++ termCode self t
  | .case t alts => natCode 5 ++ termCode self t ++ natCode alts.length ++ termsCode self alts
  | .letIn t b => natCode 6 ++ termCode self t ++ termCode self b
  | .call f ts => natCode 7 ++ indexCode self f ++ natCode ts.length ++ termsCode self ts
  | .closure f ts => natCode 8 ++ indexCode self f ++ natCode ts.length ++ termsCode self ts
  | .applyClosure t ts => natCode 9 ++ termCode self t ++ natCode ts.length ++ termsCode self ts

/-- The codes of terms, one after the other. -/
def termsCode (self : ℕ) : List Term → List Bool
  | [] => []
  | t :: ts => termCode self t ++ termsCode self ts

end

/-- **The codes of the bodies** of the functions `start`, `start + 1`, …, in order. -/
def bodiesCode : ℕ → List Term → List Bool
  | _, [] => []
  | start, t :: ts => termCode start t ++ bodiesCode (start + 1) ts

/-- **The code of a program**: the number of its functions, then their bodies' codes in order. -/
def programCode (program : MachineProgram) : List Bool :=
  natCode program.toList.length ++ bodiesCode 0 program.toList

/-- **The bit length of a program**: the length of its code, in which every number of the program
is written out in binary and every function index as its distance from the function that holds
it. -/
def _root_.LeanVM.Cost.MachineProgram.bits (program : MachineProgram) : ℕ :=
  (programCode program).length

/-! ## Shifted programs -/

mutual

/-- A value with every closure's function index raised by `k`. -/
def MachineValue.shift (k : ℕ) : MachineValue → MachineValue
  | .nat n => .nat n
  | .constructor tag fields => .constructor tag (MachineValue.shiftList k fields)
  | .array entries => .array ⟨MachineValue.shiftList k entries.toList⟩
  | .closure f captured => .closure (f + k) (MachineValue.shiftList k captured)

/-- Values, each shifted. -/
def MachineValue.shiftList (k : ℕ) : List MachineValue → List MachineValue
  | [] => []
  | v :: vs => MachineValue.shift k v :: MachineValue.shiftList k vs

end

mutual

/-- A term with every function index raised by `k`: in calls, in closures and in the closures of
its literals. -/
def Term.shift (k : ℕ) : Term → Term
  | .position i => .position i
  | .literal v => .literal (MachineValue.shift k v)
  | .primitive o ts => .primitive o (Term.shiftList k ts)
  | .constructor tag ts => .constructor tag (Term.shiftList k ts)
  | .field i t => .field i (Term.shift k t)
  | .case t alts => .case (Term.shift k t) (Term.shiftList k alts)
  | .letIn t b => .letIn (Term.shift k t) (Term.shift k b)
  | .call f ts => .call (f + k) (Term.shiftList k ts)
  | .closure f ts => .closure (f + k) (Term.shiftList k ts)
  | .applyClosure t ts => .applyClosure (Term.shift k t) (Term.shiftList k ts)

/-- Terms, each shifted. -/
def Term.shiftList (k : ℕ) : List Term → List Term
  | [] => []
  | t :: ts => Term.shift k t :: Term.shiftList k ts

end

/-- **A program shifted by `k`**: every body with its function indices raised by `k`, to be placed
at the indices `k` onwards of a larger program. -/
def _root_.LeanVM.Cost.MachineProgram.shift (k : ℕ) (program : MachineProgram) : MachineProgram :=
  program.map (Term.shift k)

/-! ## The records writer -/

/-- A list's `nil`: the constructor of tag `0`. -/
abbrev nilTerm : Term := .constructor 0 []

/-- A list's `cons` of two terms: the constructor of tag `1`. -/
abbrev consTerm (head tail : Term) : Term := .constructor 1 [head, tail]

/-- **The writer's entry** (function `0`), on a tree output's encoding (position `0`: its
statement, proof, list and DA root) and a tree's encoding (position `1`): the records'
constructor, its collision records the listed inputs, the derived DA claim of the DA root, if any,
and the nodes' collision records (function `1`); its proof records the list and the nodes'
statements and proofs (function `2`); its batching records (function `3`); its matrix records
(function `4`). -/
def writerEntry : Term :=
  let list := Term.field 2 (.position 0)
  let collisions := consTerm (.constructor 0 [list])
    (.case (.field 3 (.position 0))
      [.call 1 [.position 1], consTerm (.constructor 3 [.position 0]) (.call 1 [.position 2])])
  .constructor 0 [collisions, .constructor 0 [list, .call 2 [.position 1]],
    .call 3 [.position 1], .call 4 [.position 1]]

/-- **The collision records of the nodes** (function `1`): on the list of nodes, the records of the
first node (function `5`) before those of the rest. -/
def writerCollisions : Term :=
  .case (.position 0) [nilTerm, .call 5 [.position 0, .call 1 [.position 1]]]

/-- **The proof records of the nodes** (function `2`): each node's statement and proof. -/
def writerProofs : Term :=
  .case (.position 0) [nilTerm,
    consTerm (.constructor 0 [.field 1 (.position 0), .field 2 (.position 0)])
      (.call 2 [.position 1])]

/-- **The batching records of the nodes** (function `3`): for a decoded node, its witness's
children and batching hints. -/
def writerBatchings : Term :=
  .case (.position 0) [nilTerm,
    .case (.field 3 (.position 0)) [.call 3 [.position 1],
      consTerm
        (.constructor 0 [.field 0 (.field 2 (.position 0)), .field 4 (.field 2 (.position 0))])
        (.call 3 [.position 2])]]

/-- **The matrix records of the nodes** (function `4`): for a decoded node with a matrix, the root
of the DA claim it opens and the matrix. -/
def writerMatrices : Term :=
  .case (.position 0) [nilTerm,
    .case (.field 3 (.position 0)) [.call 4 [.position 1],
      .case (.field 3 (.field 2 (.position 0))) [.call 4 [.position 2],
        consTerm (.constructor 0 [.field 0 (.field 0 (.position 0)), .field 1 (.position 0)])
          (.call 4 [.position 3])]]]

/-- **A node's collision records before a list** (function `5`, on a node and the list): its
statement; for a decoded node, the decoded statement and, for a matrix, the DA claim it opens. -/
def writerNodeCollisions : Term :=
  consTerm (.constructor 1 [.field 1 (.position 0)])
    (.case (.field 3 (.position 0)) [.position 1,
      consTerm (.constructor 1 [.field 1 (.position 0)])
        (.case (.field 3 (.field 2 (.position 0))) [.position 2,
          consTerm (.constructor 2 [.field 0 (.position 0)]) (.position 3)])])

/-- **The records writer**: its six functions. -/
def recordsWriter : MachineProgram :=
  #[writerEntry, writerCollisions, writerProofs, writerBatchings, writerMatrices,
    writerNodeCollisions]

/-- **The writer's budget** for a list of at most `nodes` nodes: `64` steps a node in each of its
walks, and `64` for its entry. -/
def writerBudget (nodes : ℕ) : ℕ := 64 * 5 * (nodes + 1) + 64

/-! ## The records' weight -/

section Weight

open LeanVM.Node LeanVM.Protocol.Compile

/-- **The weight of listed inputs**: `3` and the length of each. Checking an input keyed under a
seed takes `⌊(272 + n)/136⌋ + 1 ≤ n + 3` evaluations of Keccak-f[1600] for `n` bytes. -/
def inputsWeight (inputs : List Bytes) : ℕ := (inputs.map fun input ↦ input.length + 3).sum

/-- **The weight of a statement**: `10` and the lengths of its two claim lists and of its deferred
claim's point. Its digest takes at most this many evaluations. -/
def statementWeight (statement : NodeStatement) : ℕ :=
  statement.claims.xmss.length + statement.claims.sphincs.length +
    statement.deferredClaim.bytecodePoint.length + 10

/-- **The weight of a proof**: `12674`, leanVM's bound on a verifier run's calls, and for each phase
of openings `1` and for each opening `3`, its leaf's length and three times its path's length. A
verifier run on it under the keyed hash takes at most this many evaluations. -/
def proofWeight (proof : Proof) : ℕ :=
  12674 + (proof.openings.map fun phase ↦
    (phase.map fun opening ↦ opening.leaf.length + 3 * opening.path.length + 3).sum + 1).sum

/-- **The weight of a collision record**: `2` and its inputs' weight, `1` and its statement's
weight, or `9` for a DA claim. -/
def CollisionRecord.weight : CollisionRecord → ℕ
  | .payloads inputs => inputsWeight inputs + 2
  | .statement nodeStatement => statementWeight nodeStatement + 1
  | .daClaim _ => 9
  | .derivedDaClaim _ => 9

/-- **The weight of a batching record**: `16`, two for each sumcheck round, and for each child its
statement's weight, the lengths of the points of its proof's claim and of its statement's deferred
claim, and `12`. -/
def BatchingRecord.weight (record : BatchingRecord) : ℕ :=
  (record.children.map fun child ↦ statementWeight child.statement +
      child.freshClaim.bytecodePoint.length + child.statement.deferredClaim.bytecodePoint.length +
      12).sum +
    2 * record.hints.sumcheckMessages.length + 16

/-- **The weight of a matrix record**: `8192` and `6144` for each row. Checking it hashes the `128`
cells of each of at most twice as many padded rows, `24` evaluations each, and computes the
membership challenge. -/
def MatrixRecord.weight (record : MatrixRecord) : ℕ := 6144 * record.matrix.rows.length + 8192

/-- **The weight of a player's records**: `1` and the weights of its parts. Checking the records
takes at most this many evaluations of Keccak-f[1600] besides those of the seed and of the IV
input, which do not depend on the records. -/
def Records.weight (records : Records) : ℕ :=
  (records.collisions.map CollisionRecord.weight).sum + inputsWeight records.proofs.list +
    (records.proofs.proofs.map fun p ↦ statementWeight p.1 + proofWeight p.2).sum +
    (records.batchings.map BatchingRecord.weight).sum +
    (records.matrices.map MatrixRecord.weight).sum + 1

end Weight

/-! ## The records checker -/

/-- A term that fails: a field of a constructor without fields. -/
abbrev failTerm : Term := .field 0 (.constructor 0 [])

/-- An addition of two terms. -/
abbrev addTerm (a b : Term) : Term := .primitive .add [a, b]

/-- A number. -/
abbrev natTerm (n : ℕ) : Term := .literal (.nat n)

/-- **The checker's entry** (function `0`), on records (position `0`) and a bound (position `1`):
the records' weight from `1` (function `1`); the records if the weight is at most the bound, a
failure otherwise. -/
def checkerEntry : Term :=
  .letIn (.call 1 [.position 0, natTerm 1])
    (.case (.primitive .lessThan [.position 2, .position 0]) [.position 1, failTerm])

/-- **The records' weight from `acc`** (function `1`): the collision records' (function `9`), the
proof records' (function `11`), the batching records' (function `14`), the matrix records'
(function `15`). -/
def checkerRecords : Term :=
  .case (.position 0) [.call 15 [.position 3, .call 14 [.position 2, .call 11 [.position 1,
    .call 9 [.position 0, .position 5]]]]]

/-- **A list's cells counted from `acc`** (function `2`), on a list, `acc` and a weight `w`: `w`
added for each cell. -/
def checkerCount : Term :=
  .case (.position 0) [.position 1,
    .call 2 [.position 1, addTerm (.position 3) (.position 4), .position 4]]

/-- **Listed inputs' weight from `acc`** (function `3`): for each input, `3` and its length. -/
def checkerInputs : Term :=
  .case (.position 0) [.position 1,
    .call 3 [.position 1, .call 2 [.position 0, addTerm (.position 3) (natTerm 3), natTerm 1]]]

/-- **A statement's weight from `acc`** (function `4`): `10` and the lengths of its two claim lists
and of its deferred claim's point. -/
def checkerStatement : Term :=
  .case (.position 0) [.case (.position 0) [.case (.position 4) [
    .call 2 [.position 2, .call 2 [.position 3,
      .call 2 [.position 0, addTerm (.position 8) (natTerm 10), natTerm 1], natTerm 1],
      natTerm 1]]]]

/-- **A phase's openings' weight from `acc`** (function `5`): for each opening, `3`, its leaf's
length and three times its path's length. -/
def checkerOpenings : Term :=
  .case (.position 0) [.position 1, .case (.position 0) [
    .call 5 [.position 4, .call 2 [.position 1,
      .call 2 [.position 2, addTerm (.position 6) (natTerm 3), natTerm 3], natTerm 1]]]]

/-- **The phases' weight from `acc`** (function `6`): for each phase, `1` and its openings'
weight. -/
def checkerPhases : Term :=
  .case (.position 0) [.position 1,
    .call 6 [.position 1, .call 5 [.position 0, addTerm (.position 3) (natTerm 1)]]]

/-- **A proof's weight from `acc`** (function `7`): `12674` and its phases' weight. -/
def checkerProof : Term :=
  .case (.position 0) [.call 6 [.position 1, addTerm (.position 3) (natTerm 12674)]]

/-- **A collision record's weight from `acc`** (function `8`): `2` and its inputs' weight, `1` and
its statement's weight, or `9`. -/
def checkerCollision : Term :=
  .case (.position 0) [.call 3 [.position 0, addTerm (.position 2) (natTerm 2)],
    .call 4 [.position 0, addTerm (.position 2) (natTerm 1)],
    addTerm (.position 2) (natTerm 9), addTerm (.position 2) (natTerm 9)]

/-- **The collision records' weight from `acc`** (function `9`). -/
def checkerCollisions : Term :=
  .case (.position 0) [.position 1, .call 9 [.position 1, .call 8 [.position 0, .position 3]]]

/-- **The statements' and proofs' weight from `acc`** (function `10`): for each pair, the
statement's weight and the proof's. -/
def checkerPairs : Term :=
  .case (.position 0) [.position 1, .case (.position 0) [
    .call 10 [.position 3, .call 7 [.position 1, .call 4 [.position 0, .position 5]]]]]

/-- **The proof records' weight from `acc`** (function `11`): the list's inputs' weight, then the
statements' and proofs'. -/
def checkerProofRecords : Term :=
  .case (.position 0) [.call 10 [.position 1, .call 3 [.position 0, .position 3]]]

/-- **The children's weight from `acc`** (function `12`): for each child, `12`, its statement's
weight and the lengths of the points of its proof's claim and of its statement's deferred claim. -/
def checkerChildren : Term :=
  .case (.position 0) [.position 1, .case (.position 0) [.case (.position 1) [.case (.position 2) [
    .case (.position 1) [
      .call 12 [.position 10, .call 2 [.position 0, .call 2 [.position 4,
        .call 4 [.position 6, addTerm (.position 12) (natTerm 12)], natTerm 1], natTerm 1]]]]]]]

/-- **A batching record's weight from `acc`** (function `13`): `16`, two for each sumcheck round,
and its children's weight. -/
def checkerBatching : Term :=
  .case (.position 0) [.case (.position 1) [
    .call 12 [.position 2, .call 2 [.position 0, addTerm (.position 5) (natTerm 16), natTerm 2]]]]

/-- **The batching records' weight from `acc`** (function `14`). -/
def checkerBatchings : Term :=
  .case (.position 0) [.position 1, .call 14 [.position 1, .call 13 [.position 0, .position 3]]]

/-- **The matrix records' weight from `acc`** (function `15`): for each, `8192` and `6144` for each
row. -/
def checkerMatrices : Term :=
  .case (.position 0) [.position 1, .case (.position 0) [.case (.position 1) [
    .call 15 [.position 4, .call 2 [.position 0, addTerm (.position 6) (natTerm 8192),
      natTerm 6144]]]]]

/-- **The records checker**: on records and a bound, the records if their weight
(`Records.weight`) is at most the bound; a failure otherwise. Its sixteen functions walk the
records' lists and add their weights. -/
def recordsChecker : MachineProgram :=
  #[checkerEntry, checkerRecords, checkerCount, checkerInputs, checkerStatement, checkerOpenings,
    checkerPhases, checkerProof, checkerCollision, checkerCollisions, checkerPairs,
    checkerProofRecords, checkerChildren, checkerBatching, checkerBatchings, checkerMatrices]

/-- **The checker's budget** at a bound `bound` on the records' weight:
`64 · (bound + 5) · (limbs + 1)`, with `limbs` the limbs of the bound. Each walked list cell adds at
least `1` to the weight and costs at most `32` steps times the limbs of the sums, which are at most
the bound, plus one. -/
def checkerBudget (bound : ℕ) : ℕ := 64 * (bound + 5) * (LeanVM.Cost.limbCount bound + 1)

end
end Recursion.Salted

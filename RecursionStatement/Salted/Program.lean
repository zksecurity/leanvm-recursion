/-
  RecursionStatement.Salted.Program

  Programs of leanVM's cost machine for the reduction: a program shifted into a larger one and the
  writer of the tree's records; the records' weight.
-/

module

public import RecursionStatement.Salted.Games
public import LeanVM.Salted.ProgramCode

/-!
# Programs for the reduction

**The bit length** of a program of leanVM's cost machine (`MachineProgram.bits`, in leanVM's
`LeanVM/Salted/ProgramCode.lean`) is the length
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
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost

@[expose] public section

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

end
end Recursion.Salted

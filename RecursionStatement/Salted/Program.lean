/-
  RecursionStatement.Salted.Program

  Programs of leanVM's cost machine for the reduction: their bit length, a program shifted into a
  larger one, and the writer of the tree's records.
-/

module

public import RecursionStatement.Salted.Games

/-!
# Programs for the reduction

**The bit length** of a program of leanVM's cost machine (`MachineProgram.bitLength`) is the length
of its binary encoding `programCode`, in which every number of the program is written out: a
literal's numbers, tags, positions, field and function indices, the operations and the lengths of
lists. A number `n` is written as the count of its binary digits in unary, a zero, then the digits
(`natCode`, `2·⌊log₂ n⌋ + 3` bits for `n ≥ 1`); a term or a value as the number of its kind, then
its parts. The machine's `MachineProgram.size` is not such a length: it counts a tag or an index as
one, whatever its value.

**A shifted program** (`MachineProgram.shift k P`) is `P` with every function index raised by `k`:
in calls, in closures and in the closures of its literals. Placed at the indices `k` to
`k + |P| - 1` of a larger program, it runs as `P` does, its closures' indices raised by `k`.

**The records writer** (`recordsWriter`) is a program of seven functions. Function `0` takes a tree
output's encoding and a tree's encoding and returns the encoding of the tree's records
(`treeRecords`, `RecursionStatement/Salted/Statement.lean`); functions `1` to `5` walk the tree's
list of nodes, one for each part of the records, and function `6` adds a node's collision records to
a list. It reads fields and builds constructors around them, so each node costs it a number of
steps that does not depend on the node's size.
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

mutual

/-- **The code of a value**: its kind's number, then a number's code, or a tag's or a function
index's code, the count of its parts and their codes. -/
def valueCode : MachineValue → List Bool
  | .nat n => natCode 0 ++ natCode n
  | .constructor tag fields =>
    natCode 1 ++ natCode tag ++ natCode fields.length ++ valuesCode fields
  | .array entries =>
    natCode 2 ++ natCode entries.toList.length ++ valuesCode entries.toList
  | .closure f captured => natCode 3 ++ natCode f ++ natCode captured.length ++ valuesCode captured

/-- The codes of values, one after the other. -/
def valuesCode : List MachineValue → List Bool
  | [] => []
  | v :: vs => valueCode v ++ valuesCode vs

end

mutual

/-- **The code of a term**: its kind's number, then the codes of its numbers and of its parts, a
list of parts preceded by its length's code. -/
def termCode : Term → List Bool
  | .position i => natCode 0 ++ natCode i
  | .literal v => natCode 1 ++ valueCode v
  | .primitive o ts => natCode 2 ++ natCode (operationIndex o) ++ natCode ts.length ++ termsCode ts
  | .constructor tag ts => natCode 3 ++ natCode tag ++ natCode ts.length ++ termsCode ts
  | .field i t => natCode 4 ++ natCode i ++ termCode t
  | .case t alts => natCode 5 ++ termCode t ++ natCode alts.length ++ termsCode alts
  | .letIn t b => natCode 6 ++ termCode t ++ termCode b
  | .call f ts => natCode 7 ++ natCode f ++ natCode ts.length ++ termsCode ts
  | .closure f ts => natCode 8 ++ natCode f ++ natCode ts.length ++ termsCode ts
  | .applyClosure t ts => natCode 9 ++ termCode t ++ natCode ts.length ++ termsCode ts

/-- The codes of terms, one after the other. -/
def termsCode : List Term → List Bool
  | [] => []
  | t :: ts => termCode t ++ termsCode ts

end

/-- **The code of a program**: the number of its functions, then their bodies' codes in order. -/
def programCode (program : MachineProgram) : List Bool :=
  natCode program.toList.length ++ termsCode program.toList

/-- **The bit length of a program**: the length of its code, in which every number of the program
is written out in binary. -/
def _root_.LeanVM.Cost.MachineProgram.bitLength (program : MachineProgram) : ℕ :=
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
and the nodes' collision records (function `1`); its seed links (function `2`); its proof records
the list and the nodes' statements and proofs (function `3`); its batching records (function `4`);
its matrix records (function `5`). -/
def writerEntry : Term :=
  let list := Term.field 2 (.position 0)
  let collisions := consTerm (.constructor 0 [list])
    (.case (.field 3 (.position 0))
      [.call 1 [.position 1], consTerm (.constructor 3 [.position 0]) (.call 1 [.position 2])])
  .constructor 0 [collisions, .call 2 [.position 1], .constructor 0 [list, .call 3 [.position 1]],
    .call 4 [.position 1], .call 5 [.position 1]]

/-- **The collision records of the nodes** (function `1`): on the list of nodes, the records of the
first node (function `6`) before those of the rest. -/
def writerCollisions : Term :=
  .case (.position 0) [nilTerm, .call 6 [.position 0, .call 1 [.position 1]]]

/-- **The seed links of the nodes** (function `2`): for a decoded node, its statement, the decoded
seed and the decoded statement, before those of the rest. -/
def writerSeedLinks : Term :=
  .case (.position 0) [nilTerm,
    .case (.field 3 (.position 0)) [.call 2 [.position 1],
      consTerm (.constructor 0 [.field 1 (.position 1), .field 0 (.position 0),
        .field 1 (.position 0)]) (.call 2 [.position 2])]]

/-- **The proof records of the nodes** (function `3`): each node's statement and proof. -/
def writerProofs : Term :=
  .case (.position 0) [nilTerm,
    consTerm (.constructor 0 [.field 1 (.position 0), .field 2 (.position 0)])
      (.call 3 [.position 1])]

/-- **The batching records of the nodes** (function `4`): for a decoded node, its witness's
children and batching hints. -/
def writerBatchings : Term :=
  .case (.position 0) [nilTerm,
    .case (.field 3 (.position 0)) [.call 4 [.position 1],
      consTerm
        (.constructor 0 [.field 0 (.field 2 (.position 0)), .field 4 (.field 2 (.position 0))])
        (.call 4 [.position 2])]]

/-- **The matrix records of the nodes** (function `5`): for a decoded node with a matrix, the root
of the DA claim it opens and the matrix. -/
def writerMatrices : Term :=
  .case (.position 0) [nilTerm,
    .case (.field 3 (.position 0)) [.call 5 [.position 1],
      .case (.field 3 (.field 2 (.position 0))) [.call 5 [.position 2],
        consTerm (.constructor 0 [.field 0 (.field 0 (.position 0)), .field 1 (.position 0)])
          (.call 5 [.position 3])]]]

/-- **A node's collision records before a list** (function `6`, on a node and the list): its
statement; for a decoded node, the decoded statement and, for a matrix, the DA claim it opens. -/
def writerNodeCollisions : Term :=
  consTerm (.constructor 1 [.field 1 (.position 0)])
    (.case (.field 3 (.position 0)) [.position 1,
      consTerm (.constructor 1 [.field 1 (.position 0)])
        (.case (.field 3 (.field 2 (.position 0))) [.position 2,
          consTerm (.constructor 2 [.field 0 (.position 0)]) (.position 3)])])

/-- **The records writer**: its seven functions. -/
def recordsWriter : MachineProgram :=
  #[writerEntry, writerCollisions, writerSeedLinks, writerProofs, writerBatchings, writerMatrices,
    writerNodeCollisions]

/-- **The writer's budget** for a tree of at most `maxTreeNodes depth` nodes: `64` steps a node in
each of its walks, and `64` for its entry. -/
def writerBudget (depth : ℕ) : ℕ := 64 * 6 * (maxTreeNodes depth + 1) + 64

end
end Recursion.Salted

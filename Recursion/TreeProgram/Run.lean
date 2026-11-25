/-
  Recursion.TreeProgram.Run

  The parse of a tree's encoding is the tree.
-/

module

public import Recursion.TreeProgram.Digest
public import RecursionStatement.Cost
public import Recursion.Tree
public import LeanVM.Cost.EvaluationsExtractor
public import LeanVM.Cost.Bounds.Guest.Budget
public import LeanVM.Cost.DecoderSize
public import LeanVM.Cost.Bounds.Guest.Valid
public import Recursion.TreeProgram.KeccakCost
public import LeanVM.Cost.DecoderSpec
public import LeanVM.Cost.Bounds.Evaluations

/-!
# The parse of a tree

`decodeTree_encodeValue`: the parse of a tree's encoding is the tree, a tree node's decoding being
lawful.
-/

namespace Recursion.TreeProgram

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node LeanVM.Cost LeanVM.Cost.Bounds

public section

/-! ## The parse -/

instance : LawfulMachineDecoding TreeNode := ⟨fun ⟨l, s, n, p, d⟩ ↦ by
  show (do pure ⟨← decodeValue (encodeValue l), ← decodeValue (encodeValue s),
    ← decodeValue (encodeValue n), ← decodeValue (encodeValue p),
    ← decodeValue (encodeValue d)⟩ : Option TreeNode) = _
  simp only [decodeValue_encodeValue, Option.pure_def, Option.bind_eq_bind, Option.bind_some]⟩

/-- **A tree's encoding parses as the tree.** -/
theorem decodeTree_encodeValue (nodes : List TreeNode) : decodeTree (encodeValue nodes) = some nodes :=
  decodeValue_encodeValue nodes

end

end Recursion.TreeProgram

/-
  RecursionStatement.Cost

  Tree nodes on leanVM's cost machine, and the prices of Keccak-256's blocks and of a node's
  public input.
-/

module

public import RecursionStatement.Tree
public import LeanVM.Cost.EvaluationsProgram
public import LeanVM.Salted.Decoding

/-!
# Tree nodes and Keccak-256 prices on the cost machine

leanVM's formalization prices programs of a cost machine in 64-bit word operations. A tree node is
encoded as its level, statement, node count, proof and decoding, and a tree as the list of its nodes
(`decodeTree`). `keccakBlockBudget` is the price of absorbing one block in Keccak-256 on leanVM's
compiled Keccak-f[1600], and `statementDigestBudget` the price of a node's public input for a
statement of a given number of signature claims and deferred cells.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node

@[expose] public section

/-! ## Tree nodes and prices -/

/-- A tree node's encoding: its level, statement, node count, proof and decoding. -/
instance : Cost.MachineEncoding TreeNode :=
  ⟨fun n ↦ .constructor 0 [Cost.encodeValue n.level, Cost.encodeValue n.statement,
    Cost.encodeValue n.nodeCount, Cost.encodeValue n.proof, Cost.encodeValue n.decoding]⟩

/-- A tree node from its encoding. -/
instance : Cost.MachineDecoding TreeNode where
  decodeValue
    | .constructor 0 [l, s, n, p, d] => do
      pure ⟨← Cost.decodeValue l, ← Cost.decodeValue s, ← Cost.decodeValue n,
        ← Cost.decodeValue p, ← Cost.decodeValue d⟩
    | _ => none

/-- **A tree from its encoding**: its nodes, in order; `none` on anything else. -/
def decodeTree : Cost.MachineValue → Option (List TreeNode) := Cost.decodeValue

/-- **A block's absorption in Keccak-256**: Keccak-f[1600] (leanVM's compiled permutation, at most
`335259`), the block's `17` lanes read off its bytes and XORed into the state, the block cut off
the input and the test of what remains. -/
def keccakBlockBudget : ℕ := 774000

/-- **A node's public input** for a statement of at most `claims` signature claims and `cells`
deferred cells, with a node count below `2^64`: Keccak-256 of the two claim lists (`64` bytes a
claim) and of the statement's preimage (`168` bytes and `24` a cell), `⌊n/136⌋ + 1` blocks for `n`
bytes, the claims', cells' and node count's bytes, and the digest's four lanes. -/
def statementDigestBudget (claims cells : ℕ) : ℕ :=
  (64 * claims / 136 + (24 * cells + 168) / 136 + 3) * keccakBlockBudget + 3201 * claims +
    2120 * cells + 19575

end
end Recursion

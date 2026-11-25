/-
  Recursion.ErasureTree.Walk

  The tree's walk: its first nodes, root first, each node before the nodes below it.
-/

module

public import Recursion.ErasureTree.Digest

/-!
# The walk

The walk enters the nodes of the tree that `extractNodes` lists, in the list's order, and stops
after a given number of nodes. Its state is the number of nodes left to enter and the nodes entered
so far, most recent first.

* `visit decode level d s n π st`: the walk from the node `(s, n, π)` at `level`, `d` levels down,
  from the state `st`: with no node left, nothing; otherwise the node with its decoding entered,
  then, with a level to go, its children's walks in turn, each child with the node count the
  decoding gives it.
* `walkFrom decode dec₀ nodes s n π`: the walk from the root `(s, n, π)` with its decoding `dec₀`
  given, of at most `nodes` nodes, `nodes` levels down, its list in order.
* **`visit_eq`**: from `(k, acc)`, the walk leaves `k` minus the subtree's length and the first `k`
  nodes of the subtree, reversed, in front of `acc`.
* **`walkFrom_eq`**: at the root's decoding, the walk lists the first `nodes` nodes of the tree to
  depth `nodes`.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Node
open Recursion.Salted

public section

/-- **The walk from the node `(s, n, π)` at `level`**, `d` levels down, its decoding given by
`decode`, from the state `st` of the nodes left to enter and the nodes entered: nothing with no node
left; otherwise the node with its decoding entered, then, with a level to go, the walks of its
decoded children in turn, each with the node count the decoding gives it. -/
@[expose] def visit (decode : NodeStatement → ℕ → Proof → Option SaltedDecoding) :
    ℕ → ℕ → NodeStatement → ℕ → Proof → ℕ × List TreeNode → ℕ × List TreeNode
  | level, d, s, n, π, st =>
    match st.1 with
    | 0 => st
    | k + 1 =>
      let dec := decode s n π
      let entered : ℕ × List TreeNode := (k, ⟨level, s, n, π, dec⟩ :: st.2)
      match d with
      | 0 => entered
      | d' + 1 => match dec with
        | some w => (w.witness.children.zip w.childCounts).foldl
            (fun t c ↦ visit decode (level + 1) d' c.1.statement c.2 c.1.proof t) entered
        | none => entered
termination_by _ d => d

/-- **The walk from a decoded root** `(s, n, π)`, its decoding `dec₀`, of at most `nodes` nodes,
`nodes` levels down: nothing for no node; otherwise the root entered, the walks of its decoded
children from level `1`, and the nodes entered in order. -/
@[expose] def walkFrom (decode : NodeStatement → ℕ → Proof → Option SaltedDecoding)
    (dec₀ : Option SaltedDecoding) (nodes : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof) :
    List TreeNode :=
  match nodes with
  | 0 => []
  | k + 1 =>
    let entered : ℕ × List TreeNode := (k, [⟨0, s, n, π, dec₀⟩])
    let st := match dec₀ with
      | some w => (w.witness.children.zip w.childCounts).foldl
          (fun t (c : Child × ℕ) ↦ visit decode 1 k c.1.statement c.2 c.1.proof t) entered
      | none => entered
    st.2.reverse

section Spec

variable (decode : NodeStatement → ℕ → Proof → Option SaltedDecoding)

/-- **The children's walks**, where each child's walk enters the first nodes of its subtree: they
enter the first nodes of the concatenated subtrees. -/
theorem foldl_visit_eq (level d : ℕ) (hv : ∀ (s : NodeStatement) (n : ℕ) (π : Proof) (k : ℕ)
      (acc : List TreeNode), visit decode level d s n π (k, acc) =
        (k - (extractNodes decode level d s n π).length,
          ((extractNodes decode level d s n π).take k).reverse ++ acc)) :
    ∀ (ps : List (Child × ℕ)) (k : ℕ) (acc : List TreeNode),
      ps.foldl (fun t c ↦ visit decode level d c.1.statement c.2 c.1.proof t) (k, acc) =
        (k - (ps.flatMap fun c ↦ extractNodes decode level d c.1.statement c.2 c.1.proof).length,
          ((ps.flatMap fun c ↦ extractNodes decode level d c.1.statement c.2 c.1.proof).take
            k).reverse ++ acc)
  | [], k, acc => by simp
  | p :: ps, k, acc => by
    rw [List.foldl_cons, hv, foldl_visit_eq level d hv ps, List.flatMap_cons, List.length_append,
      List.take_append, List.reverse_append, List.append_assoc, Nat.sub_add_eq]

/-- **The walk enters the first nodes of the subtree**: from `(k, acc)`, it leaves `k` minus the
subtree's length and the subtree's first `k` nodes, reversed, in front of `acc`. -/
theorem visit_eq : ∀ (d level : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof) (k : ℕ)
    (acc : List TreeNode), visit decode level d s n π (k, acc) =
      (k - (extractNodes decode level d s n π).length,
        ((extractNodes decode level d s n π).take k).reverse ++ acc)
  | d, level, s, n, π, 0, acc => by
    rw [visit]
    simp
  | 0, level, s, n, π, k + 1, acc => by
    rw [visit]
    simp [extractNodes]
  | d' + 1, level, s, n, π, k + 1, acc => by
    rw [visit]
    dsimp only
    cases hd : decode s n π with
    | none => simp [extractNodes, hd]
    | some w =>
      dsimp only
      rw [foldl_visit_eq decode (level + 1) d' (fun s' n' π' j acc ↦
        visit_eq d' (level + 1) s' n' π' j acc)]
      simp only [extractNodes, hd, List.length_cons, List.take_succ_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      congr 1
      omega

/-- **The walk from the root's decoding lists the first `nodes` nodes of the tree** to depth
`nodes`. -/
theorem walkFrom_eq (nodes : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof) :
    walkFrom decode (decode s n π) nodes s n π =
      (extractNodes decode 0 nodes s n π).take nodes := by
  cases nodes with
  | zero => rfl
  | succ k =>
    unfold walkFrom
    dsimp only
    cases hd : decode s n π with
    | none => simp [extractNodes, hd]
    | some w =>
      dsimp only
      rw [foldl_visit_eq decode 1 k (fun s' n' π' j acc ↦ visit_eq decode k 1 s' n' π' j acc)]
      simp [extractNodes, hd]

end Spec

cost_compile visitC measure fun _ _ d _ _ _ _ ↦ d := visit
cost_compile walkFromC := walkFrom

end

end Recursion.ErasureTree

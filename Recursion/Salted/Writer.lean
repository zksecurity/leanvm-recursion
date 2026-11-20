/-
  Recursion.Salted.Writer

  The records writer, run on an output that parses as a tree output and a value that parses as a
  tree, returns the records of the tree, at a price linear in the tree's nodes.
-/

module

public import Recursion.Salted.Decode

/-!
# The records writer, run

Let `Q` hold the records writer shifted by `w`. On values `x` and `y` that parse as a tree output
`o` and a list of nodes `tree`, the writer's entry returns a value that parses as `treeRecords o
tree`, within `64 · 6 · (|tree| + 1) + 64` (`writer_runs`). Each walk of the list costs at most `64`
a node: it reads fields and builds constructors around them, whatever their size.

The parses are read backwards (`treeNode_inv`, `option_inv`, …): a value that parses as a structure
is the constructor of its fields, each of which parses as the field.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Lists -/

theorem eq_ofList_of_toList? :
    ∀ {v : MachineValue} {ys : List MachineValue}, v.toList? = some ys → v = MachineValue.ofList ys
  | .constructor 0 [], ys, h => by
    simp only [MachineValue.toList?, Option.some.injEq] at h
    subst h
    rfl
  | .constructor 1 [x, xs], ys, h => by
    simp only [MachineValue.toList?, Option.map_eq_some_iff] at h
    obtain ⟨zs, hzs, rfl⟩ := h
    rw [eq_ofList_of_toList? hzs]
    rfl
  | .nat _, _, h | .array _, _, h | .closure _ _, _, h => by simp [MachineValue.toList?] at h
  | .constructor 0 (_ :: _), _, h => by simp [MachineValue.toList?] at h
  | .constructor 1 [], _, h | .constructor 1 [_], _, h => by simp [MachineValue.toList?] at h
  | .constructor 1 (_ :: _ :: _ :: _), _, h => by simp [MachineValue.toList?] at h
  | .constructor (_ + 2) _, _, h => by simp [MachineValue.toList?] at h

theorem toList?_ofList : ∀ ys : List MachineValue, (MachineValue.ofList ys).toList? = some ys
  | [] => rfl
  | y :: ys => by simp [MachineValue.ofList, MachineValue.toList?, toList?_ofList ys]

section Parse

variable {α : Type} [MachineDecoding α]

/-- A value that parses as a list is the list of values that parse as its elements. -/
theorem list_inv {v : MachineValue} {l : List α} (h : decodeValue (α := List α) v = some l) :
    ∃ ys, v = MachineValue.ofList ys ∧ ys.mapM decodeValue = some l := by
  change (MachineValue.toList? v).bind (·.mapM decodeValue) = some l at h
  obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ys, eq_ofList_of_toList? hys, h⟩

theorem decode_ofList {ys : List MachineValue} {l : List α} (h : ys.mapM decodeValue = some l) :
    decodeValue (α := List α) (MachineValue.ofList ys) = some l := by
  change (MachineValue.toList? _).bind (·.mapM decodeValue) = some l
  rw [toList?_ofList, Option.bind_some, h]

theorem decode_nil : decodeValue (α := List α) (.constructor 0 []) = some [] := rfl

theorem decode_cons {x xs : MachineValue} {a : α} {l : List α} (hx : decodeValue x = some a)
    (hxs : decodeValue (α := List α) xs = some l) :
    decodeValue (α := List α) (.constructor 1 [x, xs]) = some (a :: l) := by
  obtain ⟨ys, rfl, hys⟩ := list_inv hxs
  have : MachineValue.constructor 1 [x, MachineValue.ofList ys] = MachineValue.ofList (x :: ys) :=
    rfl
  rw [this]
  exact decode_ofList (by simp [List.mapM_cons, hx, hys])

theorem mapM_cons_inv {y : MachineValue} {ys : List MachineValue} {l : List α}
    (h : (y :: ys).mapM decodeValue = some l) :
    ∃ a l', decodeValue y = some a ∧ ys.mapM decodeValue = some l' ∧ l = a :: l' := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, l', hl, rfl⟩ := h
  exact ⟨a, l', ha, hl, rfl⟩

theorem mapM_nil_inv {l : List α} (h : ([] : List MachineValue).mapM decodeValue = some l) :
    l = [] := by
  simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
  exact h.symm

end Parse

/-! ## Parses read backwards -/

theorem option_inv {β : Type} [MachineDecoding β] {v : MachineValue} {o : Option β}
    (h : decodeValue v = some o) :
    (v = .constructor 0 [] ∧ o = none) ∨
      ∃ bv b, v = .constructor 1 [bv] ∧ decodeValue bv = some b ∧ o = some b := by
  unfold decodeValue at h
  unfold instMachineDecodingOption at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inr ⟨_, b, rfl, hb, rfl⟩
  · simp at h

theorem prod_inv {β γ : Type} [MachineDecoding β] [MachineDecoding γ] {v : MachineValue}
    {p : β × γ} (h : decodeValue v = some p) :
    ∃ bv cv, v = .constructor 0 [bv, cv] ∧ decodeValue bv = some p.1 ∧ decodeValue cv = some p.2 := by
  unfold decodeValue at h
  unfold instMachineDecodingProd at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, c, hc, rfl⟩ := h
    exact ⟨_, _, rfl, hb, hc⟩
  · simp at h

theorem treeNode_inv {v : MachineValue} {n : TreeNode} (h : decodeValue v = some n) :
    ∃ lv sv pv dv, v = .constructor 0 [lv, sv, pv, dv] ∧
      decodeValue (α := NodeStatement) sv = some n.statement ∧
      decodeValue (α := Proof) pv = some n.proof ∧
      decodeValue (α := Option SeedStatementAndWitness) dv = some n.decoding := by
  unfold decodeValue at h
  unfold instMachineDecodingTreeNode at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨l, -, s, hs, p, hp, d, hd, rfl⟩ := h
    exact ⟨_, _, _, _, rfl, hs, hp, hd⟩
  · simp at h

theorem decoded_inv {v : MachineValue} {d : SeedStatementAndWitness} (h : decodeValue v = some d) :
    ∃ sdv stv wv, v = .constructor 0 [sdv, stv, wv] ∧ decodeValue (α := Digest) sdv = some d.seed ∧
      decodeValue (α := NodeStatement) stv = some d.statement ∧
      decodeValue (α := NodeWitness) wv = some d.witness := by
  unfold decodeValue at h
  unfold instMachineDecodingSeedStatementAndWitness at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨s, hs, t, ht, x, hx, rfl⟩ := h
    exact ⟨_, _, _, rfl, hs, ht, hx⟩
  · simp at h

theorem witness_inv {v : MachineValue} {w : NodeWitness} (h : decodeValue v = some w) :
    ∃ cv xv sv mv hv, v = .constructor 0 [cv, xv, sv, mv, hv] ∧
      decodeValue (α := List Child) cv = some w.children ∧
      decodeValue (α := Option (DaClaim × Da.MatrixWitness)) mv = some w.daMatrix ∧
      decodeValue (α := BatchingHints) hv = some w.batchingHints := by
  unfold decodeValue at h
  unfold instMachineDecodingNodeWitness at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c, hc, x, -, s, -, m, hm, b, hb, rfl⟩ := h
    exact ⟨_, _, _, _, _, rfl, hc, hm, hb⟩
  · simp at h

theorem daClaim_inv {v : MachineValue} {c : DaClaim} (h : decodeValue v = some c) :
    ∃ rv zv, v = .constructor 0 [rv, zv] ∧ decodeValue (α := Digest) rv = some c.daRoot := by
  unfold decodeValue at h
  unfold instMachineDecodingDaClaim at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r, hr, z, -, rfl⟩ := h
    exact ⟨_, _, rfl, hr⟩
  · simp at h

theorem treeOutput_inv {v : MachineValue} {o : TreeOutput} (h : decodeValue v = some o) :
    ∃ sv pv lv rv, v = .constructor 0 [sv, pv, lv, rv] ∧
      decodeValue (α := List Bytes) lv = some o.list ∧
      decodeValue (α := Option Digest) rv = some o.daRoot := by
  unfold decodeValue at h
  unfold instMachineDecodingTreeOutput at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨s, -, p, -, l, hl, r, hr, rfl⟩ := h
    exact ⟨_, _, _, _, rfl, hl, hr⟩
  · simp at h

/-! ## Parses of the records -/

theorem decode_prod {β γ : Type} [MachineDecoding β] [MachineDecoding γ] {bv cv : MachineValue}
    {b : β} {c : γ} (hb : decodeValue bv = some b) (hc : decodeValue cv = some c) :
    decodeValue (α := β × γ) (.constructor 0 [bv, cv]) = some (b, c) := by
  unfold decodeValue
  unfold instMachineDecodingProd
  simp [hb, hc]

theorem decode_payloads {x : MachineValue} {l : List Bytes} (h : decodeValue x = some l) :
    decodeValue (α := CollisionRecord) (.constructor 0 [x]) = some (.payloads l) := by
  unfold decodeValue
  unfold instMachineDecodingCollisionRecord
  simp [h]

theorem decode_statementRecord {x : MachineValue} {s : NodeStatement} (h : decodeValue x = some s) :
    decodeValue (α := CollisionRecord) (.constructor 1 [x]) = some (.statement s) := by
  unfold decodeValue
  unfold instMachineDecodingCollisionRecord
  simp [h]

theorem decode_daClaimRecord {x : MachineValue} {c : DaClaim} (h : decodeValue x = some c) :
    decodeValue (α := CollisionRecord) (.constructor 2 [x]) = some (.daClaim c) := by
  unfold decodeValue
  unfold instMachineDecodingCollisionRecord
  simp [h]

theorem decode_derivedRecord {x : MachineValue} {r : Digest} (h : decodeValue x = some r) :
    decodeValue (α := CollisionRecord) (.constructor 3 [x]) = some (.derivedDaClaim r) := by
  unfold decodeValue
  unfold instMachineDecodingCollisionRecord
  simp [h]

theorem decode_seedLink {sv dv tv : MachineValue} {s t : NodeStatement} {d : Digest}
    (hs : decodeValue sv = some s) (hd : decodeValue dv = some d) (ht : decodeValue tv = some t) :
    decodeValue (α := SeedLinkRecord) (.constructor 0 [sv, dv, tv]) = some ⟨s, d, t⟩ := by
  unfold decodeValue
  unfold instMachineDecodingSeedLinkRecord
  simp [hs, hd, ht]

theorem decode_proofRecords {lv pv : MachineValue} {l : List Bytes} {p : List (NodeStatement × Proof)}
    (hl : decodeValue lv = some l) (hp : decodeValue pv = some p) :
    decodeValue (α := ProofRecords) (.constructor 0 [lv, pv]) = some ⟨l, p⟩ := by
  unfold decodeValue
  unfold instMachineDecodingProofRecords
  simp [hl, hp]

theorem decode_batching {cv hv : MachineValue} {c : List Child} {h : BatchingHints}
    (hc : decodeValue cv = some c) (hh : decodeValue hv = some h) :
    decodeValue (α := BatchingRecord) (.constructor 0 [cv, hv]) = some ⟨c, h⟩ := by
  unfold decodeValue
  unfold instMachineDecodingBatchingRecord
  simp [hc, hh]

theorem decode_matrix {rv mv : MachineValue} {r : Digest} {m : Da.MatrixWitness}
    (hr : decodeValue rv = some r) (hm : decodeValue mv = some m) :
    decodeValue (α := MatrixRecord) (.constructor 0 [rv, mv]) = some ⟨r, m⟩ := by
  unfold decodeValue
  unfold instMachineDecodingMatrixRecord
  simp [hr, hm]

theorem decode_records {cv sv pv bv mv : MachineValue} {r : Records}
    (hc : decodeValue cv = some r.collisions) (hs : decodeValue sv = some r.seedLinks)
    (hp : decodeValue pv = some r.proofs) (hb : decodeValue bv = some r.batchings)
    (hm : decodeValue mv = some r.matrices) :
    decodeValue (α := Records) (.constructor 0 [cv, sv, pv, bv, mv]) = some r := by
  unfold decodeValue
  unfold instMachineDecodingRecords
  simp [hc, hs, hp, hb, hm]

end
end Recursion.Salted

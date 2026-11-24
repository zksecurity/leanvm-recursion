/-
  Recursion.ErasureTree.Seen

  The walk with the keys of the nodes met so far in a sorted map, compiled.
-/

module

public import Recursion.ErasureTree.Table
public import Recursion.ErasureTree.Normalize
public import RecursionStatement.Salted.Statement

/-!
# The walk with a sorted set of the nodes met

The table of the walk (`visit`, `Recursion/ErasureTree/Table.lean`) is a list, and the test whether
it holds a node scans it. `visitIn` keeps beside the list the keys of its nodes in a sorted map
(leanVM's `SortedMap`), and tests a node by one lookup there.

* **The node's key** (`nodeKey level s π`): a list of naturals, the level, then the statement's and
  the proof's parts in order, each list's elements after a `1` and the list ended by a `0`
  (`encList`). Each part's encoding is prefix-free (`PrefixFree`), so the key determines the node
  (**`nodeKey_inj`**).
* **`visitIn_spec`**, **`walkFromIn_eq`**: where the sorted map holds exactly the keys of the
  list's nodes (`SeenRep`), the walk with it computes the walk's list, and the walk from a decoded
  root with it is the walk from a decoded root (`walkFrom`).
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Extraction.Fast Recursion.Salted

public section

/-! ## The node's key -/

/-- **A list's encoding** under `f`: each element's encoding after a `1`, and a `0` at the end. -/
@[expose] def encList {α : Type} (f : α → List ℕ) : List α → List ℕ
  | [] => [0]
  | a :: as => 1 :: (f a ++ encList f as)

/-- A field element, its word. -/
@[expose] def encK (k : K) : List ℕ := [k.lane.toNat]

/-- An extension field element, its three limbs' words. -/
@[expose] def encE (x : E) : List ℕ :=
  [(x.limb 0).lane.toNat, (x.limb 1).lane.toNat, (x.limb 2).lane.toNat]

/-- A digest, its four words. -/
@[expose] def encDigest (d : Digest) : List ℕ := d.toList.map UInt64.toNat

/-- A leanXMSS claim: the key's root and parameter, the message. -/
@[expose] def encXmss (c : LeanXmssClaim) : List ℕ :=
  [c.1.root.toNat, c.1.parameter.toNat, c.2.toNat]

/-- A leanSPHINCS claim: the key's public seed and root, the message. -/
@[expose] def encSphincs (c : LeanSphincsClaim) : List ℕ :=
  [c.1.publicSeed.toNat, c.1.root.toNat, c.2.toNat]

/-- A statement: its leanXMSS and leanSPHINCS claims, its DA digest, its deferred claim's point and
value. -/
@[expose] def encStatement (s : NodeStatement) : List ℕ :=
  encList encXmss s.claims.xmss ++ (encList encSphincs s.claims.sphincs ++
    (encDigest s.claims.daDigest ++ (encList encE s.deferredClaim.bytecodePoint ++
      encE s.deferredClaim.bytecodeValue)))

/-- An opening: its leaf's index, its leaf's words, its path's digests. -/
@[expose] def encOpening (o : Opening) : List ℕ :=
  o.leafIndex :: (encList encK o.leaf ++ encList encDigest o.path)

/-- A proof: its stream, its openings phase by phase. -/
@[expose] def encProof (π : Proof) : List ℕ :=
  encList encE π.stream ++ encList (encList encOpening) π.openings

/-- **The key of the node** at `level` with the statement `s` and the proof `π`. -/
@[expose] def nodeKey (level : ℕ) (s : NodeStatement) (π : Proof) : List ℕ :=
  level :: (encStatement s ++ encProof π)

/-! ## The key determines the node -/

/-- **A prefix-free encoding**: an encoding followed by anything determines the value and what
follows. -/
def PrefixFree {α : Type} (f : α → List ℕ) : Prop :=
  ∀ a b (r r' : List ℕ), f a ++ r = f b ++ r' → a = b ∧ r = r'

theorem prefixFree_of_length {α : Type} {f : α → List ℕ} (n : ℕ) (hl : ∀ a, (f a).length = n)
    (hi : Function.Injective f) : PrefixFree f := by
  intro a b r r' h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hl, hl])
  exact ⟨hi h1, h2⟩

theorem prefixFree_encList {α : Type} {f : α → List ℕ} (hf : PrefixFree f) :
    PrefixFree (encList f) := by
  intro a
  induction a with
  | nil =>
    intro b r r' h
    cases b with
    | nil => simpa [encList] using h
    | cons y bs => simp [encList] at h
  | cons x as ih =>
    intro b r r' h
    cases b with
    | nil => simp [encList] at h
    | cons y bs =>
      simp only [encList, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := hf x y _ _ h
      obtain ⟨rfl, h2⟩ := ih bs r r' h1
      exact ⟨rfl, h2⟩

theorem prefixFree_encK : PrefixFree encK :=
  prefixFree_of_length 1 (fun _ ↦ rfl) fun a b h ↦ by
    simp only [encK, List.cons.injEq, and_true] at h
    exact LeanVM.Semantics.K.lane_injective (UInt64.toNat_inj.mp h)

theorem prefixFree_encE : PrefixFree encE :=
  prefixFree_of_length 3 (fun _ ↦ rfl) fun a b h ↦ by
    simp only [encE, List.cons.injEq, and_true] at h
    obtain ⟨h0, h1, h2⟩ := h
    refine E.ext fun i ↦ ?_
    fin_cases i
    · exact LeanVM.Semantics.K.lane_injective (UInt64.toNat_inj.mp h0)
    · exact LeanVM.Semantics.K.lane_injective (UInt64.toNat_inj.mp h1)
    · exact LeanVM.Semantics.K.lane_injective (UInt64.toNat_inj.mp h2)

theorem prefixFree_encDigest : PrefixFree encDigest :=
  prefixFree_of_length 4 (fun d ↦ by simp [encDigest]) fun a b h ↦ by
    simp only [encDigest] at h
    exact Vector.toList_inj.1
      ((List.map_injective_iff.2 fun x y hxy ↦ UInt64.toNat_inj.mp hxy) h)

theorem prefixFree_encXmss : PrefixFree encXmss :=
  prefixFree_of_length 3 (fun _ ↦ rfl) fun a b h ↦ by
    obtain ⟨⟨r, p⟩, m⟩ := a
    obtain ⟨⟨r', p'⟩, m'⟩ := b
    simp only [encXmss, List.cons.injEq, and_true] at h
    obtain ⟨h0, h1, h2⟩ := h
    rw [BitVec.toNat_inj.mp h0, BitVec.toNat_inj.mp h1, BitVec.toNat_inj.mp h2]

theorem prefixFree_encSphincs : PrefixFree encSphincs :=
  prefixFree_of_length 3 (fun _ ↦ rfl) fun a b h ↦ by
    obtain ⟨⟨r, p⟩, m⟩ := a
    obtain ⟨⟨r', p'⟩, m'⟩ := b
    simp only [encSphincs, List.cons.injEq, and_true] at h
    obtain ⟨h0, h1, h2⟩ := h
    rw [BitVec.toNat_inj.mp h0, BitVec.toNat_inj.mp h1, BitVec.toNat_inj.mp h2]

theorem prefixFree_encStatement : PrefixFree encStatement := by
  intro a b r r' h
  obtain ⟨⟨x, s, d⟩, ⟨pt, v⟩⟩ := a
  obtain ⟨⟨x', s', d'⟩, ⟨pt', v'⟩⟩ := b
  simp only [encStatement, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := prefixFree_encList prefixFree_encXmss _ _ _ _ h
  obtain ⟨rfl, h2⟩ := prefixFree_encList prefixFree_encSphincs _ _ _ _ h1
  obtain ⟨rfl, h3⟩ := prefixFree_encDigest _ _ _ _ h2
  obtain ⟨rfl, h4⟩ := prefixFree_encList prefixFree_encE _ _ _ _ h3
  obtain ⟨rfl, h5⟩ := prefixFree_encE _ _ _ _ h4
  exact ⟨rfl, h5⟩

theorem prefixFree_encOpening : PrefixFree encOpening := by
  intro a b r r' h
  obtain ⟨i, l, p⟩ := a
  obtain ⟨i', l', p'⟩ := b
  simp only [encOpening, List.cons_append, List.cons.injEq, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := h
  obtain ⟨rfl, h2⟩ := prefixFree_encList prefixFree_encK _ _ _ _ h1
  obtain ⟨rfl, h3⟩ := prefixFree_encList prefixFree_encDigest _ _ _ _ h2
  exact ⟨rfl, h3⟩

theorem prefixFree_encProof : PrefixFree encProof := by
  intro a b r r' h
  obtain ⟨s, o⟩ := a
  obtain ⟨s', o'⟩ := b
  simp only [encProof, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := prefixFree_encList prefixFree_encE _ _ _ _ h
  obtain ⟨rfl, h2⟩ := prefixFree_encList (prefixFree_encList prefixFree_encOpening) _ _ _ _ h1
  exact ⟨rfl, h2⟩

/-- **The key determines the node.** -/
theorem nodeKey_inj {l l' : ℕ} {s s' : NodeStatement} {π π' : Proof}
    (h : nodeKey l s π = nodeKey l' s' π') : l = l' ∧ s = s' ∧ π = π' := by
  simp only [nodeKey, List.cons.injEq] at h
  obtain ⟨rfl, h1⟩ := h
  obtain ⟨rfl, h2⟩ := prefixFree_encStatement _ _ _ _ h1
  have h' : encProof π ++ [] = encProof π' ++ [] := by simpa using h2
  obtain ⟨rfl, -⟩ := prefixFree_encProof _ _ _ _ h'
  exact ⟨rfl, rfl, rfl⟩

/-! ## The walk with the sorted set -/

/-- **The walk from the node `(s, π)` at `level` with the sorted set of the keys met**, `d` levels
down, its decoding given by `decode`, in front of the list and the set `st`: nothing if the set
holds the node's key; otherwise its children's walks, each in front of what the walk before left,
then the node with its decoding in front of the list, and its key in the set. -/
@[expose] def visitIn (decode : NodeStatement → Proof → Option SeedStatementAndWitness) :
    ℕ → ℕ → NodeStatement → Proof → List TreeNode × SortedMap (List ℕ) Unit →
      List TreeNode × SortedMap (List ℕ) Unit
  | level, d, s, π, st =>
    let k := nodeKey level s π
    if st.2.contains k then st
    else
      let dec := decode s π
      let rest := match d with
        | 0 => st
        | d' + 1 => match dec with
          | some w => w.witness.children.foldl
              (fun t (c : Child) ↦ visitIn decode (level + 1) d' c.statement c.proof t) st
          | none => st
      (⟨level, s, π, dec⟩ :: rest.1, rest.2.insert k ())
termination_by _ d => d

/-- **The walk from a decoded root with the sorted set** `(s, π)`, its decoding `dec₀`, `depth`
levels down: the children's walks from level `1` with the empty list and set, then the root with
its decoding in front of the list. -/
@[expose] def walkFromIn (decode : NodeStatement → Proof → Option SeedStatementAndWitness)
    (dec₀ : Option SeedStatementAndWitness) (depth : ℕ) (s : NodeStatement) (π : Proof) :
    List TreeNode :=
  let rest := match depth with
    | 0 => ([], SortedMap.empty)
    | d' + 1 => match dec₀ with
      | some w => w.witness.children.foldl
          (fun t (c : Child) ↦ visitIn decode 1 d' c.statement c.proof t) ([], SortedMap.empty)
      | none => ([], SortedMap.empty)
  ⟨0, s, π, dec₀⟩ :: rest.1

/-- **The set holds the keys of the list's nodes**, and no others. -/
def SeenRep (table : List TreeNode) (seen : SortedMap (List ℕ) Unit) : Prop :=
  ∀ k, seen.contains k = true ↔ ∃ n ∈ table, nodeKey n.level n.statement n.proof = k

theorem seenRep_empty : SeenRep [] SortedMap.empty := fun k ↦ by
  simp [SortedMap.contains, SortedMap.get?, SortedMap.empty]

/-- **The set's test is the table's.** -/
theorem holds_eq_contains {table : List TreeNode} {seen : SortedMap (List ℕ) Unit}
    (h : SeenRep table seen) (level : ℕ) (s : NodeStatement) (π : Proof) :
    holds level s π table = seen.contains (nodeKey level s π) := by
  rw [Bool.eq_iff_iff, holds_iff, h]
  constructor
  · rintro ⟨n, hn, rfl, rfl, rfl⟩
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, hk⟩
    obtain ⟨h1, h2, h3⟩ := nodeKey_inj hk
    exact ⟨n, hn, h1, h2, h3⟩

theorem seenRep_cons {table : List TreeNode} {seen : SortedMap (List ℕ) Unit}
    (h : SeenRep table seen) (n : TreeNode) :
    SeenRep (n :: table) (seen.insert (nodeKey n.level n.statement n.proof) ()) := by
  intro k
  rw [SortedMap.contains_insert, Bool.or_eq_true, decide_eq_true_eq, h k]
  simp only [List.mem_cons, exists_eq_or_imp]

section Spec

variable (decode : NodeStatement → Proof → Option SeedStatementAndWitness)

/-- **The walk with the set computes the walk's list**, and the set stays the list's. -/
theorem visitIn_spec : ∀ (d level : ℕ) (s : NodeStatement) (π : Proof)
    (st : List TreeNode × SortedMap (List ℕ) Unit), SeenRep st.1 st.2 →
    (visitIn decode level d s π st).1 = visit decode level d s π st.1 ∧
      SeenRep (visitIn decode level d s π st).1 (visitIn decode level d s π st).2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro level s π st hst
  rw [visitIn, visit, holds_eq_contains hst]
  split
  · exact ⟨rfl, hst⟩
  · have hfold : ∀ (d' : ℕ), d' < d → ∀ (cs : List Child)
        (t : List TreeNode × SortedMap (List ℕ) Unit), SeenRep t.1 t.2 →
        (cs.foldl (fun t c ↦ visitIn decode (level + 1) d' c.statement c.proof t) t).1 =
            cs.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t.1 ∧
          SeenRep (cs.foldl (fun t c ↦ visitIn decode (level + 1) d' c.statement c.proof t) t).1
            (cs.foldl (fun t c ↦ visitIn decode (level + 1) d' c.statement c.proof t) t).2 := by
      intro d' hd' cs
      induction cs with
      | nil => intro t ht; exact ⟨rfl, ht⟩
      | cons c cs ihc =>
        intro t ht
        simp only [List.foldl_cons]
        obtain ⟨e1, r1⟩ := ih d' hd' (level + 1) c.statement c.proof t ht
        obtain ⟨e2, r2⟩ := ihc _ r1
        exact ⟨by rw [e2, e1], r2⟩
    cases d with
    | zero => exact ⟨rfl, seenRep_cons hst _⟩
    | succ d' =>
      dsimp only
      cases decode s π with
      | none => exact ⟨rfl, seenRep_cons hst _⟩
      | some w =>
        obtain ⟨e, r⟩ := hfold d' (by omega) w.witness.children st hst
        dsimp only
        exact ⟨by rw [e], seenRep_cons r ⟨level, s, π, some w⟩⟩

/-- **The walk from a decoded root with the set is the walk from a decoded root.** -/
theorem walkFromIn_eq (dec₀ : Option SeedStatementAndWitness) (depth : ℕ) (s : NodeStatement)
    (π : Proof) : walkFromIn decode dec₀ depth s π = walkFrom decode dec₀ depth s π := by
  unfold walkFromIn walkFrom
  cases depth with
  | zero => rfl
  | succ d' =>
    cases dec₀ with
    | none => rfl
    | some w =>
      dsimp only
      have hfold : ∀ (cs : List Child) (t : List TreeNode × SortedMap (List ℕ) Unit),
          SeenRep t.1 t.2 →
          (cs.foldl (fun t c ↦ visitIn decode 1 d' c.statement c.proof t) t).1 =
            cs.foldl (fun t c ↦ visit decode 1 d' c.statement c.proof t) t.1 := by
        intro cs
        induction cs with
        | nil => intro t _; rfl
        | cons c cs ihc =>
          intro t ht
          simp only [List.foldl_cons]
          obtain ⟨e1, r1⟩ := visitIn_spec decode d' 1 c.statement c.proof t ht
          rw [ihc _ r1, e1]
      rw [hfold w.witness.children ([], SortedMap.empty) seenRep_empty]

end Spec

/-! ## Compiled -/

cost_compile searchSeenC := @searchIn (List ℕ) Unit _
cost_compile mergeNewerSeenC := @mergeNewer (List ℕ) Unit _
cost_compile levelMergeSeenC := @Level.merge (List ℕ) Unit _ _ _
cost_compile carrySeenC := @carry (List ℕ) Unit _ _ _
cost_compile insertSeenC := @SortedMap.insert (List ℕ) Unit _ _ _
cost_compile getSeenC := @SortedMap.get? (List ℕ) Unit _
cost_compile encListC measure fun _ _ l ↦ l.length := @encList
cost_compile encKC := encK
cost_compile encEC := encE
cost_compile encDigestC := encDigest
cost_compile encXmssC := encXmss
cost_compile encSphincsC := encSphincs
cost_compile encStatementC := encStatement
cost_compile encOpeningC := encOpening
cost_compile encProofC := encProof
cost_compile nodeKeyC := nodeKey
cost_compile visitInC measure fun _ _ d _ _ _ ↦ d := visitIn
cost_compile walkFromInC := walkFromIn

end

end Recursion.ErasureTree

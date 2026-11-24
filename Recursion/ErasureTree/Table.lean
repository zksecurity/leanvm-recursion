/-
  Recursion.ErasureTree.Table

  The node table: the tree's walk that extracts each distinct node once.
-/

module

public import Recursion.ErasureTree.Keyed
public import RecursionStatement.Salted.Tree

/-!
# The node table

The tree's walk with a table of the nodes met so far (`visit`): a node is its level, statement and
proof. A node the table holds is not visited again, so its decoding is computed and its children
are visited once. A node is entered in the table after its children's subtrees, so the table holds
with every node the subtree below it.

* the equalities of statements and proofs (`statementEq`, `proofEq`) and the table's test
  (`holds`), as Boolean functions of their parts;
* **`distinctNodes_walk`**: the walk from the root lists the distinct nodes of the tree that
  `extractNodes` lists with the same decoding;
* `walkFrom decode dec₀ depth s π`: the walk from the root `(s, π)` with its decoding `dec₀` given;
  at the root's decoding it is the walk (`walkFrom_eq`).
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node
open Recursion.Salted

public section

/-! ## Equalities -/

/-- Equality of two lists, element by element under `f`. -/
@[expose] def listEqBy {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && listEqBy f as bs
  | _, _ => false

/-- Equality of two digests, word by word. -/
@[expose] def digestEq (a b : Digest) : Bool := decide (a.toList = b.toList)

/-- Equality of two leanXMSS claims. -/
@[expose] def xmssClaimEq (a b : LeanXmssClaim) : Bool :=
  a.1.root.toNat == b.1.root.toNat && a.1.parameter.toNat == b.1.parameter.toNat &&
    a.2.toNat == b.2.toNat

/-- Equality of two leanSPHINCS claims. -/
@[expose] def sphincsClaimEq (a b : LeanSphincsClaim) : Bool :=
  a.1.publicSeed.toNat == b.1.publicSeed.toNat && a.1.root.toNat == b.1.root.toNat &&
    a.2.toNat == b.2.toNat

/-- **Equality of two statements**, part by part. -/
@[expose] def statementEq (a b : NodeStatement) : Bool :=
  listEqBy xmssClaimEq a.claims.xmss b.claims.xmss &&
    listEqBy sphincsClaimEq a.claims.sphincs b.claims.sphincs &&
    digestEq a.claims.daDigest b.claims.daDigest &&
    decide (a.deferredClaim.bytecodePoint = b.deferredClaim.bytecodePoint) &&
    decide (a.deferredClaim.bytecodeValue = b.deferredClaim.bytecodeValue)

/-- Equality of two openings. -/
@[expose] def openingEq (a b : Opening) : Bool :=
  a.leafIndex == b.leafIndex && decide (a.leaf = b.leaf) && listEqBy digestEq a.path b.path

/-- **Equality of two proofs**, part by part. -/
@[expose] def proofEq (a b : Proof) : Bool :=
  decide (a.stream = b.stream) && listEqBy (listEqBy openingEq) a.openings b.openings

theorem listEqBy_iff {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true ↔ a = b) :
    ∀ l m : List α, listEqBy f l m = true ↔ l = m
  | [], [] => by simp [listEqBy]
  | [], _ :: _ => by simp [listEqBy]
  | _ :: _, [] => by simp [listEqBy]
  | a :: as, b :: bs => by
    simp only [listEqBy, Bool.and_eq_true, hf, listEqBy_iff hf as bs, List.cons.injEq]

theorem digestEq_iff (a b : Digest) : digestEq a b = true ↔ a = b := by
  simp only [digestEq, decide_eq_true_eq]
  exact ⟨fun h ↦ Vector.toList_inj.1 h, fun h ↦ h ▸ rfl⟩

theorem bitVec_toNat_beq {w : ℕ} (a b : BitVec w) : (a.toNat == b.toNat) = true ↔ a = b := by
  rw [beq_iff_eq]; exact BitVec.toNat_inj

theorem xmssClaimEq_iff (a b : LeanXmssClaim) : xmssClaimEq a b = true ↔ a = b := by
  obtain ⟨⟨r, p⟩, m⟩ := a
  obtain ⟨⟨r', p'⟩, m'⟩ := b
  simp only [xmssClaimEq, Bool.and_eq_true, bitVec_toNat_beq, Prod.mk.injEq,
    HashSig.PublicKey.mk.injEq, and_assoc]

theorem sphincsClaimEq_iff (a b : LeanSphincsClaim) : sphincsClaimEq a b = true ↔ a = b := by
  obtain ⟨⟨r, p⟩, m⟩ := a
  obtain ⟨⟨r', p'⟩, m'⟩ := b
  simp only [sphincsClaimEq, Bool.and_eq_true, bitVec_toNat_beq, Prod.mk.injEq,
    Sphincs.PublicKey.mk.injEq, and_assoc]

theorem statementEq_iff (a b : NodeStatement) : statementEq a b = true ↔ a = b := by
  obtain ⟨⟨x, s, d⟩, ⟨pt, v⟩⟩ := a
  obtain ⟨⟨x', s', d'⟩, ⟨pt', v'⟩⟩ := b
  simp only [statementEq, Bool.and_eq_true, listEqBy_iff xmssClaimEq_iff,
    listEqBy_iff sphincsClaimEq_iff, digestEq_iff, decide_eq_true_eq, NodeStatement.mk.injEq,
    NodeClaims.mk.injEq, BytecodeClaim.mk.injEq, and_assoc]

theorem openingEq_iff (a b : Opening) : openingEq a b = true ↔ a = b := by
  obtain ⟨i, l, p⟩ := a
  obtain ⟨i', l', p'⟩ := b
  simp only [openingEq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, listEqBy_iff digestEq_iff,
    Opening.mk.injEq, and_assoc]

theorem proofEq_iff (a b : Proof) : proofEq a b = true ↔ a = b := by
  obtain ⟨s, o⟩ := a
  obtain ⟨s', o'⟩ := b
  simp only [proofEq, Bool.and_eq_true, decide_eq_true_eq, listEqBy_iff (listEqBy_iff openingEq_iff),
    Proof.mk.injEq]

/-! ## The table and the walk -/

/-- **Whether the table holds the node** at `level` with the statement `s` and the proof `π`. -/
@[expose] def holds (level : ℕ) (s : NodeStatement) (π : Proof) : List TreeNode → Bool
  | [] => false
  | n :: t => (n.level == level && statementEq n.statement s && proofEq n.proof π) || holds level s π t

/-- **The walk from the node `(s, π)` at `level`**, `d` levels down, its decoding given by
`decode`, in front of the table `table`: nothing if the table holds the node; otherwise its
children's walks, each in front of the table the walk before left, then the node with its decoding.
-/
@[expose] def visit (decode : NodeStatement → Proof → Option SeedStatementAndWitness) :
    ℕ → ℕ → NodeStatement → Proof → List TreeNode → List TreeNode
  | level, d, s, π, table =>
    if holds level s π table then table
    else
      let dec := decode s π
      let rest := match d with
        | 0 => table
        | d' + 1 => match dec with
          | some w => w.witness.children.foldl
              (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) table
          | none => table
      ⟨level, s, π, dec⟩ :: rest
termination_by _ d => d

/-- **The tree's distinct nodes**, by the walk from the root `(s, π)`, `depth` levels down. -/
@[expose] def walk (decode : NodeStatement → Proof → Option SeedStatementAndWitness) (depth : ℕ)
    (s : NodeStatement) (π : Proof) : List TreeNode :=
  visit decode 0 depth s π []

/-! ## The walk lists the distinct nodes -/

section Walk

variable (decode : NodeStatement → Proof → Option SeedStatementAndWitness)

theorem holds_iff (level : ℕ) (s : NodeStatement) (π : Proof) :
    ∀ table : List TreeNode, holds level s π table = true ↔
      ∃ n ∈ table, n.level = level ∧ n.statement = s ∧ n.proof = π
  | [] => by simp [holds]
  | n :: t => by
    simp only [holds, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, statementEq_iff, proofEq_iff,
      holds_iff level s π t, List.mem_cons, exists_eq_or_imp, and_assoc]

theorem mem_extractNodes_zero {level : ℕ} {s : NodeStatement} {π : Proof} {m : TreeNode} :
    m ∈ extractNodes decode level 0 s π ↔ m = ⟨level, s, π, decode s π⟩ := by
  simp [extractNodes]

theorem mem_extractNodes_succ {level d : ℕ} {s : NodeStatement} {π : Proof} {m : TreeNode} :
    m ∈ extractNodes decode level (d + 1) s π ↔ m = ⟨level, s, π, decode s π⟩ ∨
      ∃ w, decode s π = some w ∧ ∃ c ∈ w.witness.children,
        m ∈ extractNodes decode (level + 1) d c.statement c.proof := by
  rw [extractNodes, List.mem_cons]
  cases decode s π with
  | none => simp
  | some w => simp [List.mem_flatMap]

/-- Every node below `(s, π)` at `level` is at `level` or below, at its decoding. -/
theorem extractNodes_props : ∀ (level d : ℕ) (s : NodeStatement) (π : Proof),
    ∀ m ∈ extractNodes decode level d s π, level ≤ m.level ∧ m.level ≤ level + d ∧
      m.decoding = decode m.statement m.proof
  | level, 0, s, π, m, hm => by
    rw [mem_extractNodes_zero] at hm; subst hm; simp
  | level, d + 1, s, π, m, hm => by
    rcases (mem_extractNodes_succ decode).1 hm with rfl | ⟨w, -, c, -, hc⟩
    · simp
    · have := extractNodes_props (level + 1) d c.statement c.proof m hc
      refine ⟨by omega, by omega, this.2.2⟩

/-- A node of the tree below `(s, π)` that has the node's level is the node. -/
theorem extractNodes_level_eq {level d : ℕ} {s : NodeStatement} {π : Proof} {m : TreeNode}
    (hm : m ∈ extractNodes decode level d s π) (hl : m.level = level) :
    m = ⟨level, s, π, decode s π⟩ := by
  cases d with
  | zero => exact (mem_extractNodes_zero decode).1 hm
  | succ d =>
    rcases (mem_extractNodes_succ decode).1 hm with h | ⟨w, -, c, -, hc⟩
    · exact h
    · have := extractNodes_props decode (level + 1) d c.statement c.proof m hc
      omega

/-- **A closed table** for depth `D`: each of its nodes has its decoding, a level at most `D`, and
the table holds the subtree below it. -/
def Closed (D : ℕ) (table : List TreeNode) : Prop :=
  ∀ n ∈ table, n.decoding = decode n.statement n.proof ∧ n.level ≤ D ∧
    ∀ m ∈ extractNodes decode n.level (D - n.level) n.statement n.proof, m ∈ table

theorem closed_nil (D : ℕ) : Closed decode D [] := by simp [Closed]

theorem Closed.mono_subtree {D : ℕ} {table table' : List TreeNode} (h : Closed decode D table)
    (hsub : ∀ m ∈ table, m ∈ table') {n : TreeNode} (hn : n ∈ table) :
    ∀ m ∈ extractNodes decode n.level (D - n.level) n.statement n.proof, m ∈ table' :=
  fun m hm ↦ hsub m ((h n hn).2.2 m hm)

/-- The members of the table with the root put in front of what the children's walks leave. -/
theorem cons_spec {D level d : ℕ} {s : NodeStatement} {π : Proof} {table : List TreeNode}
    (hD : level + d = D)
    (hnot : ∀ n ∈ table, ¬ (n.level = level ∧ n.statement = s ∧ n.proof = π))
    (rest : List TreeNode) (hcr : Closed decode D rest)
    (hmem : ∀ m, m ∈ rest ↔ m ∈ table ∨ (m ∈ extractNodes decode level d s π ∧
      m ≠ ⟨level, s, π, decode s π⟩)) (hnd : table.Nodup → rest.Nodup) :
    Closed decode D (⟨level, s, π, decode s π⟩ :: rest) ∧
      (∀ m, m ∈ (⟨level, s, π, decode s π⟩ :: rest : List TreeNode) ↔
        m ∈ table ∨ m ∈ extractNodes decode level d s π) ∧
      (table.Nodup → (⟨level, s, π, decode s π⟩ :: rest).Nodup) := by
  have hroot : (⟨level, s, π, decode s π⟩ : TreeNode) ∈ extractNodes decode level d s π := by
    cases d with
    | zero => exact (mem_extractNodes_zero decode).2 rfl
    | succ d => exact (mem_extractNodes_succ decode).2 (Or.inl rfl)
  have hall : ∀ m, m ∈ (⟨level, s, π, decode s π⟩ :: rest : List TreeNode) ↔
      m ∈ table ∨ m ∈ extractNodes decode level d s π := by
    intro m
    rw [List.mem_cons, hmem]
    constructor
    · rintro (rfl | h | ⟨h, -⟩)
      · exact Or.inr hroot
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · by_cases he : m = ⟨level, s, π, decode s π⟩
        · exact Or.inl he
        · exact Or.inr (Or.inr ⟨h, he⟩)
  refine ⟨?_, hall, fun hn ↦ List.nodup_cons.2 ⟨fun hm ↦ ?_, hnd hn⟩⟩
  · intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · refine ⟨rfl, by simp only; omega, fun m hm ↦ ?_⟩
      simp only at hm
      exact (hall m).2 (Or.inr (by rwa [show D - level = d by omega] at hm))
    · exact ⟨(hcr n hn).1, (hcr n hn).2.1, fun m hm ↦ List.mem_cons_of_mem _ ((hcr n hn).2.2 m hm)⟩
  · rcases (hmem _).1 hm with h | ⟨-, h⟩
    · exact hnot _ h ⟨rfl, rfl, rfl⟩
    · exact h rfl

/-- **What a walk does to a closed table**: at `level + d = D` the table stays closed, its members
become the table's and the subtree's, and without a node twice it stays so. -/
theorem visit_spec (D : ℕ) : ∀ (d level : ℕ) (s : NodeStatement) (π : Proof)
    (table : List TreeNode), level + d = D → Closed decode D table →
    Closed decode D (visit decode level d s π table) ∧
      (∀ m, m ∈ visit decode level d s π table ↔
        m ∈ table ∨ m ∈ extractNodes decode level d s π) ∧
      (table.Nodup → (visit decode level d s π table).Nodup) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro level s π table hD hc
  rw [visit]
  split
  · next hh =>
    obtain ⟨n, hn, hl, hs, hp⟩ := (holds_iff level s π table).1 hh
    have hdec := (hc n hn).1
    have hnode : n = ⟨level, s, π, decode s π⟩ := by
      obtain ⟨nl, ns, np, nd⟩ := n
      simp only at hl hs hp hdec
      subst hl hs hp hdec
      rfl
    refine ⟨hc, fun m ↦ ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun hm ↦ ?_⟩, id⟩
    have := (hc n hn).2.2
    rw [hnode] at this
    simp only at this
    exact this m (by rwa [show D - level = d by omega])
  · next hh =>
    have hnot : ∀ n ∈ table, ¬ (n.level = level ∧ n.statement = s ∧ n.proof = π) :=
      fun n hn h ↦ hh ((holds_iff level s π table).2 ⟨n, hn, h⟩)
    cases d with
    | zero =>
      exact cons_spec decode hD hnot table hc (fun m ↦ ⟨Or.inl, fun h ↦ h.elim id
        fun ⟨hm, hne⟩ ↦ (hne ((mem_extractNodes_zero decode).1 hm)).elim⟩) id
    | succ d' =>
      dsimp only
      cases hdec : decode s π with
      | none =>
        have key := cons_spec decode hD hnot table hc
          (fun m ↦ ⟨Or.inl, fun h ↦ h.elim id fun ⟨hm, hne⟩ ↦ by
            rcases (mem_extractNodes_succ decode).1 hm with h | ⟨w, hw, -⟩
            · exact (hne h).elim
            · rw [hdec] at hw; cases hw⟩) id
        rw [hdec] at key
        exact key
      | some w =>
        have hfold : ∀ (cs : List Child) (t : List TreeNode), Closed decode D t →
            Closed decode D (cs.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t)
              t) ∧
            (∀ m, m ∈ cs.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t ↔
              m ∈ t ∨ ∃ c ∈ cs, m ∈ extractNodes decode (level + 1) d' c.statement c.proof) ∧
            (t.Nodup →
              (cs.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t).Nodup) := by
          intro cs
          induction cs with
          | nil => intro t ht; simp [ht]
          | cons c cs ihc =>
            intro t ht
            rw [List.foldl_cons]
            have h1 := ih d' (by omega) (level + 1) c.statement c.proof t (by omega) ht
            have h2 := ihc _ h1.1
            refine ⟨h2.1, fun m ↦ ?_, fun hn ↦ h2.2.2 (h1.2.2 hn)⟩
            rw [h2.2.1, h1.2.1]
            simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
        have hmemc : ∀ m, (m ∈ table ∨ ∃ c ∈ w.witness.children,
            m ∈ extractNodes decode (level + 1) d' c.statement c.proof) ↔
            m ∈ table ∨ (m ∈ extractNodes decode level (d' + 1) s π ∧
              m ≠ ⟨level, s, π, decode s π⟩) := by
          intro m
          constructor
          · rintro (h | ⟨c, hc', hm⟩)
            · exact Or.inl h
            · refine Or.inr ⟨(mem_extractNodes_succ decode).2 (Or.inr ⟨w, hdec, c, hc', hm⟩), ?_⟩
              rintro rfl
              have := extractNodes_props decode (level + 1) d' c.statement c.proof _ hm
              simp only at this
              omega
          · rintro (h | ⟨hm, hne⟩)
            · exact Or.inl h
            · rcases (mem_extractNodes_succ decode).1 hm with h | ⟨w', hw', c, hc', hm'⟩
              · exact (hne h).elim
              · rw [hdec] at hw'
                cases hw'
                exact Or.inr ⟨c, hc', hm'⟩
        obtain ⟨f1, f2, f3⟩ := hfold w.witness.children table hc
        have key := cons_spec decode hD hnot _ f1 (fun m ↦ by
          rw [f2]
          exact hmemc m) f3
        rw [hdec] at key
        exact key

/-- **The walk lists the tree's distinct nodes**: every node of the tree from the root `(s, π)`,
`depth` levels down, once. -/
theorem distinctNodes_walk (depth : ℕ) (s : NodeStatement) (π : Proof) :
    DistinctNodes (extractNodes decode 0 depth s π) (walk decode depth s π) := by
  obtain ⟨-, hmem, hnd⟩ := visit_spec decode depth depth 0 s π [] (by omega) (closed_nil decode depth)
  exact ⟨hnd List.nodup_nil, fun m ↦ by rw [walk, hmem]; simp⟩

end Walk

/-- **The walk from a decoded root** `(s, π)`, its decoding `dec₀`, `depth` levels down: the
children's walks from level `1`, each in front of the table the walk before left, then the root
with its decoding. -/
@[expose] def walkFrom (decode : NodeStatement → Proof → Option SeedStatementAndWitness)
    (dec₀ : Option SeedStatementAndWitness) (depth : ℕ) (s : NodeStatement) (π : Proof) :
    List TreeNode :=
  let rest := match depth with
    | 0 => []
    | d' + 1 => match dec₀ with
      | some w => w.witness.children.foldl
          (fun t c ↦ visit decode 1 d' c.statement c.proof t) []
      | none => []
  ⟨0, s, π, dec₀⟩ :: rest

/-- **At the root's decoding, the walk from the decoded root is the walk.** -/
theorem walkFrom_eq (decode : NodeStatement → Proof → Option SeedStatementAndWitness) (depth : ℕ)
    (s : NodeStatement) (π : Proof) :
    walkFrom decode (decode s π) depth s π = walk decode depth s π := by
  rw [walk, visit]
  rfl

end

end Recursion.ErasureTree

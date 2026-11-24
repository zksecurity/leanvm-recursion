/-
  Recursion.ErasureTree.WalkCost

  The price of the walk with the node table.
-/

module

public import Recursion.ErasureTree.EncodingSize

/-!
# The price of the walk

A node enters the table after its children's subtrees, so while the walk is below a node the table
holds no node on the path to it, the root among them, and every entry is a node below the root.
Let the nodes the walk meets below the root (`S level d s π`) have a level and a remaining depth of
at most `Ld` limbs and a decoding within `Dc`, and, decoded with a depth to go, at most `16`
children, each a node it meets, of a statement and proof of size at most `K` together. Let the
walk's table end with at most `N` entries. A visit costs at most `H = visitPrice N K Ld` (the
table's test and the bookkeeping), and a visit that enters a node pays its decoding and `16`
visits of its children. So (**`visitC_cost`**) a walk below the root that enters `m` nodes costs at
most `H + (16·H + Dc)·m`; from the root and the empty table, the root's decoding within `Dr`, at
most `Dr + 17·H + (16·H + Dc)·N` (**`walkC_cost`**).
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node Recursion.ErasureCost

public section

variable (decode : NodeStatement → Proof → Option SeedStatementAndWitness)

/-- **A walk keeps the table it starts from**, as a suffix. -/
theorem visit_suffix : ∀ (d level : ℕ) (s : NodeStatement) (π : Proof) (t : List TreeNode),
    t <:+ visit decode level d s π t := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro level s π t
  rw [visit]
  split
  · exact List.suffix_refl t
  · refine List.IsSuffix.trans ?_ (List.suffix_cons _ _)
    cases d with
    | zero => exact List.suffix_refl t
    | succ d' =>
      dsimp only
      cases decode s π with
      | none => exact List.suffix_refl t
      | some w =>
        dsimp only
        have : ∀ (cs : List Child) (t₀ : List TreeNode), t₀ <:+
            cs.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t₀ := by
          intro cs
          induction cs with
          | nil => intro t₀; exact List.suffix_refl t₀
          | cons c cs ihc =>
            intro t₀
            rw [List.foldl_cons]
            exact (ih d' (by omega) (level + 1) c.statement c.proof t₀).trans (ihc _)
        exact this _ t

theorem foldl_suffix (level d' : ℕ) : ∀ (cs : List Child) (t₀ : List TreeNode), t₀ <:+
    cs.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t₀
  | [], t₀ => List.suffix_refl t₀
  | c :: cs, t₀ => by
    rw [List.foldl_cons]
    exact (visit_suffix decode d' (level + 1) c.statement c.proof t₀).trans
      (foldl_suffix level d' cs _)

variable (P : MachineProgram) (decVal : MachineValue)
  (hdec : ∀ a b, RunsApp P decVal [encodeValue a, encodeValue b] (encodeValue (decode a b)))

/-- The entries of a table: statement and proof of size at most `K` together, a level of at most
`Ld` limbs. -/
@[expose] def GoodEntries (K Ld : ℕ) (t : List TreeNode) : Prop :=
  ∀ n ∈ t, sz n.statement + sz n.proof ≤ K ∧ limbCount n.level ≤ Ld

/-- **The nodes the walk meets below the root**: a level and a remaining depth of at most `Ld`
limbs, a decoding within `Dc`, and decoded with a depth to go, at most `16` children, each a node
it meets, of a statement and proof of size at most `K` together. -/
@[expose] def WalkNodes (K Ld Dc : ℕ) (S : ℕ → ℕ → NodeStatement → Proof → Prop) : Prop :=
  ∀ l d s π, S l d s π → limbCount l ≤ Ld ∧ limbCount d ≤ Ld ∧
    appCost P decVal [encodeValue s, encodeValue π] ≤ Dc ∧
    ∀ d' w, d = d' + 1 → decode s π = some w → w.witness.children.length ≤ 16 ∧
      ∀ c ∈ w.witness.children, S (l + 1) d' c.statement c.proof ∧
        sz c.statement + sz c.proof ≤ K

include hdec in
/-- **The children's walks**: each child's visit within `H` and `16·H + Dc` per node it enters,
from a table of good entries ending with at most `N`: within `H + Ld + 24` a child and
`16·H + Dc` per node entered. -/
theorem foldC_cost (hP : Includes P visitC.costDeps) (N K Ld Dc H level d' : ℕ)
    (hl : limbCount level ≤ Ld) (hl1 : limbCount (level + 1) ≤ Ld) :
    ∀ (cs : List Child), (∀ c ∈ cs, ∀ t : List TreeNode, GoodEntries K Ld t →
      (visit decode (level + 1) d' c.statement c.proof t).length ≤ N →
      machineCost P visitC.costIdx [decVal, encodeValue (level + 1), encodeValue d',
          encodeValue c.statement, encodeValue c.proof, encodeValue t] + (16 * H + Dc) * t.length ≤
        H + (16 * H + Dc) * (visit decode (level + 1) d' c.statement c.proof t).length ∧
      GoodEntries K Ld (visit decode (level + 1) d' c.statement c.proof t)) →
      ∀ t₀ : List TreeNode, GoodEntries K Ld t₀ →
      (cs.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t₀).length ≤ N →
      machineCost P Library.listFoldl.costIdx
          [.closure visitC.lam0.costIdx [encodeValue d', decVal, encodeValue level],
            encodeValue t₀, encodeValue cs] + (16 * H + Dc) * t₀.length ≤
        cs.length * (H + Ld + 24) + 3 +
          (16 * H + Dc) * (cs.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t)
            t₀).length ∧
      GoodEntries K Ld
        (cs.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t₀) := by
  intro cs
  induction cs with
  | nil =>
    intro _ t₀ h0 _
    rw [Library.listFoldl.costEq_nil P (by includes) _ _
      (fun a b ↦ RunsApp.of_spec (visitC.lam0.costSpec P (by includes) d' decode decVal hdec
        level a b))]
    simp only [List.length_nil, List.foldl_nil]
    exact ⟨by omega, h0⟩
  | cons c cs ihc =>
    intro hvisit t₀ h0 hlen
    rw [Library.listFoldl.costEq_cons P (by includes) _ _
      (fun a b ↦ RunsApp.of_spec (visitC.lam0.costSpec P (by includes) d' decode decVal hdec
        level a b))]
    rw [List.foldl_cons] at hlen ⊢
    have hlen1 : (visit decode (level + 1) d' c.statement c.proof t₀).length ≤ N :=
      (foldl_suffix decode level d' cs _).length_le.trans hlen
    obtain ⟨v1, v2⟩ := hvisit c (by simp) t₀ h0 hlen1
    obtain ⟨f1, f2⟩ := ihc (fun c' hc' ↦ hvisit c' (by simp [hc'])) _ v2 hlen
    simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil] at f1 ⊢
    rw [visitC.lam0.costEq P (by includes) d' decode decVal hdec]
    have hm : max (limbCount (level + 1)) (limbCount level) ≤ Ld := max_le hl1 hl
    have key : (cs.length + 1) * (H + Ld + 24) = cs.length * (H + Ld + 24) + (H + Ld + 24) := by
      ring
    rw [key]
    exact ⟨by linarith, f2⟩

include hdec in
/-- **A visit's price, amortized**: a visit of a node the walk meets below the root, of a
statement and proof of size at most `K`, from a table of good entries, ending with at most `N`
entries, costs at most `H = visitPrice N K Ld` and `16·H + Dc` per node it enters; the entries
stay good. -/
theorem visitC_cost (hP : Includes P visitC.costDeps) (N K Ld Dc : ℕ)
    (S : ℕ → ℕ → NodeStatement → Proof → Prop) (hS : WalkNodes decode P decVal K Ld Dc S) :
    ∀ (d level : ℕ) (s : NodeStatement) (π : Proof) (t : List TreeNode), S level d s π →
      sz s + sz π ≤ K → GoodEntries K Ld t → (visit decode level d s π t).length ≤ N →
      machineCost P visitC.costIdx [decVal, encodeValue level, encodeValue d, encodeValue s,
          encodeValue π, encodeValue t] + (16 * visitPrice N K Ld + Dc) * t.length ≤
        visitPrice N K Ld + (16 * visitPrice N K Ld + Dc) * (visit decode level d s π t).length ∧
      GoodEntries K Ld (visit decode level d s π t) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro level s π t hSn hK ht hN
  obtain ⟨hl, hd, hDc, hch⟩ := hS level d s π hSn
  have htN : t.length ≤ N := ((visit_suffix decode d level s π t).length_le).trans hN
  have hH := holdsC_cost P (by includes) level s π K Ld hK hl t ht
  have hHN : t.length * (2000 * K + Ld + 30) ≤ N * (2000 * K + Ld + 30) :=
    Nat.mul_le_mul_right _ htN
  have hgood_cons : ∀ (dd : Option SeedStatementAndWitness) (rest : List TreeNode),
      GoodEntries K Ld rest → GoodEntries K Ld (⟨level, s, π, dd⟩ :: rest) := by
    intro dd rest hr n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact ⟨hK, hl⟩
    · exact hr n hn
  have hHd : visitPrice N K Ld = N * (2000 * K + Ld + 30) + 18 * Ld + 460 := rfl
  rw [visitC.costEq P hP decode decVal hdec]
  rw [visit] at hN ⊢
  split
  · next hh => refine ⟨by nlinarith, ht⟩
  · next hh =>
    cases d with
    | zero =>
      simp only [hh, List.length_cons, Nat.rec_zero] at hN ⊢
      refine ⟨?_, hgood_cons _ t ht⟩
      nlinarith
    | succ d' =>
      dsimp only at hN ⊢
      rcases hw : decode s π with _ | w
      · simp only [hh, List.length_cons] at hN ⊢
        refine ⟨?_, hgood_cons _ t ht⟩
        nlinarith
      · obtain ⟨h16, hcS⟩ := hch d' w rfl hw
        simp only [hh] at hN
        have e : visitC.lam0.costIdx = 1178 := rfl
        -- the children's walks, empty or each a node the walk meets
        have hfold : machineCost P Library.listFoldl.costIdx
              [.closure visitC.lam0.costIdx [encodeValue d', decVal, encodeValue level],
                encodeValue t, encodeValue w.witness.children] +
              (16 * visitPrice N K Ld + Dc) * t.length ≤
            w.witness.children.length * (visitPrice N K Ld + Ld + 24) + 3 +
              (16 * visitPrice N K Ld + Dc) *
                (w.witness.children.foldl
                  (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t).length ∧
            GoodEntries K Ld (w.witness.children.foldl
              (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t) := by
          have hlen : (w.witness.children.foldl
              (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t).length ≤ N := by
            simp only [Bool.false_eq_true, ↓reduceIte, hw, List.length_cons] at hN; omega
          rcases hcs : w.witness.children with _ | ⟨c₀, cs₀⟩
          · rw [Library.listFoldl.costEq_nil P (by includes) _ _
              (fun a b ↦ RunsApp.of_spec (visitC.lam0.costSpec P (by includes) d' decode decVal
                hdec level a b))]
            simp only [List.length_nil, List.foldl_nil]
            exact ⟨by omega, ht⟩
          · rw [hcs] at hlen hcS
            have hl1 := (hS (level + 1) d' _ _ (hcS c₀ (by simp)).1).1
            exact foldC_cost decode P decVal hdec hP N K Ld Dc (visitPrice N K Ld) level d' hl hl1
              (c₀ :: cs₀) (fun c hc t' ht' hn' ↦ ih d' (by omega) (level + 1) c.statement c.proof t'
                (hcS c hc).1 (hcS c hc).2 ht' hn') t ht hlen
        obtain ⟨f1, f2⟩ := hfold
        rw [e] at f1
        simp only [List.length_cons]
        refine ⟨?_, hgood_cons _ _ f2⟩
        have h16' : w.witness.children.length * (visitPrice N K Ld + Ld + 24) ≤
            16 * (visitPrice N K Ld + Ld + 24) := Nat.mul_le_mul_right _ h16
        generalize (List.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t
          w.witness.children).length = R at f1 ⊢
        have key : (16 * visitPrice N K Ld + Dc) * (R + 1) =
            (16 * visitPrice N K Ld + Dc) * R + (16 * visitPrice N K Ld + Dc) := by ring
        rw [key]
        linarith

include hdec in
/-- **The walk's price**: from the root and the empty table, the root's decoding within `Dr` and
its level and depth of at most `Ld` limbs, decoded with a depth to go at most `16` children, each a
node the walk meets of a statement and proof of size at most `K`, a walk ending with at most `N`
entries costs at most `Dr + 17·H + (16·H + Dc)·N`, and `48`. -/
theorem walkC_cost (hP : Includes P walkC.costDeps) (N K Ld Dc Dr : ℕ)
    (S : ℕ → ℕ → NodeStatement → Proof → Prop) (hS : WalkNodes decode P decVal K Ld Dc S)
    (depth : ℕ) (s : NodeStatement) (π : Proof)
    (hdr : appCost P decVal [encodeValue s, encodeValue π] ≤ Dr) (hld : limbCount depth ≤ Ld)
    (hl0 : limbCount 1 ≤ Ld)
    (hroot : ∀ d' w, depth = d' + 1 → decode s π = some w → w.witness.children.length ≤ 16 ∧
      ∀ c ∈ w.witness.children, S 1 d' c.statement c.proof ∧ sz c.statement + sz c.proof ≤ K)
    (hN : (walk decode depth s π).length ≤ N) :
    machineCost P walkC.costIdx [decVal, encodeValue depth, encodeValue s, encodeValue π] ≤
      Dr + 17 * visitPrice N K Ld + (16 * visitPrice N K Ld + Dc) * N + 48 := by
  rw [walkC.costEq P hP decode decVal hdec, visitC.costEq P (by includes) decode decVal hdec]
  rw [walk, visit] at hN
  have hH := holdsC.costEq_nil P (by includes) 0 s π
  have hheld : holds 0 s π [] = false := rfl
  simp only [hheld, Bool.false_eq_true, ↓reduceIte] at hN ⊢
  have hHd : visitPrice N K Ld = N * (2000 * K + Ld + 30) + 18 * Ld + 460 := rfl
  have hl0' : limbCount 0 ≤ Ld := by simp [limbs_zero] at hl0 ⊢; exact hl0
  cases depth with
  | zero => simp only [Nat.rec_zero]; nlinarith
  | succ d' =>
    dsimp only at hN ⊢
    rcases hw : decode s π with _ | w
    · nlinarith
    · obtain ⟨h16, hcS⟩ := hroot d' w rfl hw
      have e : visitC.lam0.costIdx = 1178 := rfl
      have hlen : (w.witness.children.foldl
          (fun t c ↦ visit decode (0 + 1) d' c.statement c.proof t) []).length ≤ N := by
        simp only [hw, List.length_cons] at hN; omega
      have hf := foldC_cost decode P decVal hdec (by includes) N K Ld Dc (visitPrice N K Ld) 0 d'
        hl0' hl0 w.witness.children (fun c hc t' ht' hn' ↦
          visitC_cost decode P decVal hdec (by includes) N K Ld Dc S hS d' (0 + 1) c.statement
            c.proof t' (hcS c hc).1 (hcS c hc).2 ht' hn') [] (fun _ h ↦ by simp at h) hlen
      obtain ⟨f1, -⟩ := hf
      rw [e] at f1
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at f1
      have h16' : w.witness.children.length * (visitPrice N K Ld + Ld + 24) ≤
          16 * (visitPrice N K Ld + Ld + 24) := Nat.mul_le_mul_right _ h16
      have hR : (16 * visitPrice N K Ld + Dc) * (List.foldl
          (fun t c ↦ visit decode (0 + 1) d' c.statement c.proof t) [] w.witness.children).length ≤
          (16 * visitPrice N K Ld + Dc) * N := Nat.mul_le_mul_left _ hlen
      have hld' : limbCount (d' + 1) ≤ Ld := hld
      nlinarith

include hdec in
/-- **The root's children's walks** in the walk from a decoded root: each child's visit within `H`
and `16·H + Dc` per node it enters, from a table of good entries ending with at most `N`: within
`H + 24` a child and `16·H + Dc` per node entered. -/
theorem foldFromC_cost (hP : Includes P walkFromC.costDeps) (N K Ld Dc H d' : ℕ) :
    ∀ (cs : List Child), (∀ c ∈ cs, ∀ t : List TreeNode, GoodEntries K Ld t →
      (visit decode 1 d' c.statement c.proof t).length ≤ N →
      machineCost P visitC.costIdx [decVal, encodeValue 1, encodeValue d',
          encodeValue c.statement, encodeValue c.proof, encodeValue t] + (16 * H + Dc) * t.length ≤
        H + (16 * H + Dc) * (visit decode 1 d' c.statement c.proof t).length ∧
      GoodEntries K Ld (visit decode 1 d' c.statement c.proof t)) →
      ∀ t₀ : List TreeNode, GoodEntries K Ld t₀ →
      (cs.foldl (fun t c ↦ visit decode 1 d' c.statement c.proof t) t₀).length ≤ N →
      machineCost P Library.listFoldl.costIdx
          [.closure walkFromC.lam0.costIdx [encodeValue d', decVal], encodeValue t₀, encodeValue cs] +
          (16 * H + Dc) * t₀.length ≤
        cs.length * (H + 24) + 3 +
          (16 * H + Dc) * (cs.foldl (fun t c ↦ visit decode 1 d' c.statement c.proof t) t₀).length ∧
      GoodEntries K Ld (cs.foldl (fun t c ↦ visit decode 1 d' c.statement c.proof t) t₀) := by
  intro cs
  induction cs with
  | nil =>
    intro _ t₀ h0 _
    rw [Library.listFoldl.costEq_nil P (by includes) _ _
      (fun a b ↦ RunsApp.of_spec (walkFromC.lam0.costSpec P (by includes) d' decode decVal hdec
        a b))]
    simp only [List.length_nil, List.foldl_nil]
    exact ⟨by omega, h0⟩
  | cons c cs ihc =>
    intro hvisit t₀ h0 hlen
    rw [Library.listFoldl.costEq_cons P (by includes) _ _
      (fun a b ↦ RunsApp.of_spec (walkFromC.lam0.costSpec P (by includes) d' decode decVal hdec
        a b))]
    rw [List.foldl_cons] at hlen ⊢
    have hlen1 : (visit decode 1 d' c.statement c.proof t₀).length ≤ N :=
      (foldl_suffix decode 0 d' cs _).length_le.trans hlen
    obtain ⟨v1, v2⟩ := hvisit c (by simp) t₀ h0 hlen1
    obtain ⟨f1, f2⟩ := ihc (fun c' hc' ↦ hvisit c' (by simp [hc'])) _ v2 hlen
    simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil] at f1 ⊢
    rw [walkFromC.lam0.costEq P (by includes) d' decode decVal hdec]
    have key : (cs.length + 1) * (H + 24) = cs.length * (H + 24) + (H + 24) := by ring
    rw [key]
    exact ⟨by linarith, f2⟩

include hdec in
/-- **The walk from a decoded root**: its root's decoding given, its level and depth of at most
`Ld` limbs, decoded with a depth to go at most `16` children, each a node the walk meets of a
statement and proof of size at most `K`, a walk ending with at most `N` entries costs at most
`17·H + (16·H + Dc)·N` and `48`. -/
theorem walkFromC_cost (hP : Includes P walkFromC.costDeps) (N K Ld Dc : ℕ)
    (S : ℕ → ℕ → NodeStatement → Proof → Prop) (hS : WalkNodes decode P decVal K Ld Dc S)
    (dec₀ : Option SeedStatementAndWitness) (depth : ℕ) (s : NodeStatement) (π : Proof)
    (hld : limbCount depth ≤ Ld)
    (hroot : ∀ d' w, depth = d' + 1 → dec₀ = some w → w.witness.children.length ≤ 16 ∧
      ∀ c ∈ w.witness.children, S 1 d' c.statement c.proof ∧ sz c.statement + sz c.proof ≤ K)
    (hN : (walkFrom decode dec₀ depth s π).length ≤ N) :
    machineCost P walkFromC.costIdx [decVal, encodeValue dec₀, encodeValue depth, encodeValue s,
        encodeValue π] ≤
      17 * visitPrice N K Ld + (16 * visitPrice N K Ld + Dc) * N + 48 := by
  rw [walkFromC.costEq P hP decode decVal hdec]
  have hHd : visitPrice N K Ld = N * (2000 * K + Ld + 30) + 18 * Ld + 460 := rfl
  cases depth with
  | zero => simp only [Nat.rec_zero]; nlinarith
  | succ d' =>
    dsimp only
    rcases hw : dec₀ with _ | w
    · simp only; nlinarith
    · obtain ⟨h16, hcS⟩ := hroot d' w rfl hw
      simp only [walkFrom, hw] at hN
      have hlen : (w.witness.children.foldl
          (fun t c ↦ visit decode 1 d' c.statement c.proof t) []).length ≤ N := by
        simp only [List.length_cons] at hN; omega
      have hf := foldFromC_cost decode P decVal hdec hP N K Ld Dc (visitPrice N K Ld) d'
        w.witness.children (fun c hc t' ht' hn' ↦
          visitC_cost decode P decVal hdec (by includes) N K Ld Dc S hS d' 1 c.statement
            c.proof t' (hcS c hc).1 (hcS c hc).2 ht' hn') [] (fun _ h ↦ by simp at h) hlen
      obtain ⟨f1, -⟩ := hf
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at f1
      have h16' : w.witness.children.length * (visitPrice N K Ld + 24) ≤
          16 * (visitPrice N K Ld + 24) := Nat.mul_le_mul_right _ h16
      have hR : (16 * visitPrice N K Ld + Dc) * (List.foldl
          (fun t c ↦ visit decode 1 d' c.statement c.proof t) [] w.witness.children).length ≤
          (16 * visitPrice N K Ld + Dc) * N := Nat.mul_le_mul_left _ hlen
      simp only
      nlinarith

end

end Recursion.ErasureTree

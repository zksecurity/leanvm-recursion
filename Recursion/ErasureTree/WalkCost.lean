/-
  Recursion.ErasureTree.WalkCost

  The price of the walk with the node table.
-/

module

public import Recursion.ErasureTree.CompareCost

/-!
# The price of the walk

Let the nodes the walk can meet (`S level d s π`) have a statement and proof of size at most `K`
together, a level and a remaining depth of at most `Ld` limbs, a decoding within `Dc`, and, decoded
with a depth to go, at most `16` children, each a node it can meet. Let the walk's table end with at
most `N` entries. A visit costs at most `A = N·(2000·K + Ld + 30) + Dc + 18·Ld + 460` (the table's
test, the decoding and the bookkeeping), and a visit that enters a node pays for at most `16`
visits of its children. So (**`visitC_cost`**) a walk that enters `m` nodes costs at most
`A·(1 + 16·m)`; from the empty table, at most `A·(1 + 16·N)` (**`walkC_cost`**).
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node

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

variable (P : MachineProgram) (decVal : MachineValue)
  (hdec : ∀ a b, RunsApp P decVal [encodeValue a, encodeValue b] (encodeValue (decode a b)))

/-- The entries of a table: statement and proof of size at most `K` together, a level of at most
`Ld` limbs. -/
def GoodEntries (K Ld : ℕ) (t : List TreeNode) : Prop :=
  ∀ n ∈ t, sz n.statement + sz n.proof ≤ K ∧ limbCount n.level ≤ Ld

/-- **The nodes a walk can meet**: within the bounds, and decoded with a depth to go, at most
`16` children, each a node the walk can meet. -/
def WalkNodes (K Ld Dc : ℕ) (S : ℕ → ℕ → NodeStatement → Proof → Prop) : Prop :=
  ∀ l d s π, S l d s π → sz s + sz π ≤ K ∧ limbCount l ≤ Ld ∧ limbCount d ≤ Ld ∧
    appCost P decVal [encodeValue s, encodeValue π] ≤ Dc ∧
    ∀ d' w, d = d' + 1 → decode s π = some w → w.witness.children.length ≤ 16 ∧
      ∀ c ∈ w.witness.children, S (l + 1) d' c.statement c.proof

/-- A visit's price, at most `N` entries in the table. -/
def visitPrice (N K Ld Dc : ℕ) : ℕ := N * (2000 * K + Ld + 30) + Dc + 18 * Ld + 460

include hdec in
/-- **A visit's price, amortized**: a visit of a node the walk can meet, from a table of good
entries, ending with at most `N` entries, costs at most `A` and `16·A` per node it enters; the
entries stay good. -/
theorem visitC_cost (hP : Includes P visitC.costDeps) (N K Ld Dc : ℕ)
    (S : ℕ → ℕ → NodeStatement → Proof → Prop) (hS : WalkNodes decode P decVal K Ld Dc S) :
    ∀ (d level : ℕ) (s : NodeStatement) (π : Proof) (t : List TreeNode), S level d s π →
      GoodEntries K Ld t → (visit decode level d s π t).length ≤ N →
      machineCost P visitC.costIdx [decVal, encodeValue level, encodeValue d, encodeValue s,
          encodeValue π, encodeValue t] + 16 * visitPrice N K Ld Dc * t.length ≤
        visitPrice N K Ld Dc + 16 * visitPrice N K Ld Dc * (visit decode level d s π t).length ∧
      GoodEntries K Ld (visit decode level d s π t) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro level s π t hSn ht hN
  obtain ⟨hK, hl, hd, hDc, hch⟩ := hS level d s π hSn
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
  rw [visitC.costEq P hP decode decVal hdec]
  rw [visit] at hN ⊢
  unfold visitPrice at *
  split
  · next hh => refine ⟨by omega, ht⟩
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
        set A := N * (2000 * K + Ld + 30) + Dc + 18 * Ld + 460 with hA
        -- the children's fold
        have hfold : ∀ (cs : List Child), (∀ c ∈ cs, S (level + 1) d' c.statement c.proof) →
            ∀ t₀ : List TreeNode, GoodEntries K Ld t₀ →
            (cs.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t₀).length ≤ N →
            machineCost P Library.listFoldl.costIdx
                [.closure visitC.lam0.costIdx [encodeValue d', decVal, encodeValue level],
                  encodeValue t₀, encodeValue cs] + 16 * A * t₀.length ≤
              cs.length * (A + Ld + 25) + 3 +
                16 * A * (cs.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t)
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
            intro hcs t₀ h0 hlen
            rw [Library.listFoldl.costEq_cons P (by includes) _ _
              (fun a b ↦ RunsApp.of_spec (visitC.lam0.costSpec P (by includes) d' decode decVal hdec
                level a b))]
            rw [List.foldl_cons] at hlen ⊢
            have hlen1 : (visit decode (level + 1) d' c.statement c.proof t₀).length ≤ N :=
              (List.IsSuffix.length_le (by
                have : ∀ (cs : List Child) (t₁ : List TreeNode), t₁ <:+
                    cs.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t₁ := by
                  intro cs
                  induction cs with
                  | nil => intro t₁; exact List.suffix_refl t₁
                  | cons c cs ihc' =>
                    intro t₁
                    rw [List.foldl_cons]
                    exact (visit_suffix decode d' (level + 1) c.statement c.proof t₁).trans (ihc' _)
                exact this cs _)).trans hlen
            obtain ⟨v1, v2⟩ := ih d' (by omega) (level + 1) c.statement c.proof t₀ (hcs c (by simp))
              h0 hlen1
            obtain ⟨f1, f2⟩ := ihc (fun c' hc' ↦ hcs c' (by simp [hc'])) _ v2 hlen
            obtain ⟨-, hl1, -, -, -⟩ := hS (level + 1) d' c.statement c.proof (hcs c (by simp))
            simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
              List.length_nil] at f1 ⊢
            rw [visitC.lam0.costEq P (by includes) d' decode decVal hdec]
            have hm : max (limbCount (level + 1)) (limbCount level) ≤ Ld := max_le hl1 hl
            have key : (cs.length + 1) * (A + Ld + 25) = cs.length * (A + Ld + 25) + (A + Ld + 25) :=
              by ring
            rw [key]
            exact ⟨by linarith, f2⟩
        have e : visitC.lam0.costIdx = 1197 := rfl
        obtain ⟨f1, f2⟩ := hfold w.witness.children (fun c hc ↦ hcS c hc) t ht (by
          simp only [Bool.false_eq_true, ↓reduceIte, hw, List.length_cons] at hN; omega)
        rw [e] at f1
        simp only [List.length_cons]
        refine ⟨?_, hgood_cons _ _ f2⟩
        have h16' : w.witness.children.length * (A + Ld + 25) ≤ 16 * (A + Ld + 25) :=
          Nat.mul_le_mul_right _ h16
        generalize (List.foldl (fun t c ↦ visit decode (level + 1) d' c.statement c.proof t) t
          w.witness.children).length = R at f1 ⊢
        have key : 16 * A * (R + 1) = 16 * A * R + 16 * A := by ring
        rw [key]
        linarith

include hdec in
/-- **The walk's price**: from the empty table, a walk of a node it can meet ending with at most
`N` entries costs at most `A·(1 + 16·N)` and `7`. -/
theorem walkC_cost (hP : Includes P walkC.costDeps) (N K Ld Dc : ℕ)
    (S : ℕ → ℕ → NodeStatement → Proof → Prop) (hS : WalkNodes decode P decVal K Ld Dc S)
    (depth : ℕ) (s : NodeStatement) (π : Proof) (hSr : S 0 depth s π)
    (hN : (walk decode depth s π).length ≤ N) :
    machineCost P walkC.costIdx [decVal, encodeValue depth, encodeValue s, encodeValue π] ≤
      visitPrice N K Ld Dc * (1 + 16 * N) + 7 := by
  rw [walkC.costEq P hP decode decVal hdec]
  have := (visitC_cost decode P decVal hdec (by includes) N K Ld Dc S hS depth 0 s π []
    hSr (fun _ h ↦ by simp at h) hN).1
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at this
  have h2 : 16 * visitPrice N K Ld Dc * (visit decode 0 depth s π []).length ≤
      16 * visitPrice N K Ld Dc * N := Nat.mul_le_mul_left _ hN
  nlinarith

end

end Recursion.ErasureTree

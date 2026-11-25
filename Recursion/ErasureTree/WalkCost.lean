/-
  Recursion.ErasureTree.WalkCost

  The price of the walk.
-/

module

public import Recursion.ErasureTree.Walk
public import Recursion.ErasureTree.Sizes

/-!
# The price of the walk

Let the nodes the walk meets below the root (`S level d s n π`) have a level and a remaining depth
of at most `N`, a decoding within `Dc`, and, decoded with a depth to go, at most `16` children,
each with the node count the decoding gives it a node the walk meets. A visit with no node left
costs `6`; a visit that enters a node pays the node's decoding and a step of the walk
(`walkStepPrice N`): the node's entry, the pairing of its children with their counts, and the
children's visits besides what they enter. With the potential `Dc + walkStepPrice N` for each node
left to enter, a visit costs at most `6` and the fall of the potential (**`visitC_cost`**), and the
walk from a decoded root, of at most `nodes ≤ N` nodes (**`walkFromC_cost`**), at most
`walkStepPrice N + (Dc + walkStepPrice N)·(nodes − 1) + 11·nodes + 60`: the root itself is not
decoded in the walk.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node Recursion.ErasureCost Recursion.Salted

public section

variable (decode : NodeStatement → ℕ → Proof → Option SaltedDecoding)

/-- **A visit leaves at most the nodes it starts with.** -/
theorem visit_fuel_le (d level : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof)
    (st : ℕ × List TreeNode) : (visit decode level d s n π st).1 ≤ st.1 := by
  obtain ⟨k, acc⟩ := st
  rw [visit_eq]
  exact Nat.sub_le _ _

theorem foldl_fuel_le (level d : ℕ) :
    ∀ (ps : List (Child × ℕ)) (st : ℕ × List TreeNode),
      (ps.foldl (fun t c ↦ visit decode level d c.1.statement c.2 c.1.proof t) st).1 ≤ st.1
  | [], _ => le_rfl
  | p :: ps, st => by
    rw [List.foldl_cons]
    exact (foldl_fuel_le level d ps _).trans (visit_fuel_le decode d level _ _ _ st)

variable (P : MachineProgram) (decVal : MachineValue)
  (hdec : ∀ a b c, RunsApp P decVal [encodeValue a, encodeValue b, encodeValue c]
    (encodeValue (decode a b c)))

/-- **The nodes the walk meets below the root**: a level and a remaining depth of at most `N`, a
decoding within `Dc`, and decoded with a depth to go, at most `16` children, each with its node
count a node it meets; the level and the remaining depth add to at most `N`. -/
@[expose] def WalkNodes (N Dc : ℕ) (S : ℕ → ℕ → NodeStatement → ℕ → Proof → Prop) : Prop :=
  ∀ l d s n π, S l d s n π → l + d ≤ N ∧
    appCost P decVal [encodeValue s, encodeValue n, encodeValue π] ≤ Dc ∧
    ∀ d' w, d = d' + 1 → decode s n π = some w → w.witness.children.length ≤ 16 ∧
      ∀ c ∈ w.witness.children.zip w.childCounts, S (l + 1) d' c.1.statement c.2 c.1.proof

/-- The potential of a walk's state: `Dc + walkStepPrice N` for each node left to enter. -/
@[expose] def walkPotential (N Dc : ℕ) (st : ℕ × List TreeNode) : ℕ :=
  (Dc + walkStepPrice N) * st.1

/-- The pairing of at most `16` children with their counts: at most `471`. -/
theorem zipC_cost (hP : Includes P visitC.costDeps) (w : SaltedDecoding)
    (h16 : w.witness.children.length ≤ 16) :
    machineCost P Library.listZipWith.costIdx [.closure visitC.lam1.costIdx [],
      encodeValue w.witness.children, encodeValue w.childCounts] ≤ 471 := by
  have h := listZipWith_le P (by includes) Prod.mk (.closure visitC.lam1.costIdx [])
    (fun a b ↦ RunsApp.of_spec (visitC.lam1.costSpec P (by includes) a b)) 10
    w.witness.children w.childCounts (fun a _ b _ ↦ by
      rw [appCost_fn, List.nil_append, visitC.lam1.costEq P (by includes)]
      simp)
  have : min w.witness.children.length w.childCounts.length ≤ 16 :=
    (Nat.min_le_left _ _).trans h16
  nlinarith

/-- **The children's visits**, by a closure `fv` that runs a child's visit at `lvl` and `d'` within
its price and `limbCount N + 23`: each visit within `6` and the fall of the potential, from states of
at most `N` nodes left, makes the fold within `limbCount N + 34` a child and the fall of the
potential. -/
theorem foldC_cost (N Dc lvl d' : ℕ) (fv : MachineValue)
    (hP : Includes P [(3, Library.listFoldl.costBody)])
    (hfv : ∀ (a : ℕ × List TreeNode) (b : Child × ℕ), RunsApp P fv [encodeValue a, encodeValue b]
      (encodeValue (visit decode lvl d' b.1.statement b.2 b.1.proof a)))
    (hcost : ∀ (a : ℕ × List TreeNode) (b : Child × ℕ), appCost P fv [encodeValue a, encodeValue b] ≤
      machineCost P visitC.costIdx [decVal, encodeValue lvl, encodeValue d', encodeValue b.1.statement,
        encodeValue b.2, encodeValue b.1.proof, encodeValue a] + limbCount N + 23) :
    ∀ (ps : List (Child × ℕ)), (∀ c ∈ ps, ∀ t : ℕ × List TreeNode, t.1 ≤ N →
      machineCost P visitC.costIdx [decVal, encodeValue lvl, encodeValue d',
          encodeValue c.1.statement, encodeValue c.2, encodeValue c.1.proof, encodeValue t] +
          walkPotential N Dc (visit decode lvl d' c.1.statement c.2 c.1.proof t) ≤
        6 + walkPotential N Dc t) →
      ∀ t₀ : ℕ × List TreeNode, t₀.1 ≤ N →
      machineCost P Library.listFoldl.costIdx [fv, encodeValue t₀, encodeValue ps] +
          walkPotential N Dc
            (ps.foldl (fun t c ↦ visit decode lvl d' c.1.statement c.2 c.1.proof t) t₀) ≤
        ps.length * (limbCount N + 40) + 3 + walkPotential N Dc t₀ := by
  intro ps
  induction ps with
  | nil =>
    intro _ t₀ _
    rw [Library.listFoldl.costEq_nil P hP _ _ hfv]
    simp
  | cons c ps ihc =>
    intro hvisit t₀ h0
    rw [Library.listFoldl.costEq_cons P hP _ _ hfv, List.foldl_cons]
    have v1 := hvisit c (by simp) t₀ h0
    have f1 := ihc (fun c' hc' ↦ hvisit c' (by simp [hc']))
      (visit decode lvl d' c.1.statement c.2 c.1.proof t₀)
      ((visit_fuel_le decode d' lvl c.1.statement c.2 c.1.proof t₀).trans h0)
    have a1 := hcost t₀ c
    simp only [List.length_cons] at f1 ⊢
    have key : (ps.length + 1) * (limbCount N + 40) =
        ps.length * (limbCount N + 40) + (limbCount N + 40) := by ring
    rw [key]
    omega

include hdec in
/-- **A visit's price, amortized**: a visit of a node the walk meets below the root, from a state
of at most `N` nodes left, costs at most `6` and the fall of the potential. -/
theorem visitC_cost (hP : Includes P visitC.costDeps) (N Dc : ℕ)
    (S : ℕ → ℕ → NodeStatement → ℕ → Proof → Prop) (hS : WalkNodes decode P decVal N Dc S) :
    ∀ (d level : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof) (st : ℕ × List TreeNode),
      S level d s n π → st.1 ≤ N →
      machineCost P visitC.costIdx [decVal, encodeValue level, encodeValue d, encodeValue s,
          encodeValue n, encodeValue π, encodeValue st] +
          walkPotential N Dc (visit decode level d s n π st) ≤
        6 + walkPotential N Dc st := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro level s n π st hSn hN
  obtain ⟨hld', hDc, hch⟩ := hS level d s n π hSn
  have hd : d ≤ N := by omega
  obtain ⟨k₀, acc⟩ := st
  have hH : 4 * limbCount N + 16 * (limbCount N + 40) + 1100 ≤ walkStepPrice N := by
    unfold walkStepPrice
    omega
  have hlk : limbCount k₀ ≤ limbCount N := limbs_le_of_le hN
  have hld : limbCount d ≤ limbCount N := limbs_le_of_le hd
  rw [visitC.costEq P hP decode decVal hdec]
  cases k₀ with
  | zero =>
    simp only [visit, walkPotential, Nat.mul_zero, Nat.add_zero, limbs_zero, Nat.rec_zero]
    omega
  | succ k =>
    have hpot : walkPotential N Dc (k + 1, acc) = walkPotential N Dc (k, acc) + (Dc + walkStepPrice N) := by
      unfold walkPotential
      ring
    cases d with
    | zero =>
      simp only [visit, Nat.rec_zero] at hlk hld ⊢
      rw [hpot]
      unfold walkPotential at *
      dsimp only at *
      omega
    | succ d' =>
      rcases hdw : decode s n π with _ | w
      · simp only [visit, hdw] at hlk hld ⊢
        rw [hpot]
        unfold walkPotential at *
        dsimp only at *
        omega
      · obtain ⟨h16, hcS⟩ := hch d' w rfl hdw
        have hz := zipC_cost P hP w h16
        have hl1 : level + 1 ≤ N := by omega
        have hm1 : max (limbCount (level + 1)) (limbCount level) ≤ limbCount N :=
          max_le (limbs_le_of_le hl1) (limbs_le_of_le (by omega))
        have hf := foldC_cost decode P decVal N Dc (level + 1) d'
          (.closure visitC.lam0.costIdx [encodeValue d', decVal, encodeValue level]) (by includes)
          (fun a b ↦ RunsApp.of_spec (visitC.lam0.costSpec P (by includes) d' decode decVal hdec
            level a b))
          (fun a b ↦ by
            rw [appCost_fn]
            simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
            rw [visitC.lam0.costEq P (by includes) d' decode decVal hdec]
            omega)
          (w.witness.children.zip w.childCounts)
          (fun c hc t ht ↦ ih d' (by omega) (level + 1) c.1.statement c.2 c.1.proof t
            (hcS c hc) ht)
          (k, ⟨level, s, n, π, some w⟩ :: acc) (by dsimp only; omega)
        have hzl : (w.witness.children.zip w.childCounts).length ≤ 16 := by
          rw [List.length_zip]
          exact (Nat.min_le_left _ _).trans h16
        have hm : (w.witness.children.zip w.childCounts).length * (limbCount N + 40) ≤
            16 * (limbCount N + 40) := Nat.mul_le_mul_right _ hzl
        have hres : visit decode level (d' + 1) s n π (k + 1, acc) =
            (w.witness.children.zip w.childCounts).foldl
              (fun t c ↦ visit decode (level + 1) d' c.1.statement c.2 c.1.proof t)
              (k, ⟨level, s, n, π, some w⟩ :: acc) := by
          rw [visit]
          simp only [hdw]
        have hp0 : walkPotential N Dc (k, ⟨level, s, n, π, some w⟩ :: acc) =
            walkPotential N Dc (k, acc) := rfl
        rw [hres, hpot]
        rw [hp0] at hf
        unfold visitC.lam0.costIdx at hf
        dsimp only
        omega

include hdec in
/-- **The walk from a decoded root**: its root's decoding given, of at most `nodes ≤ N` nodes, the
root decoded with at most `16` children, each with its node count a node the walk meets: at most
`walkStepPrice N + (Dc + walkStepPrice N)·(nodes − 1) + 11·nodes + 60`. -/
theorem walkFromC_cost (hP : Includes P walkFromC.costDeps) (N Dc : ℕ)
    (S : ℕ → ℕ → NodeStatement → ℕ → Proof → Prop) (hS : WalkNodes decode P decVal N Dc S)
    (dec₀ : Option SaltedDecoding) (nodes : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof)
    (hnodes : nodes ≤ N)
    (hroot : ∀ d' w, nodes = d' + 1 → dec₀ = some w → w.witness.children.length ≤ 16 ∧
      ∀ c ∈ w.witness.children.zip w.childCounts, S 1 d' c.1.statement c.2 c.1.proof) :
    machineCost P walkFromC.costIdx [decVal, encodeValue dec₀, encodeValue nodes, encodeValue s,
        encodeValue n, encodeValue π] ≤
      walkStepPrice N + (Dc + walkStepPrice N) * (nodes - 1) + 11 * nodes + 60 := by
  rw [walkFromC.costEq P hP decode decVal hdec]
  have hH : 2 * limbCount N + 16 * (limbCount N + 40) + 600 ≤ walkStepPrice N := by
    unfold walkStepPrice
    omega
  have hln : limbCount nodes ≤ limbCount N := limbs_le_of_le hnodes
  cases nodes with
  | zero => simp only [Nat.rec_zero, limbs_zero]; omega
  | succ k =>
    dsimp only
    have hrev : ∀ st : ℕ × List TreeNode, st.2.length ≤ k + 1 →
        machineCost P Auto.List.reverseAux.c169.costIdx [encodeValue st.2,
          encodeValue ([] : List TreeNode)] ≤ 11 * (k + 1) + 3 := fun st h ↦ by
      have := reverseAux_cost P (by includes) st.2 []
      omega
    have hlen : ∀ st : ℕ × List TreeNode, st = (k, [⟨0, s, n, π, dec₀⟩]) ∨
        (∃ w, dec₀ = some w ∧ st = (w.witness.children.zip w.childCounts).foldl
          (fun t c ↦ visit decode 1 k c.1.statement c.2 c.1.proof t)
            (k, [⟨0, s, n, π, dec₀⟩])) → st.2.length ≤ k + 1 := by
      rintro st (rfl | ⟨w, -, rfl⟩)
      · simp
      · rw [foldl_visit_eq decode 1 k (fun s' n' π' j acc ↦ visit_eq decode k 1 s' n' π' j acc)]
        simp only [List.length_append, List.length_reverse, List.length_take, List.length_cons,
          List.length_nil]
        omega
    simp only [Nat.add_sub_cancel]
    rcases hw : dec₀ with _ | w
    · have h1 := hrev (k, [⟨0, s, n, π, none⟩]) (by simp)
      dsimp only at h1 ⊢
      have := Nat.zero_le ((Dc + walkStepPrice N) * k)
      omega
    · obtain ⟨h16, hcS⟩ := hroot k w rfl hw
      have hz := zipC_cost P (by includes) w h16
      have hf := foldC_cost decode P decVal N Dc 1 k
        (.closure walkFromC.lam0.costIdx [encodeValue k, decVal]) (by includes)
        (fun a b ↦ RunsApp.of_spec (walkFromC.lam0.costSpec P (by includes) k decode decVal hdec
          a b))
        (fun a b ↦ by
          rw [appCost_fn]
          simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
          rw [walkFromC.lam0.costEq P (by includes) k decode decVal hdec]
          omega)
        (w.witness.children.zip w.childCounts)
        (fun c hc t ht ↦ visitC_cost decode P decVal hdec (by includes) N Dc S hS k 1 c.1.statement
          c.2 c.1.proof t (hcS c hc) ht)
        (k, [⟨0, s, n, π, some w⟩]) (by dsimp only; omega)
      have hzl : (w.witness.children.zip w.childCounts).length ≤ 16 := by
        rw [List.length_zip]
        exact (Nat.min_le_left _ _).trans h16
      have hm : (w.witness.children.zip w.childCounts).length * (limbCount N + 40) ≤
          16 * (limbCount N + 40) := Nat.mul_le_mul_right _ hzl
      have h1 := hrev ((w.witness.children.zip w.childCounts).foldl
          (fun t c ↦ visit decode 1 k c.1.statement c.2 c.1.proof t) (k, [⟨0, s, n, π, some w⟩]))
        (hlen _ (Or.inr ⟨w, hw, by rw [hw]⟩))
      unfold walkPotential at hf
      dsimp only at hf h1 ⊢
      omega

end

end Recursion.ErasureTree

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Soundness
import Mathlib.Data.List.OfFn

/-! Recursive extraction with adversary-dependent node extractors. Child adversaries retain
the parent randomness, restricted to executions in which their child index exists. The security
statement extracts each coin's root on a one-point carrier with that coin's node extractors. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Recursion.Extraction

open OracleComp
open scoped ENNReal

/-- The children of the witness extracted from the adversary on its supplied coins. -/
def children (setup : Setup) (guest : GuestInterface setup) (X : Extractors) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup) (c : Coins) :=
  (argument setup guest).children (extractWitness setup A X c)

/-- Original coins on which the selected child exists; the proof carries no runtime data. -/
abbrev ChildCoins (setup : Setup) (guest : GuestInterface setup) (X : Extractors) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup) (i : Nat) :=
  {c : Coins // i < (children setup guest X A c).length}

/-- A child adversary keeps the parent adversary and its coins, selecting a fixed child index. -/
def childAdversary (setup : Setup) (guest : GuestInterface setup) (X : Extractors) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup) (i : Nat)
    (c : ChildCoins setup guest X A i) : NodeStatement setup × Proof setup :=
  (children setup guest X A c.val)[i]'c.property

/-- Extract each actual child on the original randomness, without sampling additional coins. -/
def tree (setup : Setup) (guest : GuestInterface setup) (X : Extractors) :
    (depth : Nat) → {Coins : Type} → (Coins → NodeStatement setup × Proof setup) →
      Coins → Generic.WitnessTree (NodeStatement setup) (Witness setup)
  | 0, _, A, c => .node (extractWitness setup A X c) []
  | depth + 1, _, A, c =>
      .node (extractWitness setup A X c) (List.ofFn fun i : Fin (children setup guest X A c).length =>
        ((children setup guest X A c)[i].1,
          tree setup guest X depth (childAdversary setup guest X A i.val) ⟨c, i.isLt⟩))

/-- Record the four games at precisely the adversaries and coins used by recursive extraction. -/
def nodes (setup : Setup) (guest : GuestInterface setup) (X : Extractors) :
    (depth : Nat) → {Coins : Type} → (Coins → NodeStatement setup × Proof setup) →
      Coins → List (TreeNode setup)
  | 0, _, A, c => [nodeData setup guest A X c]
  | depth + 1, _, A, c =>
      nodeData setup guest A X c :: (List.ofFn fun i : Fin (children setup guest X A c).length =>
        nodes setup guest X depth (childAdversary setup guest X A i.val) ⟨c, i.isLt⟩).flatten

/-- Every recorded game step is the node data of some adversary on some coins. -/
theorem mem_nodes (setup : Setup) (guest : GuestInterface setup) (X : Extractors) :
    (depth : Nat) → {Coins : Type} → (A : Coins → NodeStatement setup × Proof setup) → (c : Coins) →
      ∀ node ∈ nodes setup guest X depth A c, ∃ (Coins' : Type) (B : Coins' → NodeStatement setup × Proof setup)
        (c' : Coins'), node = nodeData setup guest B X c'
  | 0, _, A, c, node, member => ⟨_, A, c, List.mem_singleton.mp member⟩
  | depth + 1, _, A, c, node, member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, A, c, rfl⟩
      · obtain ⟨list, listMember, nodeMember⟩ := List.mem_flatten.mp member
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp listMember
        exact mem_nodes setup guest X depth _ _ node nodeMember

/-- If none of the recorded games is won, the extracted tree satisfies the full argument. -/
theorem sound (setup : Setup) (guest : GuestInterface setup) (correct : GuestCorrect guest)
    (X : Extractors) (depth : Nat) {Coins : Type}
    (A : Coins → NodeStatement setup × Proof setup) (c : Coins)
    (accepted : (argument setup guest).verify (A c).1 (A c).2)
    (fresh : (A c).1.emitted.True) (carried : (A c).1.public.carried.True)
    (good : ∀ node ∈ nodes setup guest X depth A c, ¬ node.Bad setup) :
    Generic.Deep (fullArgument setup guest) depth (A c).1 (tree setup guest X depth A c) := by
  have rootGood : ¬ (nodeData setup guest A X c).Bad setup :=
    good _ (by cases depth <;> exact List.mem_cons_self)
  have known : (argument setup guest).Relation (A c).1 (extractWitness setup A X c) := by
    by_contra failed
    rcases oneLevel_failure_events setup guest correct A X c ⟨accepted, failed⟩ with
      merkle | algebraic | query | collision
    · exact rootGood (Or.inl merkle)
    · exact rootGood (Or.inr (Or.inl algebraic))
    · exact rootGood (Or.inr (Or.inr (Or.inl query)))
    · exact rootGood (Or.inr (Or.inr (Or.inr (Or.inr collision))))
  have noEscape : ¬ BatchEscape setup (Batch.challengeTable setup)
      ⟨(guest.read (extractWitness setup A X c).interpret).batchInputs,
        (guest.read (extractWitness setup A X c).interpret).batch⟩ :=
    fun escaped => rootGood (Or.inr (Or.inr (Or.inr (Or.inl escaped))))
  have full := full_relation setup guest (A c).1 (extractWitness setup A X c)
    known fresh carried noEscape
  cases depth with
  | zero => exact full
  | succ depth =>
    have sameChildren : (fullArgument setup guest).children (extractWitness setup A X c) =
        children setup guest X A c := by
      simp only [children, fullArgument, argument, full.1.2.2.2.1, Bool.false_eq_true, ↓reduceIte]
    refine ⟨full, ?_⟩
    rw [sameChildren]
    apply List.forall₂_of_length_eq_of_get (by simp only [List.length_ofFn])
    intro index bounded rightBound
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    let i : Fin (children setup guest X A c).length := ⟨index, bounded⟩
    have member : (children setup guest X A c)[i] ∈
        (fullArgument setup guest).children (extractWitness setup A X c) := by
      rw [sameChildren]
      exact List.getElem_mem i.isLt
    obtain ⟨_, childAccepted, childFresh, childCarried⟩ := full.2 _ member
    refine ⟨rfl, sound setup guest correct X depth
      (childAdversary setup guest X A i.val) ⟨c, i.isLt⟩
      ⟨(full.2 _ member).1, childAccepted⟩ childFresh childCarried ?_⟩
    intro node nodeMember
    apply good node
    apply List.mem_cons_of_mem
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, nodeMember⟩

/-- Each coin's typed root extracted with that coin's own node extractors on its one-point
carrier; children never need a derived coin type. -/
def extract (setup : Setup) (guest : GuestInterface setup) {Coins : Type} (X : Coins → Extractors)
    (A : Coins → Statement setup × Proof setup) (depth : Nat) (c : Coins) :
    Generic.WitnessTree (NodeStatement setup) (Witness setup) :=
  tree setup guest (X c) depth (fun _ : PUnit => rootNode setup (A c).1 (A c).2) PUnit.unit

/-- One typed-root adversary records every node of each coin's own extraction. -/
def adversary (setup : Setup) (guest : GuestInterface setup) {Coins : Type} (X : Coins → Extractors)
    (A : Coins → Statement setup × Proof setup) (depth : Nat) : TreeAdversary setup Coins :=
  fun c => nodes setup guest (X c) depth (fun _ : PUnit => rootNode setup (A c).1 (A c).2) PUnit.unit

/-- Extraction with per-coin node extractors fails only through the four games on its recorded
tree. -/
theorem knowledgeSoundness (setup : Setup) (guest : GuestInterface setup)
    (correct : GuestCorrect guest) {Coins : Type} [SampleableType Coins] (X : Coins → Extractors)
    (A : Coins → Statement setup × Proof setup) (depth : Nat) :
    let B := adversary setup guest X A depth
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      rootAccepted setup (A c).1 (A c).2 ∧
        ¬ TreeGood setup guest depth (rootNode setup (A c).1 (A c).2).1
          (extract setup guest X A depth c)] ≤
      Adv.aware B + Adv.witnessCI B + Adv.batchCI B +
        Adv.collision (collisionAdversary setup B) := by
  refine (prEvent_mono ($ᵗ Coins : ProbComp Coins) _ _ ?_).trans
    (bad_le_adv setup _)
  intro c bad
  by_contra good
  obtain ⟨verified, fresh, carried⟩ := rootNode_verifies setup guest _ _ bad.1
  have deep := sound setup guest correct (X c) depth (fun _ : PUnit => rootNode setup (A c).1 (A c).2)
    PUnit.unit verified fresh carried fun node member nodeBad => good ⟨node, member, nodeBad⟩
  exact bad.2 ⟨deep, coverage_propagates setup guest depth _ _ deep⟩

end LeanVmSecurity.Recursion.Extraction

/-
  Recursion.ErasureTree.ProofInputsDef

  Pure executable definitions and correctness lemmas for collecting opening inputs of proofs
  and bounding leaf-index limbs.
-/

module

public import Recursion.ErasureTree.Keyed
public import Recursion.Salted.ProofInputs
public import RecursionStatement.Salted.Tree

/-!
# Opening-input definitions and limb bounds

Pure definitions (without `cost_compile`) shared between the tree extractor's opening-input
collector (`Recursion.ErasureTree.ProofInputsC`) and the node extractor's per-proof index
(`Recursion.NodeExtractor.ProofIndexC`).

* `openingShapedFast`: compiled-friendly version of `openingShaped` using `lengthLe` and `< 2^32`.
* `treeProofInputsFrom`: collects opening inputs of a list of tree nodes from a precomputed
  `KeccakState`, equal to `treeProofInputs seed ns` at `keyState seed`.
* `openingLimbSum`: sum of leaf-index limbs across a proof's openings, bounded by
  `(encodeValue π).size` (`openingLimbSum_le_size`) and by `2048` on an accepted proof shape.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Wire
open Recursion.TreeProgram Recursion.Salted

public section

/-! ## Fast shape check -/

/-- Whether a single opening fits the accepted shape. -/
@[expose] def openingOkFast (o : Opening) : Bool :=
  lengthLe 64 o.leaf && lengthLe 32 o.path && decide (o.leafIndex < 1 <<< 32)

/-- Whether all openings in a phase fit the accepted shape. -/
@[expose] def openingsOkFast : List Opening → Bool
  | [] => true
  | o :: os => openingOkFast o && openingsOkFast os

/-- Whether a phase has at most `256` shaped openings. -/
@[expose] def phaseOkFast (ph : List Opening) : Bool :=
  lengthLe 256 ph && openingsOkFast ph

/-- Whether all phases fit the accepted shape. -/
@[expose] def phasesOkFast : List (List Opening) → Bool
  | [] => true
  | ph :: phs => phaseOkFast ph && phasesOkFast phs

/-- Whether a proof has at most `8` shaped opening phases. -/
@[expose] def openingShapedFast (π : Proof) : Bool :=
  lengthLe 8 π.openings && phasesOkFast π.openings

theorem openingOkFast_eq (o : Opening) :
    openingOkFast o =
      (decide (o.leaf.length ≤ 64) && decide (o.path.length ≤ 32) &&
        decide (o.leafIndex < 2 ^ 32)) := by
  simp only [openingOkFast, lengthLe_eq]
  rfl

theorem openingsOkFast_eq : ∀ os : List Opening,
    openingsOkFast os = os.all fun o ↦
      decide (o.leaf.length ≤ 64) && decide (o.path.length ≤ 32) &&
        decide (o.leafIndex < 2 ^ 32)
  | [] => rfl
  | o :: os => by simp only [openingsOkFast, List.all_cons, openingOkFast_eq, openingsOkFast_eq os]

theorem phaseOkFast_eq (ph : List Opening) :
    phaseOkFast ph =
      (decide (ph.length ≤ 256) &&
        ph.all fun o ↦ decide (o.leaf.length ≤ 64) && decide (o.path.length ≤ 32) &&
          decide (o.leafIndex < 2 ^ 32)) := by
  simp only [phaseOkFast, lengthLe_eq, openingsOkFast_eq]

theorem phasesOkFast_eq : ∀ phs : List (List Opening),
    phasesOkFast phs = phs.all fun ph ↦
      decide (ph.length ≤ 256) &&
        ph.all fun o ↦ decide (o.leaf.length ≤ 64) && decide (o.path.length ≤ 32) &&
          decide (o.leafIndex < 2 ^ 32)
  | [] => rfl
  | ph :: phs => by simp only [phasesOkFast, List.all_cons, phaseOkFast_eq, phasesOkFast_eq phs]

/-- `openingShapedFast` equals `openingShaped`. -/
theorem openingShapedFast_eq (π : Proof) : openingShapedFast π = openingShaped π := by
  simp only [openingShapedFast, openingShaped, lengthLe_eq, phasesOkFast_eq]

/-! ## Opening inputs from a precomputed `KeccakState` -/

/-- Merkle climb inputs accumulated onto `acc`, from precomputed `st = keyState seed`. -/
@[expose] def climbInputsAcc (st : KeccakState) (node : Digest) (q : ℕ) :
    List Digest → List Bytes → List Bytes
  | [], acc => acc
  | s :: ss, acc =>
    let inp := if q % 2 = 0 then digestBytes node ++ digestBytes s
      else digestBytes s ++ digestBytes node
    inp :: climbInputsAcc st (keyedDigest st inp) (q / 2) ss acc

/-- Single opening's inputs accumulated onto `acc`. -/
@[expose] def openingInputsAcc (st : KeccakState) (o : Opening) (acc : List Bytes) : List Bytes :=
  let leafBytes := o.leaf.flatMap K.toBytes
  leafBytes :: climbInputsAcc st (keyedDigest st leafBytes) o.leafIndex o.path acc

/-- Phase's opening inputs accumulated onto `acc`. -/
@[expose] def phaseInputsAcc (st : KeccakState) : List Opening → List Bytes → List Bytes
  | [], acc => acc
  | o :: os, acc => openingInputsAcc st o (phaseInputsAcc st os acc)

/-- All phases' opening inputs accumulated onto `acc`. -/
@[expose] def phasesInputsAcc (st : KeccakState) : List (List Opening) → List Bytes → List Bytes
  | [], acc => acc
  | ph :: phs, acc => phaseInputsAcc st ph (phasesInputsAcc st phs acc)

/-- Proof's opening inputs accumulated onto `acc`. -/
@[expose] def proofInputsAcc (st : KeccakState) (π : Proof) (acc : List Bytes) : List Bytes :=
  if openingShapedFast π then phasesInputsAcc st π.openings acc else acc

/-- Opening inputs of a list of tree nodes from `st = keyState seed`. -/
@[expose] def treeProofInputsFrom (st : KeccakState) : List TreeNode → List Bytes
  | [] => []
  | n :: ns => proofInputsAcc st n.proof (treeProofInputsFrom st ns)

theorem climbInputsAcc_eq (seed : Digest) :
    ∀ (node : Digest) (q : ℕ) (path : List Digest) (acc : List Bytes),
      climbInputsAcc (keyState seed) node q path acc = climbInputs seed node q path ++ acc
  | _, _, [], _ => rfl
  | node, q, s :: ss, acc => by
    simp only [climbInputsAcc, climbInputs, List.cons_append, keyedDigest_eq,
      climbInputsAcc_eq seed _ (q / 2) ss acc]

theorem openingInputsAcc_eq (seed : Digest) (o : Opening) (acc : List Bytes) :
    openingInputsAcc (keyState seed) o acc = openingInputs seed o ++ acc := by
  simp only [openingInputsAcc, openingInputs, List.cons_append, keyedDigest_eq, climbInputsAcc_eq]

theorem phaseInputsAcc_eq (seed : Digest) : ∀ (os : List Opening) (acc : List Bytes),
    phaseInputsAcc (keyState seed) os acc = os.flatMap (openingInputs seed) ++ acc
  | [], _ => rfl
  | o :: os, acc => by
    simp only [phaseInputsAcc, List.flatMap_cons, openingInputsAcc_eq, phaseInputsAcc_eq seed os,
      List.append_assoc]

theorem phasesInputsAcc_eq (seed : Digest) : ∀ (phs : List (List Opening)) (acc : List Bytes),
    phasesInputsAcc (keyState seed) phs acc =
      phs.flatMap (fun ph ↦ ph.flatMap (openingInputs seed)) ++ acc
  | [], _ => rfl
  | ph :: phs, acc => by
    simp only [phasesInputsAcc, List.flatMap_cons, phaseInputsAcc_eq, phasesInputsAcc_eq seed phs,
      List.append_assoc]

theorem proofInputsAcc_eq (seed : Digest) (π : Proof) (acc : List Bytes) :
    proofInputsAcc (keyState seed) π acc = proofInputs seed π ++ acc := by
  simp only [proofInputsAcc, proofInputs, openingShapedFast_eq]
  split
  · exact phasesInputsAcc_eq seed π.openings acc
  · simp

/-- `treeProofInputsFrom (keyState seed)` equals `treeProofInputs seed`. -/
theorem treeProofInputsFrom_eq (seed : Digest) :
    ∀ ns : List TreeNode, treeProofInputsFrom (keyState seed) ns = treeProofInputs seed ns
  | [] => rfl
  | n :: ns => by
    simp only [treeProofInputsFrom, treeProofInputs, List.flatMap_cons, proofInputsAcc_eq,
      treeProofInputsFrom_eq seed ns]

theorem climbInputsAcc_append (st : KeccakState) :
    ∀ (path : List Digest) (ld : Digest) (q : ℕ) (acc : List Bytes),
      climbInputsAcc st ld q path acc = climbInputsAcc st ld q path [] ++ acc
  | [], _, _, _ => rfl
  | s :: ss, ld, q, acc => by
    simp only [climbInputsAcc, List.cons_append]
    congr 1
    exact climbInputsAcc_append st ss _ (q / 2) acc

theorem openingInputsAcc_append (st : KeccakState) (o : Opening) (acc : List Bytes) :
    openingInputsAcc st o acc = openingInputsAcc st o [] ++ acc := by
  rw [openingInputsAcc, openingInputsAcc, List.cons_append, climbInputsAcc_append]

/-! ## Sum of leaf-index limbs -/

/-- **Sum of leaf-index limbs** across a proof's openings. -/
@[expose] def openingLimbSum (π : Proof) : ℕ :=
  (π.openings.map fun ph ↦ (ph.map fun o ↦ limbCount o.leafIndex).sum).sum

theorem openingLimbSum_le_size (π : Proof) : openingLimbSum π ≤ (encodeValue π).size := by
  have hcons : ∀ {α : Type} [MachineEncoding α] (x : α) (L : List α),
      (encodeValue (x :: L)).size = (encodeValue x).size + (encodeValue L).size + 1 := by
    intro α _ x L
    show (MachineValue.constructor 1 [encodeValue x, encodeValue L]).size = _
    simp only [MachineValue.size, MachineValue.sizeList]
    omega
  have hph : ∀ ph : List Opening, (ph.map fun o ↦ limbCount o.leafIndex).sum ≤
      (encodeValue ph).size := by
    intro ph
    induction ph with
    | nil => simp
    | cons o os ih =>
      have ho : limbCount o.leafIndex ≤ (encodeValue o).size := by
        show limbCount o.leafIndex ≤ (MachineValue.constructor 0 [encodeValue o.leafIndex,
          encodeValue o.leaf, encodeValue o.path]).size
        simp only [MachineValue.size, MachineValue.sizeList]
        have : (encodeValue o.leafIndex).size = limbCount o.leafIndex := rfl
        omega
      rw [hcons]
      simp only [List.map_cons, List.sum_cons]
      omega
  have hphs : ∀ phs : List (List Opening),
      (phs.map fun ph ↦ (ph.map fun o ↦ limbCount o.leafIndex).sum).sum ≤
        (encodeValue phs).size := by
    intro phs
    induction phs with
    | nil => simp
    | cons ph phs ih =>
      have h1 := hph ph
      rw [hcons]
      simp only [List.map_cons, List.sum_cons]
      omega
  have h1 := hphs π.openings
  show (π.openings.map fun ph ↦ (ph.map fun o ↦ limbCount o.leafIndex).sum).sum ≤
    (MachineValue.constructor 0 [encodeValue π.stream, encodeValue π.openings]).size
  simp only [MachineValue.size, MachineValue.sizeList]
  omega

theorem openingLimbSum_of_acceptedShape {π : Proof} (h : NodeExtractor.AcceptedShape π) :
    openingLimbSum π ≤ 2048 := by
  unfold openingLimbSum
  have hph : ∀ ph ∈ π.openings, (ph.map fun o ↦ limbCount o.leafIndex).sum ≤ 256 := by
    intro ph hmem
    obtain ⟨hl, hall⟩ := h.phases ph hmem
    have h1 : ∀ os : List Opening,
        (∀ o ∈ os, o.leaf.length ≤ wireMaxLeafWords ∧ o.path.length ≤ wireMaxHeight ∧
          o.leafIndex < 2 ^ wireMaxHeight) →
        (os.map fun o ↦ limbCount o.leafIndex).sum ≤ os.length := by
      intro os
      induction os with
      | nil => intro _; simp
      | cons o os ih =>
        intro hos
        have hlt := (hos o List.mem_cons_self).2.2
        have hlimb : limbCount o.leafIndex = 1 :=
          limbs_of_lt (lt_of_lt_of_le hlt (by unfold wireMaxHeight; norm_num))
        have h2 := ih fun x hx ↦ hos x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons, hlimb]
        omega
    have hle := h1 ph hall
    have : wireMaxQueries = 256 := rfl
    omega
  have hsum : ∀ l : List (List Opening),
      (∀ ph ∈ l, (ph.map fun o ↦ limbCount o.leafIndex).sum ≤ 256) →
      (l.map fun ph ↦ (ph.map fun o ↦ limbCount o.leafIndex).sum).sum ≤ 256 * l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro ha
      have h1 := ha a List.mem_cons_self
      have h2 := ih fun x hx ↦ ha x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have h2 := hsum π.openings hph
  have h3 := h.phases_le
  have : wireMaxPhases = 8 := rfl
  omega

end
end Recursion.ErasureTree

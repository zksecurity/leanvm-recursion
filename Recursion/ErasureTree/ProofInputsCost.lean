/-
  Recursion.ErasureTree.ProofInputsCost

  Cost bounds for compiled opening-input collection (`openingShapedFastC`, `proofInputsAccC`,
  `treeProofInputsFromC`).
-/

module

public import Recursion.ErasureTree.ProofInputsC
public import Recursion.ErasureTree.KeyedCost
public import Recursion.ErasureTree.DigestCost
public import RecursionStatement.Salted.TreeProgram

/-!
# Cost bounds for opening-input collection

* `openingShapedFastC_cost`: shape check on any proof `π`, within `3400000 + openingLimbSum π`.
* `proofInputsAccC_cost`: one proof's opening inputs, within `60000000000 + openingLimbSum π`.
* `treeProofInputsFromC_cost`: opening inputs of a list of tree nodes, within
  `ns.length * (60000000100 + 2048) + (ns.map fun n ↦ openingLimbSum n.proof - 2048).sum + 10`.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open Recursion.TreeProgram Recursion.Salted

public section

variable (P : MachineProgram)

/-! ## Fast shape check cost -/

theorem openingOkFastC_cost (hP : Includes P openingOkFastC.costDeps) (o : Opening) :
    machineCost P openingOkFastC.costIdx [encodeValue o] ≤ 1600 + limbCount o.leafIndex := by
  rw [openingOkFastC.costEq P hP]
  have h1 := lengthLe_cost P (by includes) 64 o.leaf (by norm_num)
  have h2 := lengthLe_cost P (by includes) 32 o.path (by norm_num)
  have h3 : limbCount (1 <<< 32) = 1 := by decide
  rw [h3]
  split_ifs <;> omega

theorem openingsOkFastC_cost (hP : Includes P openingsOkFastC.costDeps) :
    ∀ os : List Opening,
      machineCost P openingsOkFastC.costIdx [encodeValue os] ≤
        os.length * 1620 + (os.map fun o ↦ limbCount o.leafIndex).sum + 10
  | [] => by rw [openingsOkFastC.costEq_nil P hP]; omega
  | o :: os => by
    rw [openingsOkFastC.costEq_cons P hP]
    have h1 := openingOkFastC_cost P (by includes) o
    have h2 := openingsOkFastC_cost hP os
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    split <;> omega

theorem phaseOkFastC_cost (hP : Includes P phaseOkFastC.costDeps) (ph : List Opening) :
    machineCost P phaseOkFastC.costIdx [encodeValue ph] ≤
      420000 + (ph.map fun o ↦ limbCount o.leafIndex).sum := by
  rw [phaseOkFastC.costEq P hP]
  have h1 := lengthLe_cost P (by includes) 256 ph (by norm_num)
  split
  · rename_i hlen
    rw [lengthLe_eq, decide_eq_true_eq] at hlen
    have h2 := openingsOkFastC_cost P (by includes) ph
    have h3 : ph.length * 1620 ≤ 256 * 1620 := Nat.mul_le_mul_right _ hlen
    omega
  · omega

theorem phasesOkFastC_cost (hP : Includes P phasesOkFastC.costDeps) :
    ∀ phs : List (List Opening),
      machineCost P phasesOkFastC.costIdx [encodeValue phs] ≤
        phs.length * 420100 +
          (phs.map fun ph ↦ (ph.map fun o ↦ limbCount o.leafIndex).sum).sum + 10
  | [] => by rw [phasesOkFastC.costEq_nil P hP]; omega
  | ph :: phs => by
    rw [phasesOkFastC.costEq_cons P hP]
    have h1 := phaseOkFastC_cost P (by includes) ph
    have h2 := phasesOkFastC_cost hP phs
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    split <;> omega

/-- **Shape check cost**: at most `3400000 + openingLimbSum π`. -/
theorem openingShapedFastC_cost (hP : Includes P openingShapedFastC.costDeps) (π : Proof) :
    machineCost P openingShapedFastC.costIdx [encodeValue π] ≤
      3400000 + openingLimbSum π := by
  rw [openingShapedFastC.costEq P hP]
  have h1 := lengthLe_cost P (by includes) 8 π.openings (by norm_num)
  split
  · rename_i hlen
    rw [lengthLe_eq, decide_eq_true_eq] at hlen
    have h2 := phasesOkFastC_cost P (by includes) π.openings
    have h3 : π.openings.length * 420100 ≤ 8 * 420100 := Nat.mul_le_mul_right _ hlen
    unfold openingLimbSum
    omega
  · omega

/-! ## Opening inputs collection cost -/

theorem digestBytes_cost' (hP : Includes P Auto.List.flatten.c159.costDeps)
    (hM : Includes P Auto.List.map.c30.costDeps)
    (hL : Includes P TreeProgram.statementBytesC.lam0.costDeps) (d : Digest) :
    machineCost P Auto.List.map.c30.costIdx [.closure TreeProgram.statementBytesC.lam0.costIdx [],
        encodeValue d.toList] +
      machineCost P Auto.List.flatten.c159.costIdx [encodeValue (d.toList.map wordBytes)] ≤
      1802 := by
  have h1 := map_cost P hM _ (.closure TreeProgram.statementBytesC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (TreeProgram.statementBytesC.lam0.costSpec P hL a)) 337 d.toList
    (fun w _ ↦ by
      rw [appCost_fn, List.nil_append, TreeProgram.statementBytesC.lam0.costEq P hL,
        List.length_nil]
      have := wordBytes_cost P (by includes) w
      omega)
  have h2 := flatten_map_cost P hP 8 wordBytes d.toList
    (fun w _ ↦ (Bounds.wordBytes_length w).le)
  simp only [Vector.length_toList] at h1 h2
  omega

theorem kToBytes_cost (hP : Includes P openingInputsAccC.lam0.costDeps) (k : K) :
    machineCost P openingInputsAccC.lam0.costIdx [encodeValue k] ≤ 360 := by
  rw [openingInputsAccC.lam0.costEq P hP]
  have := wordBytes_cost P (by includes) k.lane
  omega

theorem climbInputsAccC_cost (hP : Includes P climbInputsAccC.costDeps) (st : KeccakState) :
    ∀ (node : Digest) (q : ℕ) (path : List Digest) (acc : List Bytes), q < 2 ^ 64 →
      machineCost P climbInputsAccC.costIdx
          [encodeValue st, encodeValue node, encodeValue q, encodeValue path, encodeValue acc] ≤
        path.length * (keccakBlockBudget + 5000) + 10
  | _, _, [], _, _ => by rw [climbInputsAccC.costEq_nil P hP]; omega
  | node, q, s :: ss, acc, hq => by
    rw [climbInputsAccC.costEq_cons P hP, limbs_of_lt hq, limbs_of_lt (by omega : q % 2 < 2 ^ 64)]
    have d1 := digestBytes_cost' P (by includes) (by includes) (by includes) node
    have d2 := digestBytes_cost' P (by includes) (by includes) (by includes) s
    have a1 := append_cost P (by includes) (digestBytes node) (digestBytes s)
    have a2 := append_cost P (by includes) (digestBytes s) (digestBytes node)
    rw [length_digestBytes'] at a1 a2
    have hk : ∀ inp : Bytes, inp.length = 64 →
        machineCost P keyedDigestC.costIdx [encodeValue st, encodeValue inp] ≤
          keccakBlockBudget + 38 := by
      intro inp hlen
      have := keyedDigestC_cost P (by includes) st inp
      rw [hlen] at this
      omega
    have hlen1 : (digestBytes node ++ digestBytes s).length = 64 := by
      simp [length_digestBytes']
    have hlen2 : (digestBytes s ++ digestBytes node).length = 64 := by
      simp [length_digestBytes']
    have hk1 := hk _ hlen1
    have hk2 := hk _ hlen2
    simp only [List.length_cons, Vector.size_toArray]
    have e : (ss.length + 1) * (keccakBlockBudget + 5000) =
        ss.length * (keccakBlockBudget + 5000) + (keccakBlockBudget + 5000) := by ring
    split
    · have ih := climbInputsAccC_cost hP st (keyedDigest st (digestBytes node ++ digestBytes s))
        (q / 2) ss acc (by omega)
      omega
    · have ih := climbInputsAccC_cost hP st (keyedDigest st (digestBytes s ++ digestBytes node))
        (q / 2) ss acc (by omega)
      omega

theorem openingInputsAccC_cost (hP : Includes P openingInputsAccC.costDeps) (st : KeccakState)
    (o : Opening) (acc : List Bytes) (hl : o.leaf.length ≤ 64) (hp : o.path.length ≤ 32)
    (hq : o.leafIndex < 2 ^ 64) :
    machineCost P openingInputsAccC.costIdx [encodeValue st, encodeValue o, encodeValue acc] ≤
      36 * keccakBlockBudget + 250000 := by
  rw [openingInputsAccC.costEq P hP]
  have hm := map_cost P (by includes) _ (.closure openingInputsAccC.lam0.costIdx [])
    (fun k ↦ RunsApp.of_spec (openingInputsAccC.lam0.costSpec P (by includes) k)) 361 o.leaf
    (fun k _ ↦ by
      rw [appCost_fn, List.nil_append, List.length_nil]
      have := kToBytes_cost P (by includes) k
      omega)
  have hf := flatten_map_cost P (by includes) 8 K.toBytes o.leaf
    (fun k _ ↦ by simp [K.toBytes])
  have hlen : (o.leaf.flatMap K.toBytes).length = 8 * o.leaf.length := by
    simp [List.length_flatMap, length_K_toBytes', Nat.mul_comm]
  have hkd := keyedDigestC_cost P (by includes) st (o.leaf.flatMap K.toBytes)
  have hblk : (o.leaf.flatMap K.toBytes).length / 136 + 1 ≤ 4 := by omega
  have hkd' : machineCost P keyedDigestC.costIdx
      [encodeValue st, encodeValue (o.leaf.flatMap K.toBytes)] ≤ 4 * keccakBlockBudget + 38 := by
    have := Nat.mul_le_mul_right keccakBlockBudget hblk
    omega
  have hc := climbInputsAccC_cost P (by includes) st
    (keyedDigest st (o.leaf.flatMap K.toBytes)) o.leafIndex o.path acc hq
  have hc' : o.path.length * (keccakBlockBudget + 5000) ≤ 32 * (keccakBlockBudget + 5000) :=
    Nat.mul_le_mul_right _ hp
  have he : 32 * (keccakBlockBudget + 5000) = 32 * keccakBlockBudget + 160000 := by ring
  clear hkd hblk
  generalize keccakBlockBudget = KB at hkd' hc hc' he ⊢
  omega

theorem phaseInputsAccC_cost (hP : Includes P phaseInputsAccC.costDeps) (st : KeccakState) :
    ∀ (os : List Opening) (acc : List Bytes),
      (∀ o ∈ os, o.leaf.length ≤ 64 ∧ o.path.length ≤ 32 ∧ o.leafIndex < 2 ^ 64) →
      machineCost P phaseInputsAccC.costIdx [encodeValue st, encodeValue os, encodeValue acc] ≤
        os.length * (36 * keccakBlockBudget + 250100) + 10
  | [], _, _ => by rw [phaseInputsAccC.costEq_nil P hP]; omega
  | o :: os, acc, ho => by
    rw [phaseInputsAccC.costEq_cons P hP]
    obtain ⟨h1, h2, h3⟩ := ho o List.mem_cons_self
    have hc1 := openingInputsAccC_cost P (by includes) st o (phaseInputsAcc st os acc) h1 h2 h3
    have hc2 := phaseInputsAccC_cost hP st os acc fun x hx ↦ ho x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons]
    generalize keccakBlockBudget = KB at hc1 hc2 ⊢
    have e : (os.length + 1) * (36 * KB + 250100) =
        os.length * (36 * KB + 250100) + (36 * KB + 250100) := by ring
    omega

theorem phasesInputsAccC_cost (hP : Includes P phasesInputsAccC.costDeps) (st : KeccakState) :
    ∀ (phs : List (List Opening)) (acc : List Bytes),
      (∀ ph ∈ phs, ph.length ≤ 256 ∧
        ∀ o ∈ ph, o.leaf.length ≤ 64 ∧ o.path.length ≤ 32 ∧ o.leafIndex < 2 ^ 64) →
      machineCost P phasesInputsAccC.costIdx [encodeValue st, encodeValue phs, encodeValue acc] ≤
        phs.length * (256 * (36 * keccakBlockBudget + 250100) + 100) + 10
  | [], _, _ => by rw [phasesInputsAccC.costEq_nil P hP]; omega
  | ph :: phs, acc, hph => by
    rw [phasesInputsAccC.costEq_cons P hP]
    obtain ⟨hl, ho⟩ := hph ph List.mem_cons_self
    have hc1 := phaseInputsAccC_cost P (by includes) st ph (phasesInputsAcc st phs acc) ho
    have hc1' : ph.length * (36 * keccakBlockBudget + 250100) ≤
        256 * (36 * keccakBlockBudget + 250100) := Nat.mul_le_mul_right _ hl
    have hc1'' : machineCost P phaseInputsAccC.costIdx
        [encodeValue st, encodeValue ph, encodeValue (phasesInputsAcc st phs acc)] ≤
        256 * (36 * keccakBlockBudget + 250100) + 10 :=
      hc1.trans (Nat.add_le_add_right hc1' 10)
    clear hc1 hc1'
    have hc2 := phasesInputsAccC_cost hP st phs acc fun x hx ↦ hph x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    set M := 256 * (36 * keccakBlockBudget + 250100)
    set K := phs.length * (M + 100)
    clear_value M K
    omega

/-- **One proof's opening inputs**: at most `60000000000 + openingLimbSum π`. -/
theorem proofInputsAccC_cost (hP : Includes P proofInputsAccC.costDeps) (st : KeccakState)
    (π : Proof) (acc : List Bytes) :
    machineCost P proofInputsAccC.costIdx [encodeValue st, encodeValue π, encodeValue acc] ≤
      60000000000 + openingLimbSum π := by
  rw [proofInputsAccC.costEq P hP]
  have hs := openingShapedFastC_cost P (by includes) π
  split
  · rename_i hsh
    rw [openingShapedFast_eq] at hsh
    simp only [openingShaped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsh
    have hp := phasesInputsAccC_cost P (by includes) st π.openings acc fun ph hph ↦
      ⟨(hsh.2 ph hph).1, fun o ho ↦
        ⟨((hsh.2 ph hph).2 o ho).1.1, ((hsh.2 ph hph).2 o ho).1.2,
          lt_of_lt_of_le ((hsh.2 ph hph).2 o ho).2 (by norm_num)⟩⟩
    have hp' : π.openings.length * (256 * (36 * keccakBlockBudget + 250100) + 100) ≤
        8 * (256 * (36 * keccakBlockBudget + 250100) + 100) := Nat.mul_le_mul_right _ hsh.1
    have hconst : 8 * (256 * (36 * keccakBlockBudget + 250100) + 100) ≤ 59900000000 := by
      unfold keccakBlockBudget; norm_num
    have hp'' : machineCost P phasesInputsAccC.costIdx
        [encodeValue st, encodeValue π.openings, encodeValue acc] ≤ 59900000010 :=
      hp.trans (Nat.add_le_add_right (hp'.trans hconst) 10)
    clear hp hp' hconst
    omega
  · omega

/-- **The opening inputs of a list of tree nodes**: at most `proofInputsNodePrice` per node plus
the sum of leaf-index limbs of any node exceeding `2048` (only the root in an extracted tree). -/
theorem treeProofInputsFromC_cost (hP : Includes P treeProofInputsFromC.costDeps)
    (st : KeccakState) :
    ∀ ns : List TreeNode,
      machineCost P treeProofInputsFromC.costIdx [encodeValue st, encodeValue ns] ≤
        ns.length * (60000000100 + 2048) +
          (ns.map fun n ↦ openingLimbSum n.proof - 2048).sum + 10
  | [] => by rw [treeProofInputsFromC.costEq_nil P hP]; omega
  | n :: ns => by
    rw [treeProofInputsFromC.costEq_cons P hP]
    have h1 := proofInputsAccC_cost P (by includes) st n.proof (treeProofInputsFrom st ns)
    have h2 := treeProofInputsFromC_cost hP st ns
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

end
end Recursion.ErasureTree

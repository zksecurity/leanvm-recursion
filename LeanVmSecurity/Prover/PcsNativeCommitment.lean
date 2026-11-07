/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeInduction

/-! Complete coefficient and oracle interpretations of native extension commitments. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 AdditiveNTT Bus

/-- Appended Boolean vertices place the first block in the low numeric bits. -/
theorem cubeIndex_append (lanes vars : Nat) (a : Whir.Cube lanes) (b : Whir.Cube vars) :
    LeanVmSecurity.Pcs.cubeIndex (lanes+vars) (Fin.addCases a b) =
      Protocol.Algebra.cubeIndex (LeanVmSecurity.Pcs.cubeIndex lanes a)
        (LeanVmSecurity.Pcs.cubeIndex vars b) := by
  apply LeanVmSecurity.Pcs.mask_injective
  rw [LeanVmSecurity.Pcs.mask_cubeIndex]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.addCases_left, LeanVmSecurity.Pcs.mask, Fin.val_castAdd,
      Protocol.Algebra.testBit_cubeIndex, j.isLt, ↓reduceIte]
    exact (congrFun (LeanVmSecurity.Pcs.mask_cubeIndex lanes a) j).symm
  · simp only [Fin.addCases_right, LeanVmSecurity.Pcs.mask, Fin.val_natAdd,
      Protocol.Algebra.testBit_cubeIndex, Nat.not_lt.mpr (Nat.le_add_right _ _),
      ↓reduceIte, Nat.add_sub_cancel_left]
    exact (congrFun (LeanVmSecurity.Pcs.mask_cubeIndex vars b) j).symm

/-- The extension encoder's complete input is exactly the driver's adjacent Boolean table. -/
theorem extensionInput_read (vars : Nat) (table : Array Scalar)
    (row : Fin (2^vars)) (lane : Fin 16) (c : Fin 3) :
    (BF64.Packed.read (extensionInput vars table)
      (finProdFinEquiv (row, (⟨3*lane.val+c.val, by have := lane.isLt; have := c.isLt; omega⟩ : Fin (3*16))))).toField =
      E.limb (table[lane.val+16*row.val]!).toField c := by
  rw [extensionInput, Packed.read_tabulate, CompStark.Pcs.mapLimb_toField]
  have address : (finProdFinEquiv (row, (⟨3*lane.val+c.val, by have := lane.isLt; have := c.isLt; omega⟩ : Fin (3*16)))).val =
      row.val*48+3*lane.val+c.val := by
    change 3*lane.val+c.val+48*row.val = _
    omega
  change E.limb (table[(finProdFinEquiv (row, (⟨3*lane.val+c.val, by have := lane.isLt; have := c.isLt; omega⟩ : Fin (3*16)))).val/3]!).toField
      ⟨(finProdFinEquiv (row, (⟨3*lane.val+c.val, by have := lane.isLt; have := c.isLt; omega⟩ : Fin (3*16)))).val%3, by omega⟩ = _
  have divide : (finProdFinEquiv (row, (⟨3*lane.val+c.val, by have := lane.isLt; have := c.isLt; omega⟩ : Fin (3*16)))).val/3 =
      lane.val+16*row.val := by rw [address]; omega
  have remainder : (finProdFinEquiv (row, (⟨3*lane.val+c.val, by have := lane.isLt; have := c.isLt; omega⟩ : Fin (3*16)))).val%3 = c.val := by
    rw [address]; omega
  have limbIndex : (⟨(finProdFinEquiv (row, (⟨3*lane.val+c.val, by have := lane.isLt; have := c.isLt; omega⟩ : Fin (3*16)))).val%3,
      by omega⟩ : Fin 3) = c := Fin.ext remainder
  exact congrArg₂ (fun (a : Nat) (d : Fin 3) => E.limb (table[a]!).toField d) divide limbIndex

/-- The complete native extension input has the adjacent Boolean coefficient interpretation. -/
theorem extensionInput_message (vars : Nat) (table : Array Scalar) :
    Encoding.message (vars := vars) (lanes := 4) (extensionInput vars table) =
      arrayTable (4+vars) table := by
  funext u
  let lane := LeanVmSecurity.Pcs.cubeIndex 4 (fun i => u (Fin.castAdd vars i))
  let row := LeanVmSecurity.Pcs.cubeIndex vars (fun i => u (Fin.natAdd 4 i))
  have vertex : Fin.addCases (fun i => u (Fin.castAdd vars i)) (fun i => u (Fin.natAdd 4 i)) = u := by
    funext i
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
      simp only [Fin.addCases_left, Fin.addCases_right]
  have index := cubeIndex_append 4 vars (fun i => u (Fin.castAdd vars i)) (fun i => u (Fin.natAdd 4 i))
  rw [vertex] at index
  apply E.ext
  intro c
  dsimp only [Encoding.message, E.limb, Packed.extensionLaneView]
  rw [CompPoly.Extension.Ext.coeff_ofFn]
  change (BF64.Packed.read (extensionInput vars table)
    (finProdFinEquiv (row, (⟨3*lane.val+c.val, by have := lane.isLt; have := c.isLt; omega⟩ : Fin (3*16))))).toField =
      E.limb (table[(LeanVmSecurity.Pcs.cubeIndex (4+vars) u).val]!).toField c
  have native := extensionInput_read vars table row lane c
  have numeric : (LeanVmSecurity.Pcs.cubeIndex (4+vars) u).val = lane.val+16*row.val :=
    congrArg Fin.val index
  exact native.trans (congrArg (fun i => E.limb (table[i]!).toField c) numeric.symm)

/-- The actual production extension input encodes the full mathematical successor oracle. -/
theorem extensionInput_encode (vars rate : Nat) (hd : vars+rate < 64)
    (plan : Bitsliced.Plan Packed.flatBasis (vars+rate) hd) (table : Array Scalar)
    (hn : 8*(2^(vars+rate)*64) < 4294967296) :
    Encoding.encode (vars := vars) (rate := rate) (lanes := 4) hd plan (by decide)
      (extensionInput vars table) hn =
      (LeanVmSecurity.Pcs.encoding vars rate hd.le).interleave (algebraMap K E)
        (arrayTable (4+vars) table) := by
  rw [Encoding.encode_refines, extensionInput_message]

/-- Every successful extension commitment retains the entire exact encoded word and its framed Merkle rows. -/
theorem commitExtension_refines (vars rate : Nat) (table : Array Scalar) (level : ExtensionLevel)
    (result : commitExtension vars rate table = .ok level) :
    ∃ hd : vars+rate < 64,
      ∃ encoded : BF64.Packed.Buffer (2^(vars+rate)*(3*16)),
        ∃ tree : CompStark.Keccak.Merkle.Subtree,
          level = ⟨vars, rate, encoded, tree⟩ ∧ table.size = 2^vars*16 ∧
          (fun x u => Packed.extensionLaneView encoded (LeanVmSecurity.Pcs.cubeIndex 4 u) x) =
            (LeanVmSecurity.Pcs.encoding vars rate hd.le).interleave (algebraMap K E)
              (arrayTable (4+vars) table) ∧
          CompStark.Keccak.Merkle.rowList tree.2.rows = (extensionCommitRows vars rate encoded).toList := by
  unfold commitExtension at result
  split at result
  · rename_i hd
    split at result
    · rename_i hn
      split at result
      · rename_i size
        let plan := Bitsliced.Plan.create Packed.flatBasis (vars+rate) hd
        let encoded := CompStark.Pcs.encodeExtensionRows hd plan 16 (by decide) (extensionInput vars table) hn
        change (CompStark.Keccak.Merkle.commit (extensionCommitRows vars rate encoded) >>=
          fun tree => Except.ok (⟨vars, rate, encoded, tree⟩ : ExtensionLevel)) = .ok level at result
        cases committed : CompStark.Keccak.Merkle.commit (extensionCommitRows vars rate encoded) with
        | error e => simp only [committed, bind, Except.bind, reduceCtorEq] at result
        | ok tree =>
          have returned : level = ⟨vars, rate, encoded, tree⟩ := by
            simpa only [committed, bind, Except.bind, Except.ok.injEq] using result.symm
          refine ⟨hd, encoded, tree, returned, size, ?_, CompStark.Keccak.Merkle.commit_rows _ _ committed⟩
          exact extensionInput_encode vars rate hd plan table hn
      · simp only [reduceCtorEq] at result
    · simp only [reduceCtorEq] at result
  · simp only [reduceCtorEq] at result

end LeanVmSecurity.Prover.PcsNative

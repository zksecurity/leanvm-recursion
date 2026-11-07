/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.RingSwitch
public import LeanVmSecurity.Instance.Ring

/-! Packed ring-switch preparation on the committed physical Keccak words. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Prover.RingSwitch
open LeanVmSecurity.Field

/-- Fold the packed words' sixty-four bit columns against one shared equality tensor. -/
def packedSlices {n : Nat} (packed : Vector K (2 ^ n)) (point : Fin n → E) : Vector E 64 :=
  (CompStark.Pcs.foldBits (packed.map BF64.Word.ofField)
    ((Pcs.sparseCubeWeights point).map BF64.WordExt3.ofField)).map BF64.WordExt3.toField

/-- Each packed fold is precisely the multilinear evaluation of the physical bit slice. -/
theorem packedSlices_eq {n : Nat} (packed : Vector K (2 ^ n)) (point : Fin n → E) (bit : Fin 64) :
    (packedSlices packed point)[bit] = Whir.mle (fun u =>
      ZMod.castHom (dvd_refl 2) E (Instance.wordBits (Instance.vectorTable packed u) bit)) point := by
  simp only [packedSlices, Fin.getElem_fin, Vector.getElem_map]
  have hfold := CompStark.Pcs.foldBits_refines (packed.map BF64.Word.ofField)
    ((Pcs.sparseCubeWeights point).map BF64.WordExt3.ofField) bit
  simp only [Fin.getElem_fin] at hfold
  rw [hfold]
  simp only [Vector.getElem_map, BF64.WordExt3.toField_ofField]
  rw [Whir.mle, ← (Pcs.cubeEquiv n).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  have lookup : (Pcs.sparseCubeWeights point)[i] = Whir.eqWeight point (Pcs.mask n i) := by
    simpa only [Pcs.cachedEqWeight, Equiv.symm_apply_apply, ← Pcs.cubeEquiv_apply] using
      congrFun (Pcs.cachedEqWeight_eq point) (Pcs.cubeEquiv n i)
  simp only [Fin.getElem_fin] at lookup
  rw [lookup]
  change _ = Whir.eqWeight point (Pcs.mask n i) *
    ZMod.castHom (dvd_refl 2) E
      (Instance.wordBits packed[((Pcs.cubeEquiv n).symm ((Pcs.cubeEquiv n) i)).val] bit)
  simp only [Equiv.symm_apply_apply]
  unfold Instance.wordBits
  change (if packed[i.val].toBitVec[bit.val] then _ else _) = _
  split <;> simp only [map_one, map_zero, mul_one, mul_zero]


/-- Prepare an actual physical ring statement, retaining the same point and packed bit order. -/
def preparePhysical (prog : Semantics.Program) (layout : Protocol.Layout)
    (stack : Whir.Table K (Instance.stackVars prog layout))
    (point : Fin (Instance.packs layout + 10) → E) :
    Protocol.RingSwitch.Statement (Instance.packs layout + 10) :=
  let slices := packedSlices (Instance.packedWords prog layout stack) point
  ⟨point, fun bit => slices[bit]⟩

/-- Physical packed preparation equals the layout's honest protocol statement. -/
theorem preparePhysical_eq (prog : Semantics.Program) (layout : Protocol.Layout)
    (stack : Whir.Table K (Instance.stackVars prog layout))
    (point : Fin (Instance.packs layout + 10) → E) :
    preparePhysical prog layout stack point = prepare (Instance.ring prog layout) stack point := by
  apply congrArg (Protocol.RingSwitch.Statement.mk point)
  funext bit
  change (packedSlices (Instance.packedWords prog layout stack) point)[bit] =
    Pcs.innerProduct (Pcs.cachedEqWeight point) ((Instance.ring prog layout).slices stack bit)
  rw [packedSlices_eq, Pcs.innerProduct_eq, Pcs.cachedEqWeight_eq]
  rfl

end LeanVmSecurity.Prover.RingSwitch

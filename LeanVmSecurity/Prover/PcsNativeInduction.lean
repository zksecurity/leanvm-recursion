/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeWeights

/-! Query-induced native weights and the mathematical additive encoding. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 2048
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 AdditiveNTT Bus

noncomputable local instance : Fintype Word := Fintype.ofFinite Word
local instance : Algebra (ZMod 2) K := ZMod.algebra K 2

/-- Equal ordered word bases give the same generic additive transform. -/
theorem word_ntt_congr (vars rate : Nat) (hd : vars+rate < 64)
    (beta gamma : Fin 64 → Word) [Fact (LinearIndependent (ZMod 2) beta)]
    [Fact (LinearIndependent (ZMod 2) gamma)] (same : beta = gamma)
    (source : Fin (2^vars) → Word) :
    computableAdditiveNTT (𝔽q := ZMod 2) beta hd source =
      computableAdditiveNTT (𝔽q := ZMod 2) gamma hd source := by
  subst gamma
  rfl

/-- The word NTT is exactly the protocol base-field encoding under its field isomorphism. -/
theorem base_ntt_refines (vars rate : Nat) (hd : vars+rate < 64)
    (source : Fin (2^vars) → Word) :
    (fun x => (computableAdditiveNTT (𝔽q := ZMod 2) Packed.flatBasis hd source x).toField) =
      (LeanVmSecurity.Pcs.encoding vars rate hd.le).encode (RingHom.id K)
        (fun u => (source (LeanVmSecurity.Pcs.cubeIndex vars u)).toField) := by
  let phi : K →+* Word := Word.ringEquiv.symm.toRingHom
  have basis : phi ∘ LeanVmSecurity.Pcs.basis = Packed.flatBasis := by
    funext i
    apply Word.toField_injective
    change (Word.ofField (LeanVmSecurity.Pcs.basis i)).toField = (Packed.flatBasis i).toField
    rw [Word.toField_ofField, Encoding.flatBasis_eq]
  let : Fact (LinearIndependent (ZMod 2) (phi ∘ LeanVmSecurity.Pcs.basis)) :=
    ⟨by rw [basis]; exact Packed.flatBasis_linearIndependent⟩
  have additive (a b : Word) : (a+b).toField = a.toField+b.toField :=
    Word.ringEquiv.map_add a b
  have scalar (a : K) (b : Word) : (phi a*b).toField = a*b.toField := by
    change Word.ringEquiv (Word.ringEquiv.symm a*b) = a*Word.ringEquiv b
    rw [map_mul, RingEquiv.apply_symm_apply]
  have transported := computableAdditiveNTT_project (F := ZMod 2)
    (β := LeanVmSecurity.Pcs.basis) phi Word.toField additive scalar hd source
  have native : (fun x => (computableAdditiveNTT (𝔽q := ZMod 2) Packed.flatBasis hd source x).toField) =
      computableAdditiveNTT (𝔽q := ZMod 2) LeanVmSecurity.Pcs.basis hd (fun i => (source i).toField) := by
    have basisChange := word_ntt_congr vars rate hd (phi ∘ LeanVmSecurity.Pcs.basis) Packed.flatBasis basis source
    exact (congrArg (fun transform => Word.toField ∘ transform) basisChange.symm).trans transported
  have interpreted := LeanVmSecurity.Pcs.computableAdditiveNTT_eq_encode (RingHom.id K)
    vars rate hd (fun u => (source (LeanVmSecurity.Pcs.cubeIndex vars u)).toField)
  have input : (fun i => (source (LeanVmSecurity.Pcs.cubeIndex vars (LeanVmSecurity.Pcs.mask vars i))).toField) =
      (fun i => (source i).toField) := by
    funext i
    rw [show LeanVmSecurity.Pcs.cubeIndex vars (LeanVmSecurity.Pcs.mask vars i) = i from
      (LeanVmSecurity.Pcs.cubeEquiv vars).symm_apply_apply i]
  rw [input] at interpreted
  exact native.trans interpreted

/-- Interpret one packed base-field lane as the protocol's Boolean coefficient table. -/
def packedTable (vars lanes : Nat) (a : BF64.Packed.Buffer (2^vars*lanes))
    (lane : Fin lanes) : Whir.Table K vars :=
  fun u => (Packed.laneView a lane (LeanVmSecurity.Pcs.cubeIndex vars u)).toField

/-- Every packed forward lane has the exact mathematical query value of its retained coefficients. -/
theorem packedForward_refines (vars rate : Nat) (hd : vars+rate < 64)
    (plan : Packed.FlatPlan (vars+rate) hd) (lanes : Nat)
    (a : BF64.Packed.Buffer (2^vars*lanes)) (lane : Fin lanes) (x : Fin (2^(vars+rate))) :
    (Packed.laneView (Packed.forward plan vars (by omega) lanes (Packed.tileRows vars rate lanes a)) lane x).toField =
      (LeanVmSecurity.Pcs.encoding vars rate hd.le).encode (RingHom.id K) (packedTable vars lanes a lane) x := by
  rw [Packed.laneView_encodeRows (F := ZMod 2) hd plan]
  exact congrFun (base_ntt_refines vars rate hd (Packed.laneView a lane)) x

/-- A packed coordinate vector is the Boolean delta table in its selected lane. -/
theorem packedTable_unit (vars lanes : Nat) (row : Fin (2^vars)) (source lane : Fin lanes) :
    packedTable vars lanes (CompStark.Pcs.unitRows _ (finProdFinEquiv (row, source))) lane =
      fun u => if u = LeanVmSecurity.Pcs.mask vars row ∧ lane = source then 1 else 0 := by
  funext u
  have row_eq : LeanVmSecurity.Pcs.cubeIndex vars u = row ↔ u = LeanVmSecurity.Pcs.mask vars row :=
    ((LeanVmSecurity.Pcs.cubeEquiv vars).symm.eq_symm_apply).symm
  have index_eq : finProdFinEquiv (LeanVmSecurity.Pcs.cubeIndex vars u, lane) =
      finProdFinEquiv (row, source) ↔ u = LeanVmSecurity.Pcs.mask vars row ∧ lane = source := by
    rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq, row_eq]
  simp only [packedTable, Packed.laneView, CompStark.Pcs.unitRows, Packed.read_tabulate, index_eq]
  split <;> rfl

/-- Encoding a packed coordinate vector gives exactly its mathematical encoding weight. -/
theorem packedForward_unit (vars rate : Nat) (hd : vars+rate < 64)
    (plan : Packed.FlatPlan (vars+rate) hd) (lanes : Nat)
    (row : Fin (2^vars)) (source lane : Fin lanes) (x : Fin (2^(vars+rate))) :
    (Packed.laneView (Packed.forward plan vars (by omega) lanes (Packed.tileRows vars rate lanes
      (CompStark.Pcs.unitRows _ (finProdFinEquiv (row, source))))) lane x).toField =
      if lane = source then (LeanVmSecurity.Pcs.encoding vars rate hd.le).weight x
        (LeanVmSecurity.Pcs.mask vars row) else 0 := by
  rw [packedForward_refines, packedTable_unit]
  unfold Whir.Encoding.encode
  by_cases same : lane = source
  · simp only [same, and_true, RingHom.id_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [same, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- Native induced base-field lanes are the ordered sum of the exact mathematical query weights. -/
theorem induceRows_weight (vars rate : Nat) (hd : vars+rate < 64)
    (plan : Packed.FlatPlan (vars+rate) hd) (lanes : Nat) {count : Nat}
    (positions : Vector (Fin (2^(vars+rate))) count) (values : Fin count → Fin lanes → Word)
    (row : Fin (2^vars)) (lane : Fin lanes) :
    (BF64.Packed.read (CompStark.Pcs.induceRows hd plan lanes positions values)
      (finProdFinEquiv (row, lane))).toField =
      ∑ q : Fin count, (LeanVmSecurity.Pcs.encoding vars rate hd.le).weight positions[q]
        (LeanVmSecurity.Pcs.mask vars row) * (values q lane).toField := by
  rw [CompStark.Pcs.induceRows_coordinate]
  apply Finset.sum_congr rfl
  intro q _
  have term (c : Fin lanes) :
      (BF64.Packed.read
        (Packed.forward plan vars (by omega) lanes (Packed.tileRows vars rate lanes
          (CompStark.Pcs.unitRows _ (finProdFinEquiv (row, lane)))))
        ⟨positions[q].val*lanes+c.val, by
          have := positions[q].isLt; have := c.isLt; nlinarith⟩).toField * (values q c).toField =
        if c = lane then (LeanVmSecurity.Pcs.encoding vars rate hd.le).weight positions[q]
          (LeanVmSecurity.Pcs.mask vars row) * (values q lane).toField else 0 := by
    have address : (⟨positions[q].val*lanes+c.val, by
        have := positions[q].isLt; have := c.isLt; nlinarith⟩ : Fin (2^(vars+rate)*lanes)) =
        finProdFinEquiv (positions[q], c) := by
      apply Fin.ext
      change positions[q].val*lanes+c.val = c.val+lanes*positions[q].val
      ac_rfl
    rw [address]
    change (Packed.laneView _ c positions[q]).toField * (values q c).toField = _
    rw [packedForward_unit]
    by_cases same : c = lane
    · simp only [same, ↓reduceIte]
    · simp only [same, ↓reduceIte, zero_mul]
  simp only [term, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Each extension limb is a linear functional over the committed base field. -/
def limbLinear (lane : Fin 3) : E →ₗ[K] K where
  toFun := fun x => x.limb lane
  map_add' := fun a b => CompPoly.Extension.Ext.coeff_add a b lane
  map_smul' := fun a b => CompPoly.Extension.Ext.coeff_smul a b lane

/-- Reassemble three packed base-field lanes into their extension-field coefficients. -/
def extensionRows (vars : Nat) (weight : BF64.Packed.Buffer (2^vars*3)) : Array Scalar :=
  Array.ofFn fun i : Fin (2^vars) =>
    ⟨BF64.Packed.read weight ⟨i.val*3, by have := i.isLt; omega⟩,
      BF64.Packed.read weight ⟨i.val*3+1, by have := i.isLt; omega⟩,
      BF64.Packed.read weight ⟨i.val*3+2, by have := i.isLt; omega⟩⟩

/-- Assembling induced limbs gives the exact extension-valued weighted encoding tensor. -/
theorem extensionRows_weight (vars rate : Nat) (hd : vars+rate < 64)
    (plan : Packed.FlatPlan (vars+rate) hd) {count : Nat}
    (positions : Vector (Fin (2^(vars+rate))) count) (scales : Fin count → Scalar) :
    arrayTable vars (extensionRows vars (CompStark.Pcs.induceRows hd plan 3 positions
      (fun i c => CompStark.Pcs.mapLimb (scales i) c))) =
      fun u => ∑ q : Fin count, (LeanVmSecurity.Pcs.encoding vars rate hd.le).weight positions[q] u •
        (scales q).toField := by
  funext u
  apply E.ext
  intro lane
  let row := LeanVmSecurity.Pcs.cubeIndex vars u
  have coordinate := induceRows_weight vars rate hd plan 3 positions
    (fun i c => CompStark.Pcs.mapLimb (scales i) c) row lane
  have inverse : LeanVmSecurity.Pcs.mask vars row = u :=
    (LeanVmSecurity.Pcs.cubeEquiv vars).apply_symm_apply u
  rw [inverse] at coordinate
  have assembly (weight : BF64.Packed.Buffer (2^vars*3)) :
      (arrayTable vars (extensionRows vars weight) u).limb lane =
        (BF64.Packed.read weight (finProdFinEquiv (row, lane))).toField := by
    have address : finProdFinEquiv (row, lane) =
        (⟨row.val*3+lane.val, by have := row.isLt; have := lane.isLt; omega⟩ : Fin (2^vars*3)) := by
      apply Fin.ext
      change lane.val+3*row.val = row.val*3+lane.val
      omega
    rw [address]
    unfold arrayTable extensionRows
    rw [getElem!_pos _ row.val (by simpa only [Array.size_ofFn] using row.isLt), Array.getElem_ofFn]
    fin_cases lane <;> rfl
  rw [assembly]
  change _ = limbLinear lane (∑ q : Fin count, _)
  rw [map_sum]
  simp only [LinearMap.map_smul, limbLinear, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul, coordinate, CompStark.Pcs.mapLimb_toField]

/-- The native query induction succeeds and returns the complete geometric encoding weight. -/
theorem induce_refines (vars rate : Nat) (hd : vars+rate < 64)
    (positions : Array Nat) (lambda : Scalar) :
    ∃ weight, induce vars rate positions lambda = .ok weight ∧ weight.size = 2^vars ∧
      arrayTable vars weight = fun u => ∑ q : Fin positions.size,
        (LeanVmSecurity.Pcs.encoding vars rate hd.le).weight
          ⟨positions[q.val]! % 2^(vars+rate), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ u •
          lambda.toField^q.val := by
  let plan := (Bitsliced.Plan.create Packed.flatBasis (vars+rate) hd).toPacked
  let xs := Vector.ofFn (fun i : Fin positions.size =>
    (⟨positions[i.val]! % 2^(vars+rate), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^(vars+rate))))
  let scales := powers lambda positions.size
  let weight := extensionRows vars (CompStark.Pcs.induceRows hd plan 3 xs
    (fun i c => CompStark.Pcs.mapLimb scales[i.val]! c))
  refine ⟨weight, ?_, Array.size_ofFn, ?_⟩
  · simp only [induce, hd, ↓reduceDIte, Except.pure, pure]
    rfl
  · rw [extensionRows_weight]
    funext u
    apply Finset.sum_congr rfl
    intro q _
    rw [show scales[q.val]!.toField = lambda.toField^q.val from powers_refines lambda positions.size q]
    simp only [xs, Fin.getElem_fin, Vector.getElem_ofFn]

/-- The native query tensor is the exact WHIR batch, with repeated positions kept in order. -/
theorem induce_batch (vars rate : Nat) (hd : vars+rate < 64)
    (positions : Array Nat) (lambda : Scalar) (table : Whir.Table E vars) :
    ∃ weight, induce vars rate positions lambda = .ok weight ∧ weight.size = 2^vars ∧
      arrayTable vars weight =
        (Whir.batch (Pcs.encodingClaims (LeanVmSecurity.Pcs.encoding vars rate hd.le) table
          (fun q : Fin positions.size =>
            ⟨positions[q.val]! % 2^(vars+rate), Nat.mod_lt _ (Nat.two_pow_pos _)⟩))
          lambda.toField).weight := by
  obtain ⟨weight, result, size, interpreted⟩ := induce_refines vars rate hd positions lambda
  refine ⟨weight, result, size, ?_⟩
  rw [interpreted, Pcs.encodingClaims, batch_ofFn_weight]
  funext u
  apply Finset.sum_congr rfl
  intro q _
  rw [Algebra.smul_def, mul_comm]
  rfl

end LeanVmSecurity.Prover.PcsNative

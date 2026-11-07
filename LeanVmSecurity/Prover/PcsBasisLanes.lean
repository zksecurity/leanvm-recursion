/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeBlocks
public import CompStark.Pcs.BasisColumn

/-! Matrix invariants for the production projected lane driver. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus CompStark.Pcs
attribute [local irreducible] WordExt3.toField Word.toField

/-- Interpret one term of a retained row-major lane matrix. -/
def laneMatrix (lanes terms : Nat) (values : Array Scalar) (t : Fin terms) : Whir.Table E lanes :=
  fun l => values[(LeanVmSecurity.Pcs.cubeIndex lanes l).val*terms+t.val]!.toField

/-- Interpret retained compact columns in physical low-column order. -/
def columnKernels {vars terms : Nat} (columns : Vector (BasisColumn (2^vars)) terms) :
    Fin terms → Whir.Table E vars :=
  fun t x => columns[t].expand[LeanVmSecurity.Pcs.cubeIndex vars x].toField

/-- A single matrix restriction is the witness component of the certified pair fold. -/
theorem foldMatrix_eq (width : Nat) (values : Array Scalar) (r : Scalar) :
    foldMatrix width values r = (fold values #[] width r).1 := rfl

/-- A complete matrix restriction retains one row per remaining lane. -/
theorem foldMatrix_size (lanes terms : Nat) (values : Array Scalar) (r : Scalar)
    (positive : 0 < terms) (size : values.size = 2^(lanes+1)*terms) :
    (foldMatrix terms values r).size = 2^lanes*terms := by
  simp only [foldMatrix, Vector.size_toArray, size, pow_succ]
  congr 1
  rw [Nat.mul_assoc, Nat.mul_div_cancel _ (by omega : 0 < 2*terms)]

/-- Both small lane matrices restrict by the same affine challenge as the honest strategy. -/
theorem laneMatrix_fold (lanes terms : Nat) (values : Array Scalar) (r : Scalar)
    (positive : 0 < terms) (size : values.size = 2^(lanes+1)*terms) (t : Fin terms) :
    laneMatrix lanes terms (foldMatrix terms values r) t =
      Whir.foldMessageOne (lanes := lanes) (vars := 0) (laneMatrix (lanes+1) terms values t) r.toField := by
  have rows : values.size/(2*terms) = 2^lanes := by
    rw [size, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel _ (by omega : 0 < 2*terms)]
  funext l
  let row := LeanVmSecurity.Pcs.cubeIndex lanes l
  have valid : row.val*terms+t.val < values.size/(2*terms)*terms := by
    rw [rows]
    have := row.isLt
    have := t.isLt
    nlinarith
  have step := fold_table values #[] terms r ⟨row.val*terms+t.val, valid⟩
  rw [foldMatrix_eq]
  change (fold values #[] terms r).1[row.val*terms+t.val]!.toField = _
  rw [step]
  have quotient : (row.val*terms+t.val)/terms = row.val := by
    rw [Nat.mul_comm row.val, Nat.mul_add_div positive, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
  have remainder : (row.val*terms+t.val)%terms = t.val := Nat.mul_add_mod_of_lt t.isLt
  simp only [quotient, remainder, Whir.foldMessageOne_apply, Whir.castTable, Nat.add_zero,
    basis_lane_cons, laneMatrix, cubeIndex_cons, Bool.toNat_false, Bool.toNat_true, Nat.zero_add]
  simp only [row, Nat.add_comm]

/-- Numeric lane matrices agree with CompStark's certified vector interpretation. -/
theorem laneMatrix_vector (lanes terms : Nat) (values : Array Scalar) (t : Fin terms) :
    basisLaneTable ((Vector.ofFn fun i : Fin (2^lanes*terms) => values[i.val]!).map
      WordExt3.toField) t = laneMatrix lanes terms values t := by
  funext l
  simp only [basisLaneTable, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn,
    basisAddress, laneMatrix]
  rfl

/-- Native projected matrix messages retain both honest lane coefficients. -/
theorem laneMatrix_quadratic (lanes terms : Nat) (a p : Array Scalar)
    (positive : 0 < terms) (size : p.size = 2^(lanes+1)*terms) :
    quadratic p a terms =
      (∑ t : Fin terms, (honestRound (vars := 0)
        (laneMatrix (lanes+1) terms a t) (laneMatrix (lanes+1) terms p t)).1,
        fun i => ∑ t : Fin terms, (honestRound (vars := 0)
          (laneMatrix (lanes+1) terms a t) (laneMatrix (lanes+1) terms p t)).2 i) := by
  let av : Vector Scalar (2^(lanes+1)*terms) := Vector.ofFn fun i => a[i.val]!
  let pv : Vector Scalar (2^(lanes+1)*terms) := Vector.ofFn fun i => p[i.val]!
  have rows : p.size/(2*terms) = 2^lanes := by
    rw [size, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel _ (by omega : 0 < 2*terms)]
  have same : round p a terms = (basisRound lanes terms av pv).toArray := by
    unfold round basisRound
    rw [rows]
    dsimp only
    apply congrArg Vector.toArray
    apply congrArg₂ (roundCoefficients (2^lanes) terms) <;>
      apply Vector.ext <;> intro i hi <;>
      simp only [Vector.getElem_ofFn, Vector.getElem_cast, av, pv]
  have message := basisRound_refines lanes terms av pv
  unfold quadratic
  rw [same, getElem!_pos _ 0 (by simp only [Vector.size_toArray]; decide),
    getElem!_pos _ 1 (by simp only [Vector.size_toArray]; decide)]
  simpa only [Vector.getElem_toArray, laneMatrix_vector, av, pv, Nat.add_zero] using message

/-- The two projected matrices author exactly the full factored witness/weight message. -/
theorem projected_round (lanes vars terms : Nat) (a p table weight : Array Scalar)
    (columns : Vector (BasisColumn (2^vars)) terms)
    (positive : 0 < terms) (pSize : p.size = 2^(lanes+1)*terms)
    (tableSize : table.size = 2^((lanes+1)+vars))
    (projection : laneMatrix (lanes+1) terms p =
      basisProjection (blockedTable (lanes+1) vars table) (columnKernels columns))
    (factorization : blockedTable (lanes+1) vars weight =
      basisWeight (laneMatrix (lanes+1) terms a) (columnKernels columns)) :
    quadratic p a terms = quadratic table weight (2^vars) := by
  rw [laneMatrix_quadratic lanes terms a p positive pSize, projection,
    ← basis_honestRound, blocked_round lanes vars table weight tableSize, factorization]

/-- Numeric lane-major enumeration recovers the complete physical array address. -/
theorem blockedTable_numeric (lanes vars : Nat) (values : Array Scalar)
    (i : Fin (2^lanes*2^vars)) :
    blockedTable lanes vars values ((blockedEquiv lanes vars) i) = values[i.val]!.toField := by
  unfold blockedTable
  rw [← blockedEquiv_symm_val, Equiv.symm_apply_apply]

/-- Complete lane-major field interpretations determine every retained native word. -/
theorem blockedTable_injective (lanes vars : Nat) (a b : Array Scalar)
    (aSize : a.size = 2^(lanes+vars)) (bSize : b.size = 2^(lanes+vars))
    (same : blockedTable lanes vars a = blockedTable lanes vars b) : a = b := by
  apply Array.ext (aSize.trans bSize.symm)
  intro i ha hb
  apply WordExt3.toField_injective
  have valid : i < 2^lanes*2^vars := by rw [← pow_add, ← aSize]; exact ha
  have value := congrFun same ((blockedEquiv lanes vars) ⟨i, valid⟩)
  simpa only [blockedTable_numeric, getElem!_pos a i ha, getElem!_pos b i hb] using value

/-- Final compact lifting is exactly the contraction of the single remaining lane row. -/
theorem liftColumns_weight (vars terms : Nat) (a : Array Scalar)
    (columns : Vector (BasisColumn (2^vars)) terms) :
    blockedTable 0 vars (liftColumns (2^vars) terms
      (Vector.ofFn fun i => a[i.val]!) columns).toArray =
      basisWeight (laneMatrix 0 terms a) (columnKernels columns) := by
  funext u
  have empty : (LeanVmSecurity.Pcs.cubeIndex 0 (fun i => u (Fin.castAdd vars i))).val = 0 := by
    have bound := (LeanVmSecurity.Pcs.cubeIndex 0 (fun i => u (Fin.castAdd vars i))).isLt
    simpa only [pow_zero, Nat.lt_one_iff] using bound
  simp only [blockedTable, empty, Nat.zero_mul, Nat.zero_add, basisWeight, laneMatrix,
    columnKernels]
  rw [getElem!_pos _ _ (by
    simp only [Vector.size_toArray]
    exact (LeanVmSecurity.Pcs.cubeIndex vars (fun i => u (Fin.natAdd 0 i))).isLt)]
  simp only [Vector.getElem_toArray]
  rw [liftColumns_eq]
  simpa only [Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map] using
    (liftBasis_refines (2^vars) terms (Vector.ofFn fun i => a[i.val]!)
      (columns.map BasisColumn.expand)
      (LeanVmSecurity.Pcs.cubeIndex vars (fun i => u (Fin.natAdd 0 i))))

/-- Equality of the two interpreted coefficients determines the authored native pair. -/
theorem round_eq_of_quadratic (a b c d : Array Scalar) (x y : Nat)
    (same : quadratic a b x = quadratic c d y) : round a b x = round c d y := by
  apply Array.ext (by simp only [round, Vector.size_toArray])
  intro i hi hj
  have cases : i = 0 ∨ i = 1 := by
    simp only [round, Vector.size_toArray] at hi
    omega
  apply WordExt3.toField_injective
  rw [← getElem!_pos _ i hi, ← getElem!_pos _ i hj]
  rcases cases with rfl | rfl
  · exact congrArg Prod.fst same
  · exact congrFun (congrArg Prod.snd same) 0

/-- Writing an empty continuation leaves the complete native writer unchanged. -/
theorem writeAll_empty (writer : Keccak.Writer) : writer.writeAll #[] = writer := rfl

/-- The projected driver retains the exact witness, weight, stream, challenges and duplex state. -/
theorem basisAdvance_refines {vars terms : Nat}
    (columns : Vector (BasisColumn (2^vars)) terms) (positive : 0 < terms)
    (count : Nat) (a p table weight : Array Scalar) (writer : Keccak.Writer)
    (aSize : a.size = 2^count*terms) (pSize : p.size = 2^count*terms)
    (tableSize : table.size = 2^(count+vars)) (weightSize : weight.size = 2^(count+vars))
    (projection : laneMatrix count terms p =
      basisProjection (blockedTable count vars table) (columnKernels columns))
    (factorization : blockedTable count vars weight =
      basisWeight (laneMatrix count terms a) (columnKernels columns)) :
    basisAdvance columns count a p table writer =
      let result := advance (2^vars) (fun _ _ => #[]) count ⟨table, weight, writer⟩
      (result.table, result.weight, result.writer) := by
  induction count generalizing a p table weight writer with
  | zero =>
    have lifted : (liftColumns (2^vars) terms (Vector.ofFn fun i => a[i.val]!) columns).toArray = weight := by
      apply blockedTable_injective 0 vars
      · simp only [Vector.size_toArray, Nat.zero_add]
      · exact weightSize
      · rw [liftColumns_weight, factorization]
    simp only [basisAdvance.eq_1, lifted, advance_zero]
  | succ count ih =>
    let r := writer.sample.1
    let nextWriter := writer.sample.2
    let a' := foldMatrix terms a r
    let p' := foldMatrix terms p r
    let table' := foldMatrix (2^vars) table r
    let weight' := (fold table weight (2^vars) r).2
    have aSize' : a'.size = 2^count*terms := foldMatrix_size count terms a r positive aSize
    have pSize' : p'.size = 2^count*terms := foldMatrix_size count terms p r positive pSize
    have tableSize' : table'.size = 2^(count+vars) := by
      rw [pow_add] at tableSize ⊢
      exact foldMatrix_size count (2^vars) table r (Nat.two_pow_pos vars) tableSize
    have weightSize' : weight'.size = 2^(count+vars) := by
      simp only [weight', fold, Vector.size_toArray, blocked_rows count vars table tableSize, pow_add]
    have projection' : laneMatrix count terms p' =
        basisProjection (blockedTable count vars table') (columnKernels columns) := by
      have folded := funext (laneMatrix_fold count terms p r positive pSize)
      rw [folded, projection, ← basisProjection_fold]
      rw [show table' = (fold table weight (2^vars) r).1 from rfl,
        blocked_fold_table count vars table weight tableSize]
    have factorization' : blockedTable count vars weight' =
        basisWeight (laneMatrix count terms a') (columnKernels columns) := by
      rw [blocked_fold_weight count vars table weight tableSize, factorization, basisWeight_fold]
      congr 1
      funext t
      exact (laneMatrix_fold count terms a r positive aSize t).symm
    have message : (if count = 0 then nextWriter else nextWriter.writeAll (round p' a' terms)) =
        nextWriter.writeAll (if count = 0 then #[] else round table' weight' (2^vars)) := by
      cases count with
      | zero => simp only [ite_true, writeAll_empty]
      | succ remaining =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
        rw [round_eq_of_quadratic p' a' table' weight' terms (2^vars)
          (projected_round remaining vars terms a' p' table' weight' columns positive
            pSize' tableSize' projection' factorization')]
    rw [basisAdvance.eq_2, advance_succ]
    change basisAdvance columns count a' p' table'
        (if count = 0 then nextWriter else nextWriter.writeAll (round p' a' terms)) =
      let result := advance (2^vars) (fun _ _ => #[]) count
        ⟨table', weight', nextWriter.writeAll (if count = 0 then #[] else round table' weight' (2^vars))⟩
      (result.table, result.weight, result.writer)
    rw [message]
    exact ih a' p' table' weight' _ aSize' pSize' tableSize' weightSize' projection' factorization'

/-- A block's final continuation may be authored once after its last native fold. -/
theorem advance_delayed (width : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar)
    (count : Nat) (state : FoldState) :
    advance width boundary (count+1) state =
      let result := advance width (fun _ _ => #[]) (count+1) state
      ⟨result.table, result.weight, result.writer.writeAll (boundary result.table result.weight)⟩ := by
  induction count generalizing state with
  | zero => simp only [advance_succ, advance_zero, nextFold, ite_true, writeAll_empty]
  | succ count ih =>
    have next : nextFold width boundary (count+1) state =
        nextFold width (fun _ _ => #[]) (count+1) state := by
      simp only [nextFold, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
    change advance width boundary (count+1) (nextFold width boundary (count+1) state) =
      let result := advance width (fun _ _ => #[]) (count+1)
        (nextFold width (fun _ _ => #[]) (count+1) state)
      ⟨result.table, result.weight, result.writer.writeAll (boundary result.table result.weight)⟩
    rw [next]
    exact ih _

/-- Factored six-lane execution is equal to the complete dense block, including its residual introduction. -/
theorem factoredLaneRounds_refines {vars : Nat} (basis : OpeningBasis vars)
    (weight : Array Scalar) (writer : Keccak.Writer) (positive : 0 < basis.terms)
    (aSize : basis.coefficients.size = 2^6*basis.terms)
    (pSize : basis.projections.size = 2^6*basis.terms)
    (tableSize : basis.table.size = 2^(6+vars)) (weightSize : weight.size = 2^(6+vars))
    (projection : laneMatrix 6 basis.terms basis.projections =
      basisProjection (blockedTable 6 vars basis.table) (columnKernels basis.columns))
    (factorization : blockedTable 6 vars weight =
      basisWeight (laneMatrix 6 basis.terms basis.coefficients) (columnKernels basis.columns)) :
    factoredLaneRounds basis writer =
      let result := advance (2^vars) (fun t w => round t w 1) 6
        ⟨basis.table, weight, writer.writeAll (round basis.table weight (2^vars))⟩
      (result.table, result.weight, result.writer) := by
  have first := round_eq_of_quadratic basis.projections basis.coefficients basis.table weight
    basis.terms (2^vars) (projected_round 5 vars basis.terms basis.coefficients basis.projections
      basis.table weight basis.columns positive pSize tableSize projection factorization)
  rw [factoredLaneRounds, first, basisAdvance_refines basis.columns positive 6
    basis.coefficients basis.projections basis.table weight _
    aSize pSize tableSize weightSize projection factorization]
  exact (congrArg (fun result : FoldState => (result.table, result.weight, result.writer))
    (advance_delayed (2^vars) (fun t w => round t w 1) 5
      ⟨basis.table, weight, writer.writeAll (round basis.table weight (2^vars))⟩)).symm

/-- Retaining a lane matrix as an array preserves its certified vector interpretation. -/
theorem laneMatrix_toArray (lanes terms : Nat) (values : Vector Scalar (2^lanes*terms))
    (t : Fin terms) : basisLaneTable (values.map WordExt3.toField) t =
      laneMatrix lanes terms values.toArray t := by
  funext l
  simp only [basisLaneTable, laneMatrix, Fin.getElem_fin, Vector.getElem_map]
  rw [getElem!_pos _ _ (by
    simpa only [Vector.size_toArray, basisAddress] using
      (basisAddress (LeanVmSecurity.Pcs.cubeIndex lanes l) t).isLt)]
  rfl

/-- Base words interpreted through the native embedding give the same lane-major witness. -/
theorem basisTable_base (lanes vars : Nat) (words : Vector Word (2^lanes*2^vars)) :
    basisTable (words.map fun x => (algebraMap BF64 BF64.Ext3) x.toField) =
      blockedTable lanes vars (words.map base).toArray := by
  funext u
  simp only [basisTable, blockedTable, Fin.getElem_fin, Vector.getElem_map]
  rw [getElem!_pos _ _ (by
    simpa only [Vector.size_toArray, basisAddress] using (basisAddress
      (LeanVmSecurity.Pcs.cubeIndex lanes (fun i => u (Fin.castAdd vars i)))
      (LeanVmSecurity.Pcs.cubeIndex vars (fun i => u (Fin.natAdd lanes i)))).isLt)]
  simp only [Vector.getElem_toArray, Vector.getElem_map, base_toField]
  rfl

/-- Compact production projection gives the exact witness-projection invariant of the lane driver. -/
theorem projectColumns_projection (lanes vars terms : Nat)
    (words : Vector Word (2^lanes*2^vars)) (columns : Vector (BasisColumn (2^vars)) terms) :
    laneMatrix lanes terms (projectColumns (2^lanes) (2^vars) terms words columns).toArray =
      basisProjection (blockedTable lanes vars (words.map base).toArray) (columnKernels columns) := by
  funext t
  rw [← laneMatrix_toArray, projectColumns_eq, projectBasis_table, basisTable_base]
  congr 1
  funext term x
  simp only [basisKernelTable, columnKernels, Fin.getElem_fin, Vector.getElem_map]
  rfl

/-- Constructing a row-major matrix from indexed cells preserves each lane and term. -/
theorem laneMatrix_initial_cells (terms : Nat) (f : Fin 64 → Fin terms → Scalar)
    (t : Fin terms) (l : Whir.Cube 6) :
    laneMatrix 6 terms (Vector.ofFn (fun i : Fin (64*terms) =>
      f i.divNat i.modNat)).toArray t l = (f (LeanVmSecurity.Pcs.cubeIndex 6 l) t).toField := by
  let row := LeanVmSecurity.Pcs.cubeIndex 6 l
  have positive : 0 < terms := by have := t.isLt; omega
  have bound : row.val*terms+t.val < 64*terms := (basisAddress row t).isLt
  have quotient : (row.val*terms+t.val)/terms = row.val := by
    rw [Nat.mul_comm row.val, Nat.mul_add_div positive, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
  have remainder : (row.val*terms+t.val)%terms = t.val := Nat.mul_add_mod_of_lt t.isLt
  dsimp only [row] at quotient remainder
  unfold laneMatrix
  rw [getElem!_pos _ _ (by simpa only [Vector.size_toArray] using bound)]
  simp only [Vector.getElem_toArray, Vector.getElem_ofFn, Fin.divNat, Fin.modNat,
    quotient, remainder]
  apply congrArg WordExt3.toField
  apply congrArg₂ f <;> exact Fin.ext rfl

end LeanVmSecurity.Prover.PcsNative

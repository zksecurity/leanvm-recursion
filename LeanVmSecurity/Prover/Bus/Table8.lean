/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.Endpoint
public import LeanVmSecurity.Prover.Bus.Packed8

/-! Factor-group traversal across eight transposed endpoint and slope lanes. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open CompStark.Sumcheck

/-- Advance eight quadratic lanes together after loading the group's four factor vectors. -/
@[specialize] def PackedColumns.groupBlock8
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (table : PackedColumns) (half : USize) (block : Nat) (g : USize) (state : Triple8) : Triple8 :=
  let left := 1+2*g
  let a := Scalar8.ofFn fun lane => table.getD (block*8+lane.val).toUSize left
  let b := Scalar8.ofFn fun lane => table.getD ((block*8+lane.val).toUSize+half) left
  let inactive := Vector.ofFn fun lane => equal (a.get lane) zero && equal (b.get lane) zero
  let c := Scalar8.ofFn fun lane => if inactive[lane] then zero
    else table.getD (block*8+lane.val).toUSize (left+1)
  let d := Scalar8.ofFn fun lane => if inactive[lane] then zero
    else table.getD ((block*8+lane.val).toUSize+half) (left+1)
  Triple8.ofFn fun lane => if inactive[lane] then state.get lane
    else step (state.get lane) (a.get lane) (b.get lane) (c.get lane) (d.get lane)

/-- Traverse factor groups outside the eight row lanes. -/
@[specialize] def PackedColumns.rowBlock8With
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (table : PackedColumns) (count half : USize) (block : Nat) : Triple8 :=
  indexFold count (table.groupBlock8 step half block) 0
    (Triple8.ofFn fun lane => (table.getD (block*8+lane.val).toUSize 0,
      table.getD ((block*8+lane.val).toUSize+half) 0,zero))

/-- Each transposed lane follows precisely the scalar ordered factor-group traversal. -/
theorem PackedColumns.rowBlock8With_get
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (table : PackedColumns) (count half : USize) (block : Nat) (lane : Fin 8) :
    (table.rowBlock8With step count half block).get lane =
      table.rowNonzeroWith step count half (block*8+lane.val).toUSize := by
  unfold rowBlock8With rowNonzeroWith
  rw [indexFold_hom (fun state : Triple8 => state.get lane) count _
    (fun g p =>
      let left := 1+2*g
      let a := table.getD (block*8+lane.val).toUSize left
      let b := table.getD ((block*8+lane.val).toUSize+half) left
      if equal a zero && equal b zero then p
      else step p a b (table.getD (block*8+lane.val).toUSize (left+1))
        (table.getD ((block*8+lane.val).toUSize+half) (left+1))) (by
      intro g state
      simp only [groupBlock8,Triple8.get_ofFn,Scalar8.get_ofFn,Fin.getElem_fin,Vector.getElem_ofFn]
      split
      · rfl
      · simp_all only)]
  rw [Triple8.get_ofFn]

/-- A packed block's endpoint/slope accumulator and equality lanes. -/
structure TableMessage8 where
  /-- Three retained quadratic components across eight rows. -/
  rows : Triple8
  /-- One equality factor per row. -/
  weights : Scalar8

/-- Consume one lane of the selected-endpoint table message. -/
@[inline] def tableMessageLane8 (select : (Scalar × Scalar × Scalar) → Scalar)
    (packed : TableMessage8) (lane : Fin 8) (p : Scalar × Scalar) : Scalar × Scalar :=
  let row := packed.rows.get lane
  let w := packed.weights.get lane
  (add p.1 (mul w (select row)),add p.2 (mul w row.2.2))

/-- Accumulate selected endpoints and slopes from eight-row factor-group closures. -/
@[specialize] def PackedColumns.endpointRoundEightWith
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (select : (Scalar × Scalar × Scalar) → Scalar) (table : PackedColumns)
    (count : USize) (equality : ScalarBuffer) : Vector Scalar 2 :=
  let half := (table.height/2).toUSize
  let p := foldEightLoaded half.toNat
    (fun block => TableMessage8.mk (table.rowBlock8With step count half block)
      (Scalar8.ofFn fun lane => equality.getD (block*8+lane.val).toUSize zero))
    (tableMessageLane8 select) (zero,zero)
  #v[p.1,p.2]

/-- The block/group/lane loop preserves every selected endpoint and quadratic slope. -/
theorem PackedColumns.endpointRoundEightWith_eq
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (select : (Scalar × Scalar × Scalar) → Scalar) (table : PackedColumns)
    (count : USize) (equality : ScalarBuffer) :
    table.endpointRoundEightWith step select count equality =
      table.endpointRoundNonzeroWith step select count equality := by
  unfold endpointRoundEightWith endpointRoundNonzeroWith
  dsimp only
  apply congrArg (fun p : Scalar × Scalar => (#v[p.1,p.2] : Vector Scalar 2))
  have lanes : ∀ block lane (bound : block*8+lane.val < (table.height/2).toUSize.toNat) (p : Scalar × Scalar),
      tableMessageLane8 select ⟨table.rowBlock8With step count (table.height/2).toUSize block,
        Scalar8.ofFn (fun lane => equality.getD (block*8+lane.val).toUSize zero)⟩ lane p =
      (let row := table.rowNonzeroWith step count (table.height/2).toUSize (block*8+lane.val).toUSize
       let w := equality.getD (block*8+lane.val).toUSize zero
       (add p.1 (mul w (select row)),add p.2 (mul w row.2.2))) := by
    intro block lane bound p
    simp only [tableMessageLane8,rowBlock8With_get,Scalar8.get_ofFn]
  rw [foldEightLoaded_eq _ _ _ (fun p i =>
    let row := table.rowNonzeroWith step count (table.height/2).toUSize i.val.toUSize
    let w := equality.getD i.val.toUSize zero
    (add p.1 (mul w (select row)),add p.2 (mul w row.2.2))) lanes]
  rw [indexFold_zero]
  exact foldFinRange _ (fun p i =>
    let row := table.rowNonzeroWith step count (table.height/2).toUSize i.toUSize
    let w := equality.getD i.toUSize zero
    (add p.1 (mul w (select row)),add p.2 (mul w row.2.2))) _

/-- Select either endpoint branch outside the eight-row factor-group traversal. -/
def PackedColumns.endpointRoundEight (table : PackedColumns) (count : USize)
    (equality : ScalarBuffer) (atOne : Bool) : Vector Scalar 2 :=
  if atOne then table.endpointRoundEightWith endpointOneStep (fun p => p.2.1) count equality
  else table.endpointRoundEightWith endpointZeroStep (fun p => p.1) count equality

/-- Both packed branches preserve the complete scalar message. -/
theorem PackedColumns.endpointRoundEight_eq (table : PackedColumns) (count : USize)
    (equality : ScalarBuffer) (atOne : Bool) :
    table.endpointRoundEight count equality atOne = table.endpointRoundWords count equality atOne := by
  rw [endpointRoundWords_eq]
  cases atOne <;> exact endpointRoundEightWith_eq _ _ _ _ _

/-- Native table messages traverse factor columns across eight retained row lanes. -/
@[csimp] theorem PackedColumns.endpointRoundWords_code : @endpointRoundWords = @endpointRoundEight := by
  funext table count equality atOne
  exact (endpointRoundEight_eq table count equality atOne).symm

/-- Restrict each packed factor column from eight-lane output closures. -/
@[specialize] def PackedColumns.bindHighEightWith (f : Scalar → Scalar → Scalar)
    (table : PackedColumns) : PackedColumns :=
  ⟨table.height/2,table.width,
    table.columns.map (fun column => fillEight (table.height/2)
      (by have := table.heightBound; omega) fun block => Scalar8.ofFn fun lane =>
        if bound : block*8+lane.val < table.height/2 then
          let i := (block*8+lane.val).toUSize
          have hi : i.toNat < table.height/2 := by
            rw [USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)]; exact bound
          f (column.read i (by omega) table.heightBound)
            (column.read (i+(table.height/2).toUSize)
              (by rw [table.highIndex i hi]; omega) table.heightBound)
        else zero),
    by have := table.heightBound; omega,table.widthBound⟩

/-- Packed eight-lane restrictions preserve every factor-column byte. -/
theorem PackedColumns.bindHighEightWith_eq (f : Scalar → Scalar → Scalar) (table : PackedColumns) :
    table.bindHighEightWith f = table.bindHighWith f := by
  unfold bindHighEightWith bindHighWith
  congr 1
  apply congrArg (fun update => table.columns.map update)
  funext column
  apply fillEight_eq
  intro block lane bound
  rw [Scalar8.get_ofFn,dite_eq_left bound]

/-- One prepared challenge restricts all eight lanes of every active factor column. -/
def PackedColumns.bindHighEight (table : PackedColumns) (r : Prepared) : PackedColumns :=
  table.bindHighEightWith r.interpolate

/-- Native column restrictions consume complete transposed output closures. -/
@[csimp] theorem PackedColumns.bindHigh_code : @bindHigh = @bindHighEight := by
  funext table r
  exact (table.bindHighEightWith_eq r.interpolate).symm

end LeanVmSecurity.Prover.Bus

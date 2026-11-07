/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.PackedColumns
public import LeanVmSecurity.Prover.Fast.NativeExecute

/-! Two-point quadratic table messages and running-claim endpoint reconstruction. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open CompStark.Sumcheck
set_option backward.isDefEq.respectTransparency false

/-- Accumulate the low endpoint and quadratic slope, omitting the unused high product. -/
@[inline] def endpointZeroStep (p : Scalar × Scalar × Scalar) (a b c d : Scalar) :
    Scalar × Scalar × Scalar :=
  (add p.1 (mul a c), p.2.1, add p.2.2 (mul (add a b) (add c d)))

/-- Accumulate the high endpoint and quadratic slope, omitting the unused low product. -/
@[inline] def endpointOneStep (p : Scalar × Scalar × Scalar) (a b c d : Scalar) :
    Scalar × Scalar × Scalar :=
  (p.1, add p.2.1 (mul b d), add p.2.2 (mul (add a b) (add c d)))

/-- Accumulate one selected endpoint and the quadratic slope with native row indices. -/
@[specialize] def PackedColumns.endpointRoundWith
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (select : (Scalar × Scalar × Scalar) → Scalar) (table : PackedColumns)
    (count : USize) (equality : ScalarBuffer) : Vector Scalar 2 :=
  let half := (table.height / 2).toUSize
  let p := indexFold half (fun i p =>
    let row := table.rowWith step count half i
    let w := equality.getD i zero
    (add p.1 (mul w (select row)), add p.2 (mul w row.2.2))) 0 (zero, zero)
  #v[p.1, p.2]

/-- A zero equality coordinate selects the high endpoint; all other coordinates select the low one. -/
def PackedColumns.endpointRound (table : PackedColumns) (count : USize)
    (equality : ScalarBuffer) (atOne : Bool) : Vector Scalar 2 :=
  if atOne then table.endpointRoundWith endpointOneStep (fun p => p.2.1) count equality
  else table.endpointRoundWith endpointZeroStep (fun p => p.1) count equality

/-- Recover the omitted endpoint from the running claim and the waiting-table debt. -/
def endpointCubic (z claim waiting endpoint slope : Scalar) : Vector Scalar 3 :=
  let eqz := add one z
  let endpoints := if equal z zero then (add claim waiting, endpoint)
    else (endpoint, mul (add (add claim waiting) (mul eqz endpoint)) (Fast.Native.inverse z))
  let h2 := add (add (add (mul eqz slope) endpoints.1) endpoints.2) slope
  #v[mul eqz endpoints.1, h2, slope]

/-- Advance the scalar sumcheck claim by the cubic reconstructed from its three transmitted coefficients. -/
def evaluateCubic (claim : Scalar) (coeffs : Vector Scalar 3) (r : Scalar) : Scalar :=
  add coeffs[0] (mul r (add (add claim (add coeffs[1] coeffs[2]))
    (mul r (add coeffs[1] (mul r coeffs[2])))))

/-- Skip an inactive shared factor before loading the corresponding right-column pair. -/
@[specialize] def PackedColumns.rowNonzeroWith
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (table : PackedColumns) (count half i : USize) : Scalar × Scalar × Scalar :=
  let high := i + half
  indexFold count (fun g p =>
    let left := 1 + 2 * g
    let a := table.getD i left
    let b := table.getD high left
    if equal a zero && equal b zero then p
    else step p a b (table.getD i (left + 1)) (table.getD high (left + 1))) 0
    (table.getD i 0, table.getD high 0, zero)

/-- Omitting zero left factors preserves every ordered update that annihilates them. -/
theorem PackedColumns.rowNonzeroWith_eq
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (annihilates : ∀ p c d, step p zero zero c d = p)
    (table : PackedColumns) (count half i : USize) :
    table.rowNonzeroWith step count half i = table.rowWith step count half i := by
  unfold rowNonzeroWith rowWith
  apply congrArg (fun update : USize → (Scalar × Scalar × Scalar) → Scalar × Scalar × Scalar =>
    indexFold count update 0 (table.getD i 0, table.getD (i + half) 0, zero))
  funext g p
  dsimp only
  split
  · rename_i inactive
    simp only [Bool.and_eq_true] at inactive
    have lo : table.getD i (1 + 2 * g) = zero :=
      BF64.WordExt3.toField_injective ((equal_iff _ _).mp inactive.1)
    have hi : table.getD (i + half) (1 + 2 * g) = zero :=
      BF64.WordExt3.toField_injective ((equal_iff _ _).mp inactive.2)
    rw [lo, hi, annihilates]
  · rfl

/-- Inactive factors contribute neither a low endpoint nor a quadratic slope. -/
theorem endpointZeroStep_zero (p : Scalar × Scalar × Scalar) (c d : Scalar) :
    endpointZeroStep p zero zero c d = p := by
  apply Prod.ext
  · apply BF64.WordExt3.toField_injective
    simp only [endpointZeroStep, add_toField, mul_toField, zero_toField, zero_mul, add_zero]
  · apply Prod.ext
    · rfl
    · apply BF64.WordExt3.toField_injective
      simp only [endpointZeroStep, add_toField, mul_toField, zero_toField, zero_mul, add_zero]

/-- Inactive factors contribute neither a high endpoint nor a quadratic slope. -/
theorem endpointOneStep_zero (p : Scalar × Scalar × Scalar) (c d : Scalar) :
    endpointOneStep p zero zero c d = p := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply BF64.WordExt3.toField_injective
      simp only [endpointOneStep, add_toField, mul_toField, zero_toField, zero_mul, add_zero]
    · apply BF64.WordExt3.toField_injective
      simp only [endpointOneStep, add_toField, mul_toField, zero_toField, zero_mul, add_zero]

/-- Accumulate a selected endpoint and slope while leaving inactive right columns unread. -/
@[specialize] def PackedColumns.endpointRoundNonzeroWith
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (select : (Scalar × Scalar × Scalar) → Scalar) (table : PackedColumns)
    (count : USize) (equality : ScalarBuffer) : Vector Scalar 2 :=
  let half := (table.height / 2).toUSize
  let p := indexFold half (fun i p =>
    let row := table.rowNonzeroWith step count half i
    let w := equality.getD i zero
    (add p.1 (mul w (select row)), add p.2 (mul w row.2.2))) 0 (zero, zero)
  #v[p.1, p.2]

/-- The complete endpoint accumulator is unchanged by skipping annihilated factors. -/
theorem PackedColumns.endpointRoundNonzeroWith_eq
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (annihilates : ∀ p c d, step p zero zero c d = p)
    (select : (Scalar × Scalar × Scalar) → Scalar) (table : PackedColumns)
    (count : USize) (equality : ScalarBuffer) :
    table.endpointRoundNonzeroWith step select count equality =
      table.endpointRoundWith step select count equality := by
  have rows : table.rowNonzeroWith step = table.rowWith step := by
    funext count half i
    exact rowNonzeroWith_eq step annihilates table count half i
  exact congrArg (fun row : USize → USize → USize → Scalar × Scalar × Scalar =>
    let half := (table.height / 2).toUSize
    let p := indexFold half (fun i p =>
      let values := row count half i
      let w := equality.getD i zero
      (add p.1 (mul w (select values)), add p.2 (mul w values.2.2))) 0 (zero, zero)
    #v[p.1, p.2]) rows

/-- Packed endpoint messages bypass inactive shared factors in either selected-endpoint branch. -/
def PackedColumns.endpointRoundNonzero (table : PackedColumns) (count : USize)
    (equality : ScalarBuffer) (atOne : Bool) : Vector Scalar 2 :=
  if atOne then table.endpointRoundNonzeroWith endpointOneStep (fun p => p.2.1) count equality
  else table.endpointRoundNonzeroWith endpointZeroStep (fun p => p.1) count equality

/-- Inactive-factor dispatch preserves every transmitted endpoint message. -/
theorem PackedColumns.endpointRoundNonzero_eq (table : PackedColumns) (count : USize)
    (equality : ScalarBuffer) (atOne : Bool) :
    table.endpointRoundNonzero count equality atOne = table.endpointRound count equality atOne := by
  cases atOne
  · change table.endpointRoundNonzeroWith endpointZeroStep (fun p => p.1) count equality =
      table.endpointRoundWith endpointZeroStep (fun p => p.1) count equality
    exact endpointRoundNonzeroWith_eq endpointZeroStep endpointZeroStep_zero (fun p => p.1) table count equality
  · change table.endpointRoundNonzeroWith endpointOneStep (fun p => p.2.1) count equality =
      table.endpointRoundWith endpointOneStep (fun p => p.2.1) count equality
    exact endpointRoundNonzeroWith_eq endpointOneStep endpointOneStep_zero (fun p => p.2.1) table count equality

/-- Native table rounds omit packed right-column reads for inactive shared factors. -/
@[csimp] theorem PackedColumns.endpointRound_code : @endpointRound = @endpointRoundNonzero := by
  funext table count equality atOne
  exact (endpointRoundNonzero_eq table count equality atOne).symm

end LeanVmSecurity.Prover.Bus

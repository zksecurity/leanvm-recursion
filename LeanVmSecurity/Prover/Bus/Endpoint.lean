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

/-- Accumulate a row's selected endpoint and slope with six unboxed words. -/
def PackedColumns.endpointRowWordLoop (table : PackedColumns) (count half i : USize)
    (atOne : Bool) (g : USize) (e0 e1 e2 s0 s1 s2 : UInt64) : Scalar × Scalar :=
  if _hg : g < count then
    let left := 1 + 2 * g
    let a := table.getD i left
    let b := table.getD (i + half) left
    if equal a zero && equal b zero then
      table.endpointRowWordLoop count half i atOne (g + 1) e0 e1 e2 s0 s1 s2
    else
      let c := table.getD i (left + 1)
      let d := table.getD (i + half) (left + 1)
      let endpoint := if atOne then mul b d else mul a c
      let slope := mul (add a b) (add c d)
      table.endpointRowWordLoop count half i atOne (g + 1)
        (e0 ^^^ endpoint.c0.val) (e1 ^^^ endpoint.c1.val) (e2 ^^^ endpoint.c2.val)
        (s0 ^^^ slope.c0.val) (s1 ^^^ slope.c1.val) (s2 ^^^ slope.c2.val)
  else (⟨⟨e0⟩, ⟨e1⟩, ⟨e2⟩⟩, ⟨⟨s0⟩, ⟨s1⟩, ⟨s2⟩⟩)
termination_by count.toNat - g.toNat
decreasing_by
  all_goals
    rw [index_successor count g _hg]
    have := USize.lt_iff_toNat_lt.mp _hg
    omega

/-- Start a packed row with its selected affine value and zero slope. -/
def PackedColumns.endpointRowWords (table : PackedColumns) (count half i : USize)
    (atOne : Bool) : Scalar × Scalar :=
  let endpoint := table.getD (if atOne then i + half else i) 0
  table.endpointRowWordLoop count half i atOne 0
    endpoint.c0.val endpoint.c1.val endpoint.c2.val 0 0 0

/-- Evaluate packed endpoint rounds while carrying unboxed row sums through factor groups. -/
def PackedColumns.endpointRoundWords (table : PackedColumns) (count : USize)
    (equality : ScalarBuffer) (atOne : Bool) : Vector Scalar 2 :=
  let half := (table.height / 2).toUSize
  let p := indexFold half (fun i p =>
    let row := table.endpointRowWords count half i atOne
    let w := equality.getD i zero
    (add p.1 (mul w row.1), add p.2 (mul w row.2))) 0 (zero, zero)
  #v[p.1, p.2]

/-- Projection of the complete ordered row fold to its selected endpoint and slope. -/
theorem PackedColumns.endpointRowWordLoop_eq (table : PackedColumns) (count half i : USize)
    (atOne : Bool) (g : USize) (e0 e1 e2 s0 s1 s2 : UInt64) (unused : Scalar) :
    table.endpointRowWordLoop count half i atOne g e0 e1 e2 s0 s1 s2 =
      let p := indexFold count (fun g p =>
        let left := 1 + 2 * g
        let a := table.getD i left
        let b := table.getD (i + half) left
        if equal a zero && equal b zero then p
        else (if atOne then endpointOneStep else endpointZeroStep) p a b
          (table.getD i (left + 1)) (table.getD (i + half) (left + 1))) g
          (if atOne then (unused, ⟨⟨e0⟩, ⟨e1⟩, ⟨e2⟩⟩, ⟨⟨s0⟩, ⟨s1⟩, ⟨s2⟩⟩)
           else (⟨⟨e0⟩, ⟨e1⟩, ⟨e2⟩⟩, unused, ⟨⟨s0⟩, ⟨s1⟩, ⟨s2⟩⟩))
      (if atOne then p.2.1 else p.1, p.2.2) := by
  cases atOne <;> fun_induction endpointRowWordLoop with
  | case1 g e0 e1 e2 s0 s1 s2 hg left a b inactive ih =>
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    rw [indexFold, dite_eq_left hg]
    rw [ite_eq_left inactive]
    exact ih
  | case2 g e0 e1 e2 s0 s1 s2 hg left a b active c d endpoint slope ih =>
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    rw [indexFold, dite_eq_left hg]
    rw [ite_eq_right active, ih]
    rfl
  | case3 g e0 e1 e2 s0 s1 s2 hg =>
    rw [indexFold, dite_eq_right hg]
    rfl

/-- Unboxed row accumulation preserves the selected endpoint and quadratic slope. -/
theorem PackedColumns.endpointRowWords_eq (table : PackedColumns) (count half i : USize)
    (atOne : Bool) :
    table.endpointRowWords count half i atOne =
      let p := table.rowNonzeroWith (if atOne then endpointOneStep else endpointZeroStep) count half i
      (if atOne then p.2.1 else p.1, p.2.2) := by
  cases atOne
  · unfold endpointRowWords
    rw [endpointRowWordLoop_eq table count half i false 0 _ _ _ _ _ _ (table.getD (i + half) 0)]
    rfl
  · unfold endpointRowWords
    rw [endpointRowWordLoop_eq table count half i true 0 _ _ _ _ _ _ (table.getD i 0)]
    rfl

/-- Both endpoint branches preserve the entire ordered round message. -/
theorem PackedColumns.endpointRoundWords_eq (table : PackedColumns) (count : USize)
    (equality : ScalarBuffer) (atOne : Bool) :
    table.endpointRoundWords count equality atOne = table.endpointRoundNonzero count equality atOne := by
  let half := (table.height / 2).toUSize
  have lift (f g : USize → Scalar × Scalar) (same : f = g) :
      (let p := indexFold half (fun i p =>
        let row := f i
        let w := equality.getD i zero
        (add p.1 (mul w row.1), add p.2 (mul w row.2))) 0 (zero, zero)
       #v[p.1, p.2]) =
      (let p := indexFold half (fun i p =>
        let row := g i
        let w := equality.getD i zero
        (add p.1 (mul w row.1), add p.2 (mul w row.2))) 0 (zero, zero)
       #v[p.1, p.2]) := congrArg (fun row : USize → Scalar × Scalar =>
         let p := indexFold half (fun i p =>
           (add p.1 (mul (equality.getD i zero) (row i).1),
            add p.2 (mul (equality.getD i zero) (row i).2))) 0 (zero, zero)
         #v[p.1, p.2]) same
  cases atOne
  · exact lift (fun i => table.endpointRowWords count half i false)
      (fun i => let p := table.rowNonzeroWith endpointZeroStep count half i; (p.1, p.2.2))
      (funext fun i => table.endpointRowWords_eq count half i false)
  · exact lift (fun i => table.endpointRowWords count half i true)
      (fun i => let p := table.rowNonzeroWith endpointOneStep count half i; (p.2.1, p.2.2))
      (funext fun i => table.endpointRowWords_eq count half i true)

/-- Native table factor loops construct scalar accumulators once at row exit. -/
@[csimp] theorem PackedColumns.endpointRoundNonzero_code : @endpointRoundNonzero = @endpointRoundWords := by
  funext table count equality atOne
  exact (endpointRoundWords_eq table count equality atOne).symm

end LeanVmSecurity.Prover.Bus

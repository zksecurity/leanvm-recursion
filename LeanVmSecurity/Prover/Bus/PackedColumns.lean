/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.Grouped
/-! Packed factor columns for high-variable table restrictions. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open CompStark.Sumcheck
set_option backward.isDefEq.respectTransparency false

/-- A rectangular table stored as independent packed scalar columns. -/
structure PackedColumns where
  /-- Logical row count. -/
  height : Nat
  /-- Logical column count. -/
  width : Nat
  /-- Three word planes for each column. -/
  columns : Vector (PackedScalars height) width
  /-- Every row's native byte offset is representable. -/
  heightBound : 8 * height < USize.size
  /-- Every column's native index is representable. -/
  widthBound : 8 * width < USize.size

/-- Native scalar access with zero padding outside the logical rectangle. -/
@[inline] def PackedColumns.getD (table : PackedColumns) (row column : USize) : Scalar :=
  if hc : column < table.width.toUSize then
    let c := table.columns.toArray.uget column (by
      rw [USize.lt_iff_toNat_lt, USize.toNat_ofNat_of_lt' (by have := table.widthBound; omega)] at hc
      simpa only [Vector.size_toArray] using hc)
    c.getD table.heightBound row zero
  else zero

/-- Logical rows of the packed column table. -/
def PackedColumns.toRows (table : PackedColumns) : Array (Array Scalar) :=
  Array.ofFn fun i : Fin table.height =>
    Array.ofFn fun c : Fin table.width => table.getD i.val.toUSize c.val.toUSize

/-- The logical row view has the declared height. -/
@[simp] theorem PackedColumns.size_toRows (table : PackedColumns) : table.toRows.size = table.height :=
  Array.size_ofFn

/-- Every logical row has precisely the declared number of columns. -/
theorem PackedColumns.row_size (table : PackedColumns) (i : Nat) (hi : i < table.height) :
    table.toRows[i]!.size = table.width := by
  rw [getElem!_pos _ i (by simpa only [PackedColumns.toRows, Array.size_ofFn] using hi)]
  simp only [PackedColumns.toRows, Array.getElem_ofFn, Array.size_ofFn]

/-- Native access agrees with checked logical row access on the rectangle. -/
theorem PackedColumns.getD_refines (table : PackedColumns) (i c : USize)
    (hi : i.toNat < table.height) (hc : c.toNat < table.width) :
    table.getD i c = (table.toRows[i.toNat]!)[c.toNat]! := by
  rw [getElem!_pos _ i.toNat (by simpa only [PackedColumns.toRows, Array.size_ofFn] using hi)]
  simp only [PackedColumns.toRows, Array.getElem_ofFn]
  rw [getElem!_pos _ c.toNat (by simpa only [Array.size_ofFn] using hc)]
  simp only [Array.getElem_ofFn, USize.ofNat_toNat]

/-- Bounded native access reads the chosen packed column exactly. -/
theorem PackedColumns.getD_read (table : PackedColumns) (i c : USize)
    (hi : i.toNat < table.height) (hc : c.toNat < table.width) :
    table.getD i c = (table.columns[c.toNat]).read i hi table.heightBound := by
  have hw : table.width.toUSize.toNat = table.width :=
    USize.toNat_ofNat_of_lt' (by have := table.widthBound; omega)
  have hn : table.height.toUSize.toNat = table.height :=
    USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)
  simp only [PackedColumns.getD, USize.lt_iff_toNat_lt, hw, hc, ↓reduceDIte,
    PackedScalars.getD, hn, hi]
  rfl

/-- Materialize rectangular row data once, retaining packed columns across rounds. -/
def PackedColumns.ofRows (width : Nat) (rows : Array (Array Scalar)) : Except String PackedColumns :=
  if hn : 8 * rows.size < USize.size then
    if hw : 8 * width < USize.size then
      .ok ⟨rows.size, width, Vector.ofFn (fun c =>
        fillScalars rows.size hn fun i hi => (rows.uget i hi)[c.val]!), hn, hw⟩
    else .error "table column count exceeds the native address space"
  else .error "table row count exceeds the native address space"

/-- Packing preserves every rectangular input row and its column order. -/
theorem PackedColumns.ofRows_refines (width : Nat) (rows : Array (Array Scalar))
    (table : PackedColumns) (h : ofRows width rows = .ok table)
    (shape : ∀ row ∈ rows, row.size = width) : table.toRows = rows := by
  unfold ofRows at h
  split at h
  · split at h
    · cases h
      apply Array.ext
      · exact Array.size_ofFn
      · intro i hi hj
        simp only [toRows, Array.getElem_ofFn]
        apply Array.ext
        · rw [Array.size_ofFn, shape _ (Array.getElem_mem hj)]
        · intro c hc hd
          rw [Array.getElem_ofFn]
          rw [getD_read]
          · have hc' : c < width := by simpa only [Array.size_ofFn] using hc
            have hu : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by omega)
            have hv : c.toUSize.toNat = c := USize.toNat_ofNat_of_lt' (by omega)
            simp only [hv, Vector.getElem_ofFn]
            rw [fillScalars_read]
            simp only [Array.uget, hu]
            exact getElem!_pos _ c hd
          · rw [USize.toNat_ofNat_of_lt' (by omega)]; exact hj
          · rw [USize.toNat_ofNat_of_lt' (by omega)]
            simpa only [Array.size_ofFn] using hc
    · cases h
  · cases h

/-- Adding the high-half offset to an active row uses exact native arithmetic. -/
theorem PackedColumns.highIndex (table : PackedColumns) (i : USize)
    (hi : i.toNat < table.height / 2) :
    (i + (table.height / 2).toUSize).toNat = i.toNat + table.height / 2 := by
  have hn : (table.height / 2).toUSize.toNat = table.height / 2 :=
    USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)
  have hs : 2 ^ System.Platform.numBits = USize.size := rfl
  rw [USize.toNat_add, hn, hs, Nat.mod_eq_of_lt (by have := table.heightBound; omega)]

/-- Apply a specialized pair kernel to the two row halves of every packed column. -/
@[specialize] def PackedColumns.bindHighWith (f : Scalar → Scalar → Scalar)
    (table : PackedColumns) : PackedColumns :=
  ⟨table.height / 2, table.width,
    table.columns.map (fun column => fillScalars (table.height / 2)
      (by have := table.heightBound; omega) fun i hi =>
        f (column.read i (by omega) table.heightBound)
          (column.read (i + (table.height / 2).toUSize)
            (by rw [table.highIndex i hi]; omega) table.heightBound)),
    by have := table.heightBound; omega, table.widthBound⟩

/-- Packed column pairing applies exactly its defining scalar kernel. -/
theorem PackedColumns.bindHighWith_getD (f : Scalar → Scalar → Scalar) (table : PackedColumns)
    (i c : USize) (hi : i.toNat < table.height / 2) (hc : c.toNat < table.width) :
    (table.bindHighWith f).getD i c =
      f (table.getD i c) (table.getD (i + (table.height / 2).toUSize) c) := by
  have hib : i.toNat < table.height := by omega
  have hh : (i + (table.height / 2).toUSize).toNat < table.height := by
    rw [table.highIndex i hi]; omega
  have h := getD_read (table.bindHighWith f) i c hi hc
  dsimp only [bindHighWith] at h
  simp only [Vector.getElem_map] at h
  rw [fillScalars_read] at h
  exact h.trans (by rw [getD_read table i c hib hc, getD_read table _ c hh hc])

/-- Restrict the highest row coordinate using one prepared challenge for every column. -/
def PackedColumns.bindHigh (table : PackedColumns) (r : Prepared) : PackedColumns :=
  table.bindHighWith r.interpolate

/-- Packed column restriction preserves every high-variable affine interpolation. -/
theorem PackedColumns.bindHigh_getD (table : PackedColumns) (r : Prepared) (i c : USize)
    (hi : i.toNat < table.height / 2) (hc : c.toNat < table.width) :
    (table.bindHigh r).getD i c =
      r.interpolate (table.getD i c) (table.getD (i + (table.height / 2).toUSize) c) :=
  bindHighWith_getD r.interpolate table i c hi hc

/-- Accumulate packed factor columns using a specialized scalar update. -/
@[specialize] def PackedColumns.rowWith
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (table : PackedColumns) (count half i : USize) : Scalar × Scalar × Scalar :=
  let high := i + half
  indexFold count (fun g p =>
    let left := 1 + 2 * g
    let right := left + 1
    step p (table.getD i left) (table.getD high left)
      (table.getD i right) (table.getD high right)) 0
    (table.getD i 0, table.getD high 0, zero)

/-- Reconstruct both quadratic endpoints and its slope from packed factor columns. -/
@[inline] def PackedColumns.row (table : PackedColumns) (count : USize) (i : USize) :
    Scalar × Scalar × Scalar := rowWith groupStep table count (table.height / 2).toUSize i

/-- Pointwise-equal ordered updates have the same accumulated result. -/
private theorem orderedFold_congr {α β : Type} (indices : List α) (f g : β → α → β)
    (h : ∀ i ∈ indices, ∀ p, f p i = g p i) (p : β) :
    indices.foldl f p = indices.foldl g p := by
  induction indices generalizing p with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldl_cons, List.foldl_cons, h i (List.mem_cons_self ..)]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _

/-- The two factor-column offsets have their exact natural values. -/
theorem PackedColumns.groupIndices (table : PackedColumns) (count : Nat)
    (hw : 1 + 2 * count ≤ table.width) (g : USize) (hg : g.toNat < count) :
    (1 + 2 * g).toNat = 1 + 2 * g.toNat ∧
      (1 + 2 * g + 1).toNat = 2 + 2 * g.toNat := by
  have hs : 2 ^ System.Platform.numBits = USize.size := rfl
  have h1 : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt' (lt_of_lt_of_le (by decide) USize.le_size)
  have h2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt' (lt_of_lt_of_le (by decide) USize.le_size)
  have hb := table.widthBound
  simp only [USize.toNat_add, USize.toNat_mul, h1, h2, hs]
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  exact ⟨True.intro, by omega⟩

/-- Packed factor-column reconstruction equals the complete logical row kernel. -/
theorem PackedColumns.rowWith_refines
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (table : PackedColumns) (count : Nat)
    (hw : 1 + 2 * count ≤ table.width) (i : USize) (hi : i.toNat < table.height / 2) :
    table.rowWith step count.toUSize (table.height / 2).toUSize i =
      groupRowWith step count table.toRows[i.toNat]! table.toRows[i.toNat + table.height / 2]! := by
  have hcount : count.toUSize.toNat = count :=
    USize.toNat_ofNat_of_lt' (by have := table.widthBound; omega)
  have hhigh := table.highIndex i hi
  have hlow : i.toNat < table.height := by omega
  have hhi : (i + (table.height / 2).toUSize).toNat < table.height := by omega
  have hz : (0 : USize).toNat = 0 := rfl
  have hw0 : 0 < table.width := by omega
  have low (c : USize) (hc : c.toNat < table.width) :
      table.getD i c = (table.toRows[i.toNat]!)[c.toNat]! := table.getD_refines i c hlow hc
  have high (c : USize) (hc : c.toNat < table.width) :
      table.getD (i + (table.height / 2).toUSize) c =
        (table.toRows[i.toNat + table.height / 2]!)[c.toNat]! := by
    rw [table.getD_refines _ c hhi hc, hhigh]
  simp only [rowWith, indexFold_zero, hcount, groupRowWith_as_fold, low 0 (by simpa only [hz] using hw0),
    high 0 (by simpa only [hz] using hw0), hz]
  apply orderedFold_congr
  intro g hg p
  have hg := List.mem_range.mp hg
  have hu : g.toUSize.toNat = g := USize.toNat_ofNat_of_lt' (by have := table.widthBound; omega)
  have offsets := table.groupIndices count hw g.toUSize (by rw [hu]; exact hg)
  rw [hu] at offsets
  rw [low _ (by rw [offsets.1]; omega), high _ (by rw [offsets.1]; omega),
    low _ (by rw [offsets.2]; omega), high _ (by rw [offsets.2]; omega), offsets.1, offsets.2]
  simp only [show 1 + 2 * g + 1 = 2 + 2 * g from by omega]

/-- Packed factor-column reconstruction equals the complete logical row kernel. -/
theorem PackedColumns.row_refines (table : PackedColumns) (count : Nat)
    (hw : 1 + 2 * count ≤ table.width) (i : USize) (hi : i.toNat < table.height / 2) :
    table.row count.toUSize i =
      groupRow count table.toRows[i.toNat]! table.toRows[i.toNat + table.height / 2]! :=
  rowWith_refines groupStep table count hw i hi

/-- Accumulate packed row coefficients with a specialized equality-weighted update. -/
@[specialize] def PackedColumns.roundWith
    (step : (Scalar × Scalar × Scalar) → (Scalar × Scalar × Scalar) → Scalar → Scalar × Scalar × Scalar)
    (table : PackedColumns) (count : USize) (equality : ScalarBuffer) : Vector Scalar 3 :=
  let half := (table.height / 2).toUSize
  let p := indexFold half (fun i p =>
    step p (table.rowWith groupStep count half i) (equality.getD i zero)) 0 (zero, zero, zero)
  #v[p.1, p.2.1, p.2.2]

/-- Accumulate the three cofactor coefficients with native row and group indices. -/
def PackedColumns.round (table : PackedColumns) (count : USize) (equality : ScalarBuffer) :
    Vector Scalar 3 := table.roundWith roundStep count equality

/-- Packed accumulation preserves all three cofactor coefficients in their transmitted order. -/
theorem PackedColumns.roundWith_refines
    (step : (Scalar × Scalar × Scalar) → (Scalar × Scalar × Scalar) → Scalar → Scalar × Scalar × Scalar)
    (table : PackedColumns) (form : Grouped)
    (hw : form.width ≤ table.width) (equality : ScalarBuffer)
    (he : table.height / 2 ≤ equality.length) :
    table.roundWith step form.groups.size.toUSize equality = form.roundWith step table.toRows equality.toArray := by
  have hn : (table.height / 2).toUSize.toNat = table.height / 2 :=
    USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)
  simp only [roundWith, indexFold_zero, hn, Grouped.roundWith_as_fold, size_toRows]
  have hcoeff := orderedFold_congr (List.range (table.height / 2))
    (fun p i => step p (table.row form.groups.size.toUSize i.toUSize) (equality.getD i.toUSize zero))
    (fun p i => step p
      (groupRow form.groups.size table.toRows[i]! table.toRows[i + table.height / 2]!) equality.toArray[i]!)
    ?_ (zero, zero, zero)
  · exact congrArg (fun p : Scalar × Scalar × Scalar => #v[p.1, p.2.1, p.2.2]) hcoeff
  · intro i hi p
    have hi := List.mem_range.mp hi
    have hu : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)
    have hp : i.toUSize.toNat < table.height / 2 := by rw [hu]; exact hi
    have hy : i < equality.toArray.size := by rw [ScalarBuffer.size_toArray]; omega
    have hg : 1 + 2 * form.groups.size ≤ table.width := hw
    have hrow := table.row_refines form.groups.size hg i.toUSize hp
    have hwgt : equality.getD i.toUSize zero = equality.toArray[i]! := by
      rw [ScalarBuffer.getD_refines, hu, Array.getElem?_eq_getElem hy]
      exact (getElem!_pos _ i hy).symm
    simp only [hrow, hwgt, hu]

/-- Packed accumulation preserves all three cofactor coefficients in their transmitted order. -/
theorem PackedColumns.round_refines (table : PackedColumns) (form : Grouped)
    (hw : form.width ≤ table.width) (equality : ScalarBuffer)
    (he : table.height / 2 ≤ equality.length) :
    table.round form.groups.size.toUSize equality = form.round table.toRows equality.toArray :=
  roundWith_refines roundStep table form hw equality he

end LeanVmSecurity.Prover.Bus

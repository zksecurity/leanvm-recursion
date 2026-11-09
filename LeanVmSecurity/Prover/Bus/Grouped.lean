/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d, crates/leanvm_core/src/constraints.rs.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Bus.Prove

/-! Quadratic forms factored into a linear column and shared-column product groups. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field

/-- A quadratic summand represented by its linear part and shared-column product groups. -/
structure Grouped where
  /-- Constant and degree-one terms, evaluated once before folding. -/
  linear : Form
  /-- Each left column multiplies the linear form on its right. -/
  groups : Array (Nat × Form)

/-- Count products containing a column when choosing a shared left factor. -/
def columnUses (source : Form) (column : Nat) : Nat :=
  (source.filter fun term => term.2.length > 1 && term.2.contains column).length

/-- Canonical endpoint order of a quadratic product edge. -/
def orderProductColumns : List Nat → List Nat
  | [a,b] => [min a b,max a b]
  | columns => columns

/-- Canonical nonzero product edges after equal unordered products are combined. -/
def productEdges (source : Form) : Form :=
  (normalize ((source.filter fun term => 1 < term.2.length).map
    fun (weight,columns) => (weight,orderProductColumns columns))).filter
      fun term => !equal term.1 zero

/-- Select the highest numbered column among maximum remaining product degrees. -/
def greedyColumn (source : Form) (head : Nat) (tail : List Nat) : Nat :=
  let width := (source.flatMap Prod.snd).foldl (fun width column => max width (column+1)) 0
  let degrees := Id.run do
    let mut counts : Array Nat := Array.replicate width 0
    for (_,columns) in source do
      for column in columns.eraseDups do counts := counts.modify column (·+1)
    return counts
  tail.foldl (fun best candidate =>
    if degrees[best]! < degrees[candidate]! ||
        (degrees[best]! == degrees[candidate]! && best < candidate)
    then candidate else best) head

/-- The greedy column belongs to its candidate list. -/
theorem greedyColumn_mem (source : Form) (head : Nat) (tail : List Nat) :
    greedyColumn source head tail ∈ head :: tail := by
  induction tail generalizing head with
  | nil => exact List.mem_cons_self ..
  | cons candidate tail ih =>
    simp only [greedyColumn,List.foldl_cons]
    split
    · exact List.mem_cons_of_mem head (ih candidate)
    · rcases List.mem_cons.mp (ih head) with he | ht
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons_of_mem head (List.mem_cons_of_mem candidate ht)

/-- Removing every edge incident to a present column strictly reduces the edge list. -/
theorem greedyRemaining_shorter (source : Form) (column : Nat)
    (present : column ∈ source.flatMap Prod.snd) :
    (source.filter fun term => !term.2.contains column).length < source.length := by
  rcases List.mem_flatMap.mp present with ⟨term,ht,hc⟩
  exact List.length_filter_lt_length_iff_exists.mpr ⟨term,ht,by rw [List.contains_iff_mem.mpr hc]; decide⟩

/-- Greedy cover of the remaining product edges, with each incident edge removed once. -/
def greedyGroups (source : Form) : List (Nat × Form) :=
  match _h : source.flatMap Prod.snd with
  | [] => []
  | head :: tail =>
    let left := greedyColumn source head tail
    let right := (source.filter fun term => term.2.contains left).map fun (weight,columns) =>
      (weight,columns.erase left)
    (left,right) :: greedyGroups (source.filter fun term => !term.2.contains left)
termination_by source.length
decreasing_by
  simp only [List.unattach_filter,List.unattach_attach]
  apply greedyRemaining_shorter
  rw [_h]
  exact greedyColumn_mem ..

/-- Compile product edges with a greedy cover of their remaining incident columns. -/
def groupForms (source : Form) : List (Nat × Form) :=
  greedyGroups (productEdges source)

/-- Factor the quadratic expression before its table joins the sumcheck. -/
def Grouped.ofForm (source : Form) : Grouped :=
  ⟨(source.filter (fun term => term.2.length ≤ 1)).filter (fun term => !equal term.1 zero),
    (groupForms source).toArray⟩

/-- Compact row width: one linear value and two values per product group. -/
def Grouped.width (form : Grouped) : Nat := 1 + 2 * form.groups.size

/-- Evaluate each linear factor once on the original base-field rows. -/
def Grouped.join (form : Grouped) (rows : Array (Array BF64.Word)) : Array (Array Scalar) :=
  let linear := form.linear.map (prepareBaseTerm rows.size)
  let groups := form.groups.map fun (left, right) => (left, right.map (prepareBaseTerm rows.size))
  rows.map fun row => Array.ofFn fun c : Fin form.width =>
    if c.val = 0 then evalPreparedBase linear (fun i => row[i]!)
    else
      let group := groups[(c.val - 1) / 2]!
      if (c.val - 1) % 2 = 0 then base row[group.1]!
      else evalPreparedBase group.2 (fun i => row[i]!)

/-- Add one shared-column product to both endpoints and the quadratic slope. -/
@[inline] def groupStep (p : Scalar × Scalar × Scalar) (a b c d : Scalar) : Scalar × Scalar × Scalar :=
  (add p.1 (mul a c), add p.2.1 (mul b d), add p.2.2 (mul (add a b) (add c d)))

/-- Ordered factor-column accumulation with a specialized row-local update. -/
@[specialize] def groupRowWith
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (count : Nat) (lo hi : Array Scalar) : Scalar × Scalar × Scalar := Id.run do
  let mut p := (lo[0]!, hi[0]!, zero)
  for g in [:count] do
    let left := 1 + 2 * g
    let right := left + 1
    p := step p lo[left]! hi[left]! lo[right]! hi[right]!
  return p

/-- Endpoint values and quadratic slope from compact factor columns. -/
@[inline] def groupRow (count : Nat) (lo hi : Array Scalar) : Scalar × Scalar × Scalar :=
  groupRowWith groupStep count lo hi

/-- The generalized row kernel is its ordered factor-column fold. -/
theorem groupRowWith_as_fold
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (count : Nat) (lo hi : Array Scalar) :
    groupRowWith step count lo hi =
      (List.range count).foldl (fun p g =>
        let left := 1 + 2 * g
        let right := left + 1
        step p lo[left]! hi[left]! lo[right]! hi[right]!) (lo[0]!, hi[0]!, zero) := by
  simp only [groupRowWith, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, ← List.range_eq_range']

/-- Accumulate one equality-weighted quadratic coefficient triple. -/
@[inline] def roundStep (p row : Scalar × Scalar × Scalar) (w : Scalar) : Scalar × Scalar × Scalar :=
  (add p.1 (mul w row.1), add p.2.1 (mul w (add (add row.1 row.2.1) row.2.2)),
    add p.2.2 (mul w row.2.2))

/-- Ordered reference accumulation with a specialized coefficient update. -/
@[specialize] def Grouped.roundWith
    (step : (Scalar × Scalar × Scalar) → (Scalar × Scalar × Scalar) → Scalar → Scalar × Scalar × Scalar)
    (form : Grouped) (rows : Array (Array Scalar)) (equality : Array Scalar) : Vector Scalar 3 := Id.run do
  let half := rows.size / 2
  let mut p := (zero, zero, zero)
  for i in [:half] do
    p := step p (groupRow form.groups.size rows[i]! rows[i + half]!) equality[i]!
  return #v[p.1, p.2.1, p.2.2]

/-- Three cofactor coefficients from compact state, with no sparse expression traversal. -/
def Grouped.round (form : Grouped) (rows : Array (Array Scalar))
    (equality : Array Scalar) : Vector Scalar 3 := form.roundWith roundStep rows equality

/-- Reference round accumulation is its ordered row fold. -/
theorem Grouped.roundWith_as_fold
    (step : (Scalar × Scalar × Scalar) → (Scalar × Scalar × Scalar) → Scalar → Scalar × Scalar × Scalar)
    (form : Grouped) (rows : Array (Array Scalar)) (equality : Array Scalar) :
    form.roundWith step rows equality =
      let p := (List.range (rows.size / 2)).foldl (fun p i =>
        step p (groupRow form.groups.size rows[i]! rows[i + rows.size / 2]!) equality[i]!) (zero, zero, zero)
      #v[p.1, p.2.1, p.2.2] := by
  simp only [Grouped.roundWith, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, ← List.range_eq_range']

/-- The compact row kernel is a fold over its product groups. -/
theorem groupRow_as_fold (count : Nat) (lo hi : Array Scalar) :
    groupRow count lo hi =
      (List.range count).foldl (fun (p : Scalar × Scalar × Scalar) g =>
        let left := 1 + 2 * g
        let right := left + 1
        (add p.1 (mul lo[left]! lo[right]!),
          add p.2.1 (mul hi[left]! hi[right]!),
          add p.2.2 (mul (add lo[left]! hi[left]!) (add lo[right]! hi[right]!))))
        (lo[0]!, hi[0]!, zero) := by
  simp only [groupRow, groupRowWith_as_fold, groupStep]

/-- The compact table round accumulates the weighted row coefficients. -/
theorem Grouped.round_as_fold (form : Grouped) (rows : Array (Array Scalar)) (equality : Array Scalar) :
    form.round rows equality =
      let coefficients := (List.range (rows.size / 2)).foldl (fun (p : Scalar × Scalar × Scalar) i =>
        let row := groupRow form.groups.size rows[i]! rows[i + rows.size / 2]!
        (add p.1 (mul equality[i]! row.1),
          add p.2.1 (mul equality[i]! (add (add row.1 row.2.1) row.2.2)),
          add p.2.2 (mul equality[i]! row.2.2))) (zero, zero, zero)
      #v[coefficients.1, coefficients.2.1, coefficients.2.2] := by
  simp only [Grouped.round, Grouped.roundWith_as_fold, roundStep]

end LeanVmSecurity.Prover.Bus

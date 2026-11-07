/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.DescentRefinement
public import LeanVmSecurity.Prover.Bus.EndpointRefinement
public import LeanVmSecurity.Prover.Bus.Table

/-! High-variable restrictions of the packed factors in the late-joining table sumcheck. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- A low coordinate interpolates the two interleaved source tables at the remaining point. -/
theorem mle_cons (f : Nat → E) (r : E) (point : List E) :
    Protocol.mle (point.length + 1) f (r :: point) =
      (1 - r) * Protocol.mle point.length (fun i => f (2 * i)) point +
        r * Protocol.mle point.length (fun i => f (1 + 2 * i)) point := by
  have line (i : Nat) : Protocol.mle 1 (fun j => f (j + 2 * i)) [r] =
      (1 - r) * f (2 * i) + r * f (1 + 2 * i) := by
    change (∑ j : Fin 2, f (j.val + 2 * i) * ∏ k : Fin 1,
      eqFactor ([r].getD k.val 0) (bit j.val k.val)) = _
    rw [Fin.sum_univ_two]
    simp only [Fin.prod_univ_one, Fin.val_zero, Fin.val_one, List.getD_cons_zero,
      show bit 0 0 = (0 : E) from rfl, show bit 1 0 = (1 : E) from rfl,
      eqFactor, sub_zero, sub_self, mul_one, mul_zero, zero_add, add_zero]
    ring
  have split := Protocol.GrandProduct.mle_append f [r] point
  simp only [List.length_singleton] at split
  rw [Nat.add_comm point.length 1, show r :: point = [r] ++ point from rfl, split]
  simp only [pow_one, line, Protocol.mle_add, Protocol.mle_smul]

/-- Every packed factor column equals its original source restricted on the sampled high suffix. -/
def TableRestriction (source : Nat → Nat → E) (remaining : Nat) (suffix : List Scalar)
    (table : PackedColumns) : Prop :=
  table.height = 2 ^ remaining ∧
    ∀ i < 2 ^ remaining, ∀ c < table.width,
      (table.getD i.toUSize c.toUSize).toField =
        Protocol.mle suffix.length (fun b => source (i + 2 ^ remaining * b) c)
          (suffix.map BF64.WordExt3.toField)

/-- A newly joined packed table has the original factors and an empty sampled suffix. -/
theorem tableRestriction_initial (source : Nat → Nat → E) (height : Nat) (table : PackedColumns)
    (size : table.height = 2 ^ height)
    (entries : ∀ i < 2 ^ height, ∀ c < table.width,
      (table.getD i.toUSize c.toUSize).toField = source i c) :
    TableRestriction source height [] table := by
  refine ⟨size, ?_⟩
  intro i hi c hc
  simpa only [List.length_nil, List.map_nil, Protocol.GrandProduct.mle_zero,
    Nat.mul_zero, Nat.add_zero] using entries i hi c hc

/-- Natural-coordinate proof statements read exactly the same packed scalar as the native kernel. -/
theorem PackedColumns.getD_nat (table : PackedColumns) (i c : Nat)
    (row : i < table.height) (column : c < table.width) :
    table.getD i.toUSize c.toUSize = (table.toRows[i]!)[c]! := by
  have ib : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)
  have cb : c.toUSize.toNat = c := USize.toNat_ofNat_of_lt' (by have := table.widthBound; omega)
  simpa only [ib, cb] using table.getD_refines i.toUSize c.toUSize
    (by rw [ib]; exact row) (by rw [cb]; exact column)

/-- The production base-row join establishes the packed factor restriction invariant. -/
theorem groupedJoin_restricts (form : Grouped) (rows : Array (Array BF64.Word))
    (height : Nat) (size : rows.size = 2 ^ height) (table : PackedColumns)
    (success : PackedColumns.ofRows form.width (form.join rows) = .ok table) :
    TableRestriction (fun i c => (((form.join rows)[i]!)[c]!).toField) height [] table := by
  have shape : ∀ row ∈ form.join rows, row.size = form.width := by
    intro row member
    simp only [Grouped.join, Array.mem_map] at member
    obtain ⟨original, _, rfl⟩ := member
    exact Array.size_ofFn
  have unpacked := PackedColumns.ofRows_refines form.width (form.join rows) table success shape
  have packedHeight : table.height = 2 ^ height := by
    have sameSize := congrArg Array.size unpacked
    simpa only [PackedColumns.size_toRows, Grouped.join, Array.size_map, size] using sameSize
  apply tableRestriction_initial _ height table packedHeight
  intro i hi c hc
  rw [PackedColumns.getD_nat table i c (by rw [packedHeight]; exact hi) hc, unpacked]

/-- One production packed fold extends the restricted high suffix by its next lower challenge. -/
theorem tableRestriction_bindHigh (source : Nat → Nat → E) (remaining : Nat) (suffix : List Scalar)
    (table : PackedColumns) (restricted : TableRestriction source (remaining + 1) suffix table)
    (r : Scalar) :
    TableRestriction source remaining (r :: suffix) (table.bindHigh (CompStark.Sumcheck.prepare r)) := by
  have half : table.height / 2 = 2 ^ remaining := by rw [restricted.1, pow_succ]; omega
  refine ⟨by simpa only [PackedColumns.bindHigh, PackedColumns.bindHighWith] using half, ?_⟩
  intro i hi c hc
  have ib : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by have := table.heightBound; omega)
  have column : c < table.width := hc
  have cb : c.toUSize.toNat = c := USize.toNat_ofNat_of_lt' (by have := table.widthBound; omega)
  have highBound : i + 2 ^ remaining < 2 ^ (remaining + 1) := by rw [pow_succ]; omega
  have high : i.toUSize + (table.height / 2).toUSize = (i + 2 ^ remaining).toUSize := by
    apply USize.toNat_inj.mp
    rw [table.highIndex i.toUSize (by rw [ib, half]; exact hi), ib, half,
      USize.toNat_ofNat_of_lt' (by have := table.heightBound; rw [restricted.1] at this; omega)]
  rw [PackedColumns.bindHigh_getD table (CompStark.Sumcheck.prepare r) i.toUSize c.toUSize
    (by rw [ib, half]; exact hi) (by rw [cb]; exact column),
    CompStark.Sumcheck.toField_interpolate, high,
    restricted.2 i (by rw [pow_succ]; omega) c column,
    restricted.2 (i + 2 ^ remaining) highBound c column]
  simp only [List.length_cons, List.map_cons]
  rw [show suffix.length + 1 = (suffix.map BF64.WordExt3.toField).length + 1 by
    rw [List.length_map], mle_cons]
  simp only [List.length_map]
  apply congrArg₂ (fun a b : E => (1 - r.toField) * a + r.toField * b)
  · apply congrArg (fun f : Nat → E => Protocol.mle suffix.length f (suffix.map BF64.WordExt3.toField))
    funext b
    congr 1
    rw [pow_succ]
    ring
  · apply congrArg (fun f : Nat → E => Protocol.mle suffix.length f (suffix.map BF64.WordExt3.toField))
    funext b
    congr 1
    rw [pow_succ]
    ring

/-- Every sampled descending challenge preserves the original packed factor source. -/
theorem tableRestriction_folds (source : Nat → Nat → E) (remaining : Nat)
    (suffix challenges : List Scalar) (table : PackedColumns)
    (restricted : TableRestriction source (remaining + challenges.length) suffix table) :
    TableRestriction source remaining (challenges.reverse ++ suffix)
      (challenges.foldl (fun rows r => rows.bindHigh (CompStark.Sumcheck.prepare r)) table) := by
  induction challenges generalizing suffix table with
  | nil => simpa only [List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append, List.foldl_nil] using restricted
  | cons r rest ih =>
    have first := tableRestriction_bindHigh source (remaining + rest.length) suffix table
      (by simpa only [List.length_cons, Nat.add_assoc] using restricted) r
    have complete := ih (r :: suffix) (table.bindHigh (CompStark.Sumcheck.prepare r)) first
    simpa only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using complete

/-- Terminal packed factors are the full source-column MLEs at the sampled point. -/
theorem tableRestriction_terminal (source : Nat → Nat → E) (suffix : List Scalar)
    (table : PackedColumns) (restricted : TableRestriction source 0 suffix table)
    (c : Nat) (column : c < table.width) :
    (table.getD 0 c.toUSize).toField =
      Protocol.mle suffix.length (fun i => source i c) (suffix.map BF64.WordExt3.toField) := by
  have zeroIndex : (0 : Nat).toUSize = (0 : USize) := by
    apply USize.toNat_inj.mp
    rw [Nat.toUSize_eq, USize.toNat_ofNat_of_lt_32 (by decide)]
    rfl
  simpa only [pow_zero, Nat.one_mul, Nat.zero_add, zeroIndex] using
    restricted.2 0 (by simp only [pow_zero]; omega) c column

end
end LeanVmSecurity.Prover.Bus

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import CompStark.Sumcheck.PackedFold
public import CompStark.Sumcheck.IndexFold
public import LeanVmSecurity.Prover.Eight

/-! Eight extension scalars stored in three transposed native-word planes. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
local notation "Scalar" => BF64.WordExt3

/-- Three consecutive eight-word coefficient planes in one native scalar-field object. -/
structure Scalar8 where
  /-- Coefficient 0 of lane 0. -/
  c00 : UInt64
  /-- Coefficient 0 of lane 1. -/
  c01 : UInt64
  /-- Coefficient 0 of lane 2. -/
  c02 : UInt64
  /-- Coefficient 0 of lane 3. -/
  c03 : UInt64
  /-- Coefficient 0 of lane 4. -/
  c04 : UInt64
  /-- Coefficient 0 of lane 5. -/
  c05 : UInt64
  /-- Coefficient 0 of lane 6. -/
  c06 : UInt64
  /-- Coefficient 0 of lane 7. -/
  c07 : UInt64
  /-- Coefficient 1 of lane 0. -/
  c10 : UInt64
  /-- Coefficient 1 of lane 1. -/
  c11 : UInt64
  /-- Coefficient 1 of lane 2. -/
  c12 : UInt64
  /-- Coefficient 1 of lane 3. -/
  c13 : UInt64
  /-- Coefficient 1 of lane 4. -/
  c14 : UInt64
  /-- Coefficient 1 of lane 5. -/
  c15 : UInt64
  /-- Coefficient 1 of lane 6. -/
  c16 : UInt64
  /-- Coefficient 1 of lane 7. -/
  c17 : UInt64
  /-- Coefficient 2 of lane 0. -/
  c20 : UInt64
  /-- Coefficient 2 of lane 1. -/
  c21 : UInt64
  /-- Coefficient 2 of lane 2. -/
  c22 : UInt64
  /-- Coefficient 2 of lane 3. -/
  c23 : UInt64
  /-- Coefficient 2 of lane 4. -/
  c24 : UInt64
  /-- Coefficient 2 of lane 5. -/
  c25 : UInt64
  /-- Coefficient 2 of lane 6. -/
  c26 : UInt64
  /-- Coefficient 2 of lane 7. -/
  c27 : UInt64
  deriving Inhabited

/-- Reconstruct a complete scalar from one lane of the three machine-word planes. -/
@[inline] def Scalar8.get (a : Scalar8) (i : Fin 8) : Scalar :=
  match i with
  | ⟨0,_⟩ => ⟨⟨a.c00⟩,⟨a.c10⟩,⟨a.c20⟩⟩
  | ⟨1,_⟩ => ⟨⟨a.c01⟩,⟨a.c11⟩,⟨a.c21⟩⟩
  | ⟨2,_⟩ => ⟨⟨a.c02⟩,⟨a.c12⟩,⟨a.c22⟩⟩
  | ⟨3,_⟩ => ⟨⟨a.c03⟩,⟨a.c13⟩,⟨a.c23⟩⟩
  | ⟨4,_⟩ => ⟨⟨a.c04⟩,⟨a.c14⟩,⟨a.c24⟩⟩
  | ⟨5,_⟩ => ⟨⟨a.c05⟩,⟨a.c15⟩,⟨a.c25⟩⟩
  | ⟨6,_⟩ => ⟨⟨a.c06⟩,⟨a.c16⟩,⟨a.c26⟩⟩
  | ⟨7,_⟩ => ⟨⟨a.c07⟩,⟨a.c17⟩,⟨a.c27⟩⟩

/-- Load eight scalars once and retain their coefficient words in one transposed object. -/
@[inline] def Scalar8.ofFn (f : Fin 8 → Scalar) : Scalar8 :=
  let a0 := f 0
  let a1 := f 1
  let a2 := f 2
  let a3 := f 3
  let a4 := f 4
  let a5 := f 5
  let a6 := f 6
  let a7 := f 7
  ⟨a0.c0.val, a1.c0.val, a2.c0.val, a3.c0.val, a4.c0.val, a5.c0.val, a6.c0.val, a7.c0.val, a0.c1.val, a1.c1.val, a2.c1.val, a3.c1.val, a4.c1.val, a5.c1.val, a6.c1.val, a7.c1.val, a0.c2.val, a1.c2.val, a2.c2.val, a3.c2.val, a4.c2.val, a5.c2.val, a6.c2.val, a7.c2.val⟩

/-- Transposed native word storage retains every complete scalar lane. -/
theorem Scalar8.get_ofFn (f : Fin 8 → Scalar) (i : Fin 8) :
    (Scalar8.ofFn f).get i = f i := by
  fin_cases i <;> rfl


/-- Projecting each machine-indexed update projects its complete ordered fold. -/
theorem indexFold_hom {α β : Type} (project : α → β) (limit : USize) (f : USize → α → α)
    (g : USize → β → β) (same : ∀ i state, project (f i state) = g i (project state))
    (i : USize) (state : α) :
    project (CompStark.Sumcheck.indexFold limit f i state) =
      CompStark.Sumcheck.indexFold limit g i (project state) := by
  simp only [CompStark.Sumcheck.indexFold_eq]
  exact (List.foldl_hom project (fun state j => (same j.toUSize state).symm)).symm

/-- Eight triples retained as three transposed extension vectors. -/
structure Triple8 where
  /-- First component lanes. -/
  first : Scalar8
  /-- Second component lanes. -/
  second : Scalar8
  /-- Third component lanes. -/
  third : Scalar8

/-- Read one triple lane. -/
@[inline] def Triple8.get (a : Triple8) (i : Fin 8) : Scalar × Scalar × Scalar :=
  (a.first.get i,a.second.get i,a.third.get i)

/-- Load eight triples and transpose their component lanes. -/
@[inline] def Triple8.ofFn (f : Fin 8 → Scalar × Scalar × Scalar) : Triple8 :=
  let a0 := f 0
  let a1 := f 1
  let a2 := f 2
  let a3 := f 3
  let a4 := f 4
  let a5 := f 5
  let a6 := f 6
  let a7 := f 7
  let lane := fun i : Fin 8 => match i with
    | ⟨0,_⟩ => a0
    | ⟨1,_⟩ => a1
    | ⟨2,_⟩ => a2
    | ⟨3,_⟩ => a3
    | ⟨4,_⟩ => a4
    | ⟨5,_⟩ => a5
    | ⟨6,_⟩ => a6
    | ⟨7,_⟩ => a7
  ⟨Scalar8.ofFn (fun i => (lane i).1),Scalar8.ofFn (fun i => (lane i).2.1),Scalar8.ofFn (fun i => (lane i).2.2)⟩

/-- Transposed triple storage retains every complete lane. -/
theorem Triple8.get_ofFn (f : Fin 8 → Scalar × Scalar × Scalar) (i : Fin 8) :
    (Triple8.ofFn f).get i = f i := by
  fin_cases i <;> rfl

/-- The machine fill loop is the ordered sequence of complete scalar stores. -/
theorem fillScalarsLoop_fin (n : Nat) (hn : 8*n < USize.size) (limit : USize)
    (hl : limit.toNat = n) (f : (i : USize) → i.toNat < n → Scalar)
    (i : USize) (table : CompStark.Sumcheck.PackedScalars n) :
    CompStark.Sumcheck.fillScalarsLoop n hn limit hl f i table =
      ((List.finRange n).drop i.toNat).foldl (fun table j =>
        table.write j.val.toUSize (by rw [USize.toNat_ofNat_of_lt' (by have := j.isLt; omega)]; exact j.isLt) hn
          (f j.val.toUSize (by rw [USize.toNat_ofNat_of_lt' (by have := j.isLt; omega)]; exact j.isLt))) table := by
  fun_induction CompStark.Sumcheck.fillScalarsLoop n hn limit hl f i table with
  | case1 i table hi hib ih =>
    rw [List.drop_eq_getElem_cons (by simpa only [List.length_finRange] using hib),List.foldl_cons]
    simp only [List.getElem_finRange,Fin.val_cast,Nat.toUSize,USize.ofNat_toNat]
    rw [ih,CompStark.Sumcheck.successor_nat n hn i hib]
  | case2 i table hi =>
    have bound : (List.finRange n).length ≤ i.toNat := by
      rw [List.length_finRange]
      rw [USize.lt_iff_toNat_lt,hl] at hi
      omega
    rw [List.drop_eq_nil_of_le bound,List.foldl_nil]

/-- Fill transposed coefficient planes from one loaded eight-lane closure per block. -/
@[specialize] def fillEight (n : Nat) (hn : 8*n < USize.size) (load : Nat → Scalar8) :
    CompStark.Sumcheck.PackedScalars n :=
  foldEightLoaded n (fun block => (block,load block)) (fun packed lane table =>
    if bound : packed.1*8+lane.val < n then
      table.write (packed.1*8+lane.val).toUSize (by
        rw [USize.toNat_ofNat_of_lt' (by omega)]; exact bound) hn (packed.2.get lane)
    else table) (CompStark.Sumcheck.PackedScalars.zeros n)

/-- Eight-lane output closures preserve every byte of the scalar packed fill. -/
theorem fillEight_eq (n : Nat) (hn : 8*n < USize.size) (load : Nat → Scalar8)
    (f : (i : USize) → i.toNat < n → Scalar)
    (same : ∀ block lane (bound : block*8+lane.val < n),
      (load block).get lane = f (block*8+lane.val).toUSize (by
        rw [USize.toNat_ofNat_of_lt' (by omega)]; exact bound)) :
    fillEight n hn load = CompStark.Sumcheck.fillScalars n hn f := by
  unfold fillEight
  let reference := fun (table : CompStark.Sumcheck.PackedScalars n) (i : Fin n) =>
    table.write i.val.toUSize (by rw [USize.toNat_ofNat_of_lt' (by have := i.isLt; omega)]; exact i.isLt) hn
      (f i.val.toUSize (by rw [USize.toNat_ofNat_of_lt' (by have := i.isLt; omega)]; exact i.isLt))
  have lanes : ∀ block lane (bound : block*8+lane.val < n) (table : CompStark.Sumcheck.PackedScalars n),
      (if h : block*8+lane.val < n then
        table.write (block*8+lane.val).toUSize (by rw [USize.toNat_ofNat_of_lt' (by omega)]; exact h) hn ((load block).get lane)
      else table) = reference table ⟨block*8+lane.val,bound⟩ := by
    intro block lane bound table
    rw [dite_eq_left bound,same block lane bound]
  rw [foldEightLoaded_eq n _ _ reference lanes,foldFinList,CompStark.Sumcheck.fillScalars,fillScalarsLoop_fin]
  rfl

end LeanVmSecurity.Prover.Bus

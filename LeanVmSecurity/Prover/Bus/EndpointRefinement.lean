/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.Endpoint
public import LeanVmSecurity.Prover.Bus.Honest
public import LeanVmSecurity.Prover.Fast.NativeRefinement

/-! Exact endpoint kernels and reconstruction of the compressed cubic from an honest running claim. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open CompStark.Sumcheck LeanVmSecurity.Field LeanVmSecurity.Protocol
set_option backward.isDefEq.respectTransparency false

/-- Equal projected transitions preserve their projections through an ordered fold. -/
private theorem foldProjection {α β γ δ : Type} (f : β → α → β) (g : γ → α → γ)
    (left : β → δ) (right : γ → δ) (indices : List α)
    (step : ∀ i ∈ indices, ∀ a b, left a = right b → left (f a i) = right (g b i))
    (a : β) (b : γ) (initial : left a = right b) :
    left (indices.foldl f a) = right (indices.foldl g b) := by
  induction indices generalizing a b with
  | nil => exact initial
  | cons i rest ih =>
    exact ih (fun j hj => step j (List.mem_cons_of_mem _ hj)) _ _
      (step i (List.mem_cons_self ..) a b initial)

/-- Omitting the unused high-endpoint products preserves the low endpoint and slope. -/
theorem PackedColumns.endpointZero_row (table : PackedColumns) (count half i : USize) :
    let p := table.rowWith endpointZeroStep count half i
    let q := table.rowWith groupStep count half i
    (p.1, p.2.2) = (q.1, q.2.2) := by
  simp only [PackedColumns.rowWith, indexFold_zero]
  apply foldProjection _ _ (fun p : Scalar × Scalar × Scalar => (p.1, p.2.2))
    (fun p : Scalar × Scalar × Scalar => (p.1, p.2.2)) _ _ _ _ rfl
  intro j _ a b h
  have h0 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h0 h2
  simp only [endpointZeroStep, groupStep, h0, h2]

/-- Omitting the unused low-endpoint products preserves the high endpoint and slope. -/
theorem PackedColumns.endpointOne_row (table : PackedColumns) (count half i : USize) :
    let p := table.rowWith endpointOneStep count half i
    let q := table.rowWith groupStep count half i
    (p.2.1, p.2.2) = (q.2.1, q.2.2) := by
  simp only [PackedColumns.rowWith, indexFold_zero]
  apply foldProjection _ _ (fun p : Scalar × Scalar × Scalar => (p.2.1, p.2.2))
    (fun p : Scalar × Scalar × Scalar => (p.2.1, p.2.2)) _ _ _ _ rfl
  intro j _ a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  simp only [endpointOneStep, groupStep, h1, h2]

/-- The two-point packed kernel equals the selected endpoint and slope of the complete cofactor. -/
theorem PackedColumns.endpointRound_refines (table : PackedColumns) (count : USize)
    (equality : ScalarBuffer) (atOne : Bool) :
    let p := table.round count equality
    let q := table.endpointRound count equality atOne
    (q[0].toField, q[1].toField) =
      ((if atOne then p[0].toField + p[1].toField + p[2].toField else p[0].toField), p[2].toField) := by
  cases atOne <;>
    simp only [PackedColumns.endpointRound, Bool.false_eq_true, ↓reduceIte,
      PackedColumns.endpointRoundWith, PackedColumns.round, PackedColumns.roundWith,
      indexFold_zero, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ]
  · apply foldProjection _ _ (fun p : Scalar × Scalar => (p.1.toField, p.2.toField))
      (fun p : Scalar × Scalar × Scalar => (p.1.toField, p.2.2.toField)) _ _ _ _ rfl
    intro i _ a b h
    have row := table.endpointZero_row count (table.height / 2).toUSize i.toUSize
    have h0 := congrArg Prod.fst row
    have h2 := congrArg Prod.snd row
    have p0 := congrArg Prod.fst h
    have p2 := congrArg Prod.snd h
    dsimp only at h0 h2 p0 p2
    simp only [roundStep, add_toField, mul_toField, h0, h2, p0, p2]
  · apply foldProjection _ _ (fun p : Scalar × Scalar => (p.1.toField, p.2.toField))
      (fun p : Scalar × Scalar × Scalar =>
        (p.1.toField + p.2.1.toField + p.2.2.toField, p.2.2.toField)) _ _ _ _ ?_
    · intro i _ a b h
      have row := table.endpointOne_row count (table.height / 2).toUSize i.toUSize
      have h1 := congrArg Prod.fst row
      have h2 := congrArg Prod.snd row
      have p0 := congrArg Prod.fst h
      have p2 := congrArg Prod.snd h
      dsimp only at h1 h2 p0 p2
      simp only [roundStep, add_toField, mul_toField, h1, h2, p0, p2]
      apply Prod.ext
      · dsimp only
        ring_nf
        simp only [CharTwo.ofNat_eq_mod (R := E)]; norm_num
      · rfl
    · simp only [zero_toField, add_zero]

/-- Endpoint reconstruction returns the same transmitted cubic under the running-claim invariant. -/
theorem endpointCubic_refines (z claim waiting : Scalar) (p : Vector Scalar 3)
    (honest : claim.toField = p[0].toField + z.toField * (p[1].toField + p[2].toField) + waiting.toField) :
    endpointCubic z claim waiting
      (if equal z zero then add (add p[0] p[1]) p[2] else p[0]) p[2] = compressedCubic z p := by
  apply Vector.ext
  intro i hi
  have bound : i < 3 := by simpa only [Vector.size] using hi
  by_cases hz : equal z zero = true
  · have zero : z.toField = 0 := (equal_iff z _).mp hz
    have hc : claim.toField + waiting.toField = p[0].toField := by
      rw [zero, zero_mul, add_zero] at honest
      rw [honest]
      simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    interval_cases i <;> apply BF64.WordExt3.toField_injective <;>
      simp only [endpointCubic, hz, ↓reduceIte, compressedCubic, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
        add_toField, mul_toField, one_toField, zero, hc];
      ring_nf; simp only [CharTwo.ofNat_eq_mod (R := E)]; norm_num
  · have nz : z.toField ≠ 0 := fun h => hz ((equal_iff z _).mpr h)
    have recovered :
        (claim.toField + waiting.toField + ((1 : E) + z.toField) * p[0].toField) * z.toField⁻¹ =
          p[0].toField + p[1].toField + p[2].toField := by
      rw [honest]
      field_simp [nz]
      ring_nf
      simp only [CharTwo.ofNat_eq_mod (R := E)]; norm_num
    interval_cases i <;> apply BF64.WordExt3.toField_injective <;>
      simp only [endpointCubic, hz, Bool.false_eq_true, ↓reduceIte, compressedCubic,
        Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
        add_toField, mul_toField, one_toField, Fast.Native.inverse_eq, recovered];
      ring_nf; simp only [CharTwo.ofNat_eq_mod (R := E)]; norm_num

/-- Native Horner evaluation is the protocol's reconstructed compressed-cubic evaluation. -/
theorem evaluateCubic_refines (claim : Scalar) (coeffs : Vector Scalar 3) (r : Scalar) :
    (evaluateCubic claim coeffs r).toField =
      Protocol.TableSumcheck.messageOps.evaluate claim.toField
        (coeffs[0].toField, ![coeffs[1].toField, coeffs[2].toField]) r.toField := by
  simp only [evaluateCubic, add_toField, mul_toField, Protocol.TableSumcheck.messageOps,
    Sumcheck.compressedOps, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, CharTwo.sub_eq_add, CharTwo.two_eq_zero, zero_mul, add_zero]
  ring

end LeanVmSecurity.Prover.Bus

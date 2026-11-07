/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNative
public import LeanVmSecurity.Prover.PcsDuplex

/-! Field refinements of the native combined-opening arithmetic. -/
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus

/-- Native constant messages are exactly the low-endpoint product sums. -/
theorem round_constant (table weight : Array Scalar) (width : Nat) :
    (round table weight width)[0]!.toField =
      ∑ i : Fin (table.size / (2*width) * width),
        table[(CompStark.Pcs.roundLow _ width i).val]!.toField *
        weight[(CompStark.Pcs.roundLow _ width i).val]!.toField := by
  rw [getElem!_pos (round table weight width) 0 (show 0 < (round table weight width).size by
    simp only [round, Vector.size_toArray]; decide)]
  have result := CompStark.Pcs.roundCoefficients_constant (table.size / (2*width)) width
    (Vector.ofFn fun i => table[i.val]!) (Vector.ofFn fun i => weight[i.val]!)
  simpa only [round, Vector.getElem_toArray, Fin.getElem_fin,
    Vector.getElem_ofFn] using result

/-- Native quadratic messages are the product of the endpoint differences in characteristic two. -/
theorem round_quadratic (table weight : Array Scalar) (width : Nat) :
    (round table weight width)[1]!.toField =
      ∑ i : Fin (table.size / (2*width) * width),
        (table[(CompStark.Pcs.roundLow _ width i).val]!.toField +
          table[(CompStark.Pcs.roundHigh _ width i).val]!.toField) *
        (weight[(CompStark.Pcs.roundLow _ width i).val]!.toField +
          weight[(CompStark.Pcs.roundHigh _ width i).val]!.toField) := by
  rw [getElem!_pos (round table weight width) 1 (show 1 < (round table weight width).size by
    simp only [round, Vector.size_toArray]; decide)]
  have result := CompStark.Pcs.roundCoefficients_quadratic (table.size / (2*width)) width
    (Vector.ofFn fun i => table[i.val]!) (Vector.ofFn fun i => weight[i.val]!)
  simpa only [round, Vector.getElem_toArray, Fin.getElem_fin,
    Vector.getElem_ofFn] using result

/-- The witness fold is exactly the affine restriction at the sampled field coordinate. -/
theorem fold_table (table weight : Array Scalar) (width : Nat) (r : Scalar)
    (i : Fin (table.size / (2*width) * width)) :
    ((fold table weight width r).1)[i.val]!.toField =
      (1-r.toField) * table[2*(i.val/width)*width+i.val%width]!.toField +
        r.toField * table[(2*(i.val/width)+1)*width+i.val%width]!.toField := by
  rw [getElem!_pos (fold table weight width r).1 i.val (show i.val < (fold table weight width r).1.size by
    simp only [fold, Vector.size_toArray]; exact i.isLt)]
  have result := CompStark.Sumcheck.fold_refines r (table.size/(2*width)) width
    (Vector.ofFn fun i => table[i.val]!) i
  simpa only [fold, Vector.getElem_toArray, Fin.getElem_fin,
    Vector.getElem_ofFn] using result

/-- The accumulated weight follows the same affine restriction as the witness. -/
theorem fold_weight (table weight : Array Scalar) (width : Nat) (r : Scalar)
    (i : Fin (table.size / (2*width) * width)) :
    ((fold table weight width r).2)[i.val]!.toField =
      (1-r.toField) * weight[2*(i.val/width)*width+i.val%width]!.toField +
        r.toField * weight[(2*(i.val/width)+1)*width+i.val%width]!.toField := by
  rw [getElem!_pos (fold table weight width r).2 i.val (show i.val < (fold table weight width r).2.size by
    simp only [fold, Vector.size_toArray]; exact i.isLt)]
  have result := CompStark.Sumcheck.fold_refines r (table.size/(2*width)) width
    (Vector.ofFn fun i => weight[i.val]!) i
  simpa only [fold, Vector.getElem_toArray, Fin.getElem_fin,
    Vector.getElem_ofFn] using result

/-- A pending claim is accumulated with its exact shared batching power. -/
theorem accumulate_refines (weight incoming : Array Scalar) (scale : Scalar) (i : Fin weight.size) :
    (accumulate weight incoming scale)[i.val]!.toField =
      weight[i.val]!.toField + scale.toField * incoming[i.val]!.toField := by
  rw [getElem!_pos (accumulate weight incoming scale) i.val (show i.val < (accumulate weight incoming scale).size by
    simp only [accumulate, Vector.size_toArray]; exact i.isLt)]
  have result := CompStark.Pcs.addScaled_refines (CompStark.Sumcheck.prepare scale)
    (Vector.ofFn fun i : Fin weight.size => weight[i.val]!)
    (Vector.ofFn fun i : Fin weight.size => incoming[i.val]!) i
  simpa only [accumulate, Vector.getElem_toArray, Fin.getElem_fin,
    Vector.getElem_ofFn, CompStark.Sumcheck.prepare] using result

/-- Physical scalar words interpret as the production extension limbs. -/
theorem scalar_lanes (a b c : UInt64) :
    (WordExt3.mk ⟨a⟩ ⟨b⟩ ⟨c⟩).toField =
      E.ofLimbs (Semantics.wordLane a) (Semantics.wordLane b) (Semantics.wordLane c) := by
  apply E.ext
  intro i
  fin_cases i <;> rfl

/-- Generic duplex sampling carries the exact production scalar and successor capacity. -/
theorem native_sample (writer : Bus.Writer) :
    let native : Keccak.Writer :=
      ⟨PcsTransport.duplexState writer.state, writer.stream, writer.challenges⟩
    ((native.sample).1.toField, (native.sample).2.state) =
      ((writer.sample).1.toField, PcsTransport.duplexState (writer.sample).2.state) := by
  have result := PcsTransport.sample_transport writer.state
  simpa only [Keccak.Writer.sample, Bus.Writer.sample, WordExt3.toField_ofField, scalar_lanes, PcsTransport.rate] using result

/-- Scalar framing preserves all three physical limbs and its production domain. -/
theorem scalar_frame (a : Scalar) :
    (Transcript.Item.scalar a.toField).lanes.toArray = #[a.c0.val, a.c1.val, a.c2.val, 1] := by
  cases a
  rfl

/-- Native writes preserve the Bus writer's complete materialized duplex state. -/
theorem native_write (writer : Bus.Writer) (a : Scalar) :
    let native : Keccak.Writer :=
      ⟨PcsTransport.duplexState writer.state, writer.stream, writer.challenges⟩
    (native.write a).state = PcsTransport.duplexState (writer.write a).state := by
  have result := PcsTransport.absorb_transport writer.state (.scalar a.toField)
  simpa only [Keccak.Writer.write, Bus.Writer.write, scalar_frame, PcsTransport.rate] using result

end LeanVmSecurity.Prover.PcsNative

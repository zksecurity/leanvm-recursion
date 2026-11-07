/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.Honest

/-! Restrictions of the four interleaved child tables throughout a GKR layer. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- A one-variable multilinear extension is its affine line through the Boolean values. -/
private theorem mle_singleton (f : Nat → E) (r : E) :
    Protocol.mle 1 f [r] = (1 - r) * f 0 + r * f 1 := by
  change (∑ i : Fin 2, f i.val * ∏ k : Fin 1,
    eqFactor ([r].getD k.val 0) (bit i.val k.val)) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.prod_univ_one, Fin.val_zero, Fin.val_one,
    List.getD_cons_zero]
  rw [show bit 0 0 = (0 : E) from rfl, show bit 1 0 = (1 : E) from rfl]
  simp only [eqFactor, sub_zero, sub_self, mul_one, mul_zero, zero_add, add_zero]
  ring

/-- Appending a high coordinate interpolates the two contiguous low-coordinate blocks. -/
private theorem mle_snoc (f : Nat → E) (point : List Scalar) (r : Scalar) :
    Protocol.mle (point.length + 1) f ((point ++ [r]).map BF64.WordExt3.toField) =
      (1 - r.toField) * Protocol.mle point.length f (point.map BF64.WordExt3.toField) +
        r.toField * Protocol.mle point.length (fun i => f (i + 2 ^ point.length))
          (point.map BF64.WordExt3.toField) := by
  rw [List.map_append]
  have h := Protocol.GrandProduct.mle_append f (point.map BF64.WordExt3.toField) [r.toField]
  simp only [List.length_map, List.length_singleton, mle_singleton, Nat.mul_zero,
    Nat.add_zero, Nat.mul_one] at h
  exact h

/-- Each live child coordinate is the source table restricted at the sampled parent prefix. -/
def ChildRestriction (source : Nat → E) (point : List Scalar) (remaining : Nat)
    (values : Array Scalar) : Prop :=
  values.size = 4 * 2 ^ remaining ∧
    ∀ i < 2 ^ remaining, ∀ c < 4,
      values[4 * i + c]!.toField =
        Protocol.mle point.length
          (fun b => source (c + 4 * (b + 2 ^ point.length * i)))
          (point.map BF64.WordExt3.toField)

/-- Before any challenge, the child invariant is exactly the dense interleaved source table. -/
theorem childRestriction_initial (source : Nat → E) (remaining : Nat) (values : Array Scalar)
    (size : values.size = 4 * 2 ^ remaining)
    (entries : ∀ i < values.size, values[i]!.toField = source i) :
    ChildRestriction source [] remaining values := by
  refine ⟨size, ?_⟩
  intro i hi c hc
  simp only [List.length_nil, List.map_nil, pow_zero, one_mul, Nat.zero_add,
    Protocol.GrandProduct.mle_zero]
  rw [entries _ (by rw [size]; omega)]
  congr 1
  omega

/-- Padding the explicit child prefix with identities establishes the full layer's initial invariant. -/
theorem childRestriction_padded (remaining : Nat) (explicit : Array Scalar)
    (fits : explicit.size ≤ 4 * 2 ^ remaining) :
    ChildRestriction (fun i => (explicit[i]?.getD one).toField) [] remaining
      (explicit ++ Array.replicate (4 * 2 ^ remaining - explicit.size) one) := by
  apply childRestriction_initial
  · simp only [Array.size_append, Array.size_replicate]
    omega
  · intro i hi
    rw [getElem!_pos _ i hi]
    by_cases small : i < explicit.size
    · rw [Array.getElem_append_left small, Array.getElem?_eq_getElem small]
      rfl
    · rw [Array.getElem_append_right (by omega)]
      have none : explicit[i]? = none := Array.getElem?_eq_none (by omega)
      simp only [Array.getElem_replicate, none, Option.getD_none]

/-- Every scalar-array fold advances the complete child restriction invariant by one coordinate. -/
theorem childRestriction_fold (source : Nat → E) (point : List Scalar) (remaining : Nat)
    (values : Array Scalar) (h : ChildRestriction source point (remaining + 1) values)
    (r : Scalar) :
    ChildRestriction source (point ++ [r]) remaining
      (foldChildren values (CompStark.Sumcheck.prepare r)) := by
  have half : values.size / 8 = 2 ^ remaining := by
    rw [h.1, pow_succ]
    omega
  refine ⟨by simp only [foldChildren, Vector.size_toArray, half]; omega, ?_⟩
  intro i hi c hc
  have index : 4 * i + c < values.size / 8 * 4 := by rw [half]; omega
  rw [foldChildren_refines values r ⟨4 * i + c, index⟩]
  have div : (4 * i + c) / 4 = i := by omega
  have mod : (4 * i + c) % 4 = c := by omega
  simp only [div, mod]
  have lo := h.2 (2 * i) (by rw [pow_succ]; omega) c hc
  have high := h.2 (2 * i + 1) (by rw [pow_succ]; omega) c hc
  have lidx : 4 * (2 * i) + c = 8 * i + c := by omega
  have hidx : 4 * (2 * i + 1) + c = 8 * i + 4 + c := by omega
  rw [lidx] at lo
  rw [hidx] at high
  rw [lo, high]
  simp only [List.length_append, List.length_singleton]
  rw [mle_snoc]
  apply congrArg₂ (fun a b : E => (1 - r.toField) * a + r.toField * b)
  · apply congrArg (fun f : Nat → E => Protocol.mle point.length f (point.map BF64.WordExt3.toField))
    funext b
    congr 1
    rw [pow_succ]
    ring
  · apply congrArg (fun f : Nat → E => Protocol.mle point.length f (point.map BF64.WordExt3.toField))
    funext b
    congr 1
    rw [pow_succ]
    ring

/-- The packed four-child fold advances the same invariant without an unpacking assumption. -/
theorem childRestriction_foldPacked (source : Nat → E) (point : List Scalar) (remaining : Nat)
    (values : ScalarBuffer) (h : ChildRestriction source point (remaining + 1) values.toArray)
    (r : Scalar) :
    ChildRestriction source (point ++ [r]) remaining
      (values.foldChildren (CompStark.Sumcheck.prepare r)).toArray := by
  rw [ScalarBuffer.foldChildren_refines]
  have step := childRestriction_fold source point remaining values.toArray h r
  unfold foldChildren at step
  rw [ScalarBuffer.size_toArray] at step
  exact step

/-- The ordered sequence of packed folds retains all four child evaluations at every prefix. -/
theorem childRestriction_folds (source : Nat → E) (point challenges : List Scalar)
    (remaining : Nat) (values : ScalarBuffer)
    (h : ChildRestriction source point (remaining + challenges.length) values.toArray) :
    ChildRestriction source (point ++ challenges) remaining
      ((challenges.foldl (fun table r => table.foldChildren (CompStark.Sumcheck.prepare r)) values).toArray) := by
  induction challenges generalizing point values with
  | nil => simpa only [List.length_nil, Nat.add_zero, List.append_nil, List.foldl_nil] using h
  | cons r rs ih =>
    rw [List.foldl_cons]
    have step := childRestriction_foldPacked source point (remaining + rs.length) values
      (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h) r
    have rest := ih (point ++ [r]) _ step
    simpa only [List.append_assoc, List.singleton_append] using rest


/-- At the end of a layer, the four retained scalars are exactly its restricted child values. -/
theorem childRestriction_terminal (source : Nat → E) (point : List Scalar)
    (values : Array Scalar) (h : ChildRestriction source point 0 values) (c : Fin 4) :
    values[c.val]!.toField = Protocol.mle point.length
      (fun b => source (c.val + 4 * b)) (point.map BF64.WordExt3.toField) := by
  have hc := h.2 0 (by decide) c.val c.isLt
  simpa only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] using hc

/-- Two Boolean coordinates evaluate by the same nested interpolation as the GKR child tail. -/
private theorem mle_pair (source : Nat → E) (low high : E) :
    Protocol.mle 2 source [low, high] =
      (1 - high) * ((1 - low) * source 0 + low * source 1) +
        high * ((1 - low) * source 2 + low * source 3) := by
  have h := Protocol.GrandProduct.mle_append source [low] [high]
  simpa only [List.length_singleton, List.cons_append, List.nil_append,
    mle_singleton, pow_one, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceAdd] using h

/-- Interpolating a complete packed tail gives the source MLE at the physical recycled point. -/
theorem childRestriction_interpolate (source : Nat → E) (point : List Scalar)
    (values : Array Scalar) (h : ChildRestriction source point 0 values) (low high : Scalar) :
    (interpolate (interpolate values[0]! values[1]! low)
      (interpolate values[2]! values[3]! low) high).toField =
        Protocol.mle (point.length + 2) source
          (([low, high] ++ point).map BF64.WordExt3.toField) := by
  have t0 := childRestriction_terminal source point values h 0
  have t1 := childRestriction_terminal source point values h 1
  have t2 := childRestriction_terminal source point values h 2
  have t3 := childRestriction_terminal source point values h 3
  simp only [Fin.val_zero, Fin.val_one,
    show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl] at t0 t1 t2 t3
  simp only [interpolate_toField]
  rw [t0, t1, t2, t3, List.map_append]
  simp only [List.map_cons, List.map_nil]
  have split := Protocol.GrandProduct.mle_append source [low.toField, high.toField]
    (point.map BF64.WordExt3.toField)
  simp only [List.length_cons, List.length_nil, List.length_map, Nat.reduceAdd] at split
  rw [show point.length + 2 = 2 + point.length by omega, split]
  simp only [mle_pair, show (2 : Nat) ^ 2 = 4 from by decide, Nat.zero_add]
  simp only [Protocol.mle_add, Protocol.mle_smul]

end
end LeanVmSecurity.Prover.Bus

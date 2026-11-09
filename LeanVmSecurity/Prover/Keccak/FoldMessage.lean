/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Keccak.Refinement

/-! Complete row restrictions with immediate accumulation of the following pack message. -/
set_option maxRecDepth 32768
@[expose] public section
namespace LeanVmSecurity.Prover.Keccak
open LeanVmSecurity.Keccak BF64

/-- Restrict coordinates in store order and consume each completed pair of output rows. -/
def foldEndpointRows (source : PackedE) (map : CompStark.Sumcheck.Prepared)
    (weights constants eq : Array W) : Nat → PackedE → W × W → PackedE × (W × W)
  | 0,out,sums => (out,sums)
  | n+1,out,sums =>
    let out := out.set n (foldPackedCell source 1600 map n)
    let sums := if whole : n%3200 = 0 ∧ n+3200 ≤ out.size then
      let endpoints := packRowEndpointsNative out weights constants (n/3200) (by omega) 0 0 0 0 0 0 0
      (WordExt3.add sums.1 (WordExt3.mul eq[n/3200]! endpoints.1),
        WordExt3.add sums.2 (WordExt3.mul eq[n/3200]! endpoints.2))
      else sums
    foldEndpointRows source map weights constants eq n out sums

/-- Consuming completed rows preserves the exact complete restriction buffer. -/
theorem foldEndpointRows_table (source : PackedE) (map : CompStark.Sumcheck.Prepared)
    (weights constants eq : Array W) (n : Nat) (out : PackedE) (sums : W × W) :
    (foldEndpointRows source map weights constants eq n out sums).1 =
      foldPackedLoop source 1600 map n out := by
  induction n generalizing out sums with
  | zero => rfl
  | succ n ih => simp only [foldEndpointRows,ih,foldPackedLoop]

/-- One pass returns the restricted table and the following round's two unscaled endpoints. -/
def foldEndpoints (source : PackedE) (r : W) (weights constants eq : Array W) : PackedE × (W × W) :=
  let count := source.size/3200*1600
  foldEndpointRows source (CompStark.Sumcheck.prepare r) weights constants eq count
    (PackedE.zeros count) (lane 0,lane 0)

/-- Fused restriction retains every output byte of the scalar restriction specification. -/
theorem foldEndpoints_table (source : PackedE) (r : W) (weights constants eq : Array W) :
    (foldEndpoints source r weights constants eq).1 = foldPacked source 1600 r :=
  foldEndpointRows_table source (CompStark.Sumcheck.prepare r) weights constants eq _ _ _

/-- A pack endpoint row depends only on its two retained input rows. -/
theorem packRowEndpoints_congr (left right : PackedE) (weights constants : Array W) (row j : Nat)
    (z0 z1 z2 i0 i1 i2 : UInt64)
    (same : ∀ position, position < 3200 → left.get (3200*row+position) = right.get (3200*row+position)) :
    packRowEndpoints left weights constants row j z0 z1 z2 i0 i1 i2 =
      packRowEndpoints right weights constants row j z0 z1 z2 i0 i1 i2 := by
  conv_lhs => rw [packRowEndpoints]
  conv_rhs => rw [packRowEndpoints]
  split
  · rename_i bound
    have shifted (k : Nat) : shift j k < 1600 := (Gkr.along ⟨j,bound⟩ k).isLt
    have low1 := same (shift j 1) (by have := shifted 1; omega)
    have high1 := same (1600+shift j 1) (by have := shifted 1; omega)
    have low2 := same (shift j 2) (by have := shifted 2; omega)
    have high2 := same (1600+shift j 2) (by have := shifted 2; omega)
    simp only [← Nat.add_assoc] at high1 high2
    rw [low1,high1,low2,high2]
    exact packRowEndpoints_congr left right weights constants row (j+1) _ _ _ _ _ _ same
  · rfl
termination_by 1600-j

/-- Earlier coordinate stores leave a completed pair of output rows unchanged. -/
theorem packRowEndpoints_foldPrefix (source : PackedE) (map : CompStark.Sumcheck.Prepared)
    (weights constants : Array W) (out : PackedE) (n : Nat)
    (whole : n%3200 = 0) (bound : n+3200 ≤ out.size) :
    packRowEndpoints (foldPackedLoop source 1600 map n out) weights constants (n/3200) 0 0 0 0 0 0 0 =
      packRowEndpoints out weights constants (n/3200) 0 0 0 0 0 0 0 := by
  apply packRowEndpoints_congr
  intro position hp
  have aligned : 3200*(n/3200) = n := by omega
  rw [aligned,foldPackedLoop_get source 1600 map n out (by omega) _ (by omega)]
  rw [ite_eq_right (by omega)]

/-- Equality-weighted endpoint contribution of one completed pair of rows. -/
def endpointRow (table : PackedE) (weights constants eq : Array W) (row : Nat) : W × W :=
  let endpoints := packRowEndpoints table weights constants row 0 0 0 0 0 0 0
  (WordExt3.mul eq[row]! endpoints.1,WordExt3.mul eq[row]! endpoints.2)

/-- Add one complete endpoint contribution to both retained accumulators. -/
def addEndpoints (sums contribution : W × W) : W × W :=
  (WordExt3.add sums.1 contribution.1,WordExt3.add sums.2 contribution.2)

/-- Descending row-pair accumulation in the exact fused store order. -/
def endpointRows (table : PackedE) (weights constants eq : Array W) : Nat → W × W → W × W
  | 0,sums => sums
  | n+1,sums => endpointRows table weights constants eq n (addEndpoints sums (endpointRow table weights constants eq n))

/-- Number of complete row pairs whose low coordinate has not yet been stored. -/
def pendingEndpointRows (n size : Nat) : Nat := min ((n+3199)/3200) (size/3200)

/-- Completed row consumption equals a full endpoint accumulation over the restricted table. -/
theorem foldEndpointRows_endpoints (source : PackedE) (map : CompStark.Sumcheck.Prepared)
    (weights constants eq : Array W) (n : Nat) (out : PackedE) (sums : W × W) (bound : n ≤ out.size) :
    (foldEndpointRows source map weights constants eq n out sums).2 =
      endpointRows (foldPackedLoop source 1600 map n out) weights constants eq
        (pendingEndpointRows n out.size) sums := by
  induction n generalizing out sums with
  | zero => rfl
  | succ n ih =>
    let next := out.set n (foldPackedCell source 1600 map n)
    have size : next.size = out.size := PackedE.size_set out n _ (by omega)
    rw [foldEndpointRows,ih _ _ (by change n ≤ next.size; omega),foldPackedLoop]
    change endpointRows (foldPackedLoop source 1600 map n next) weights constants eq
      (pendingEndpointRows n next.size) _ = _
    rw (occs := .pos [1]) [size]
    split
    · rename_i whole
      have aligned := whole.1
      have enough : n+3200 ≤ next.size := whole.2
      have old : pendingEndpointRows (n+1) out.size = n/3200+1 := by
        unfold pendingEndpointRows
        omega
      have new : pendingEndpointRows n out.size = n/3200 := by
        unfold pendingEndpointRows
        omega
      rw [old,new,endpointRows]
      congr 1
      rw [packRowEndpointsNative_eq]
      simp only [USize.toNat_zero]
      rw [← packRowEndpoints_foldPrefix source map weights constants next n aligned enough]
      rfl
    · rename_i incomplete
      have unchanged : pendingEndpointRows (n+1) out.size = pendingEndpointRows n out.size := by
        unfold pendingEndpointRows
        change ¬(n%3200 = 0 ∧ n+3200 ≤ next.size) at incomplete
        omega
      rw [unchanged]

/-- Endpoint contributions commute at every pair of retained accumulators. -/
theorem addEndpoints_right_comm (sums a b : W × W) :
    addEndpoints (addEndpoints sums a) b = addEndpoints (addEndpoints sums b) a := by
  apply Prod.ext <;> apply WordExt3.toField_injective <;>
    simp only [addEndpoints,WordExt3.toField_add] <;> ring

/-- Descending row consumption is an ordered fold over the reversed row list. -/
theorem endpointRows_reverse (table : PackedE) (weights constants eq : Array W) (n : Nat) (sums : W × W) :
    endpointRows table weights constants eq n sums =
      (List.range n).reverse.foldl (fun sums row => addEndpoints sums (endpointRow table weights constants eq row)) sums := by
  induction n generalizing sums with
  | zero => rfl
  | succ n ih =>
    rw [endpointRows,List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.foldl_cons,ih]

/-- Reversing the row-pair traversal preserves both complete endpoint sums. -/
theorem endpointRows_forward (table : PackedE) (weights constants eq : Array W) (n : Nat) (sums : W × W) :
    endpointRows table weights constants eq n sums =
      (List.range n).foldl (fun sums row => addEndpoints sums (endpointRow table weights constants eq row)) sums := by
  rw [endpointRows_reverse]
  apply (List.reverse_perm (List.range n)).foldl_eq'
  intro a ha b hb sums
  exact addEndpoints_right_comm sums _ _

/-- The complete production endpoint sum is its ordered row-pair fold. -/
theorem packEndpoints_as_fold (table : PackedE) (weights constants eq : Array W) :
    packEndpoints table weights constants eq =
      (List.range (table.size/3200)).foldl
        (fun sums row => addEndpoints sums (endpointRow table weights constants eq row)) (lane 0,lane 0) := by
  simp only [packEndpoints,packRowEndpointsNative_eq,forIn'_eq_forIn,
    Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,pure_bind,Id.run_pure,
    Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,← List.range_eq_range',USize.toNat_zero]
  rfl

/-- Fused completed-row accumulation preserves both endpoints of the following message. -/
theorem foldEndpoints_message (source : PackedE) (r : W) (weights constants eq : Array W) :
    (foldEndpoints source r weights constants eq).2 =
      packEndpoints (foldPacked source 1600 r) weights constants eq := by
  unfold foldEndpoints
  rw [foldEndpointRows_endpoints _ _ _ _ _ _ _ _ (by rfl)]
  have pending : pendingEndpointRows (source.size/3200*1600) (PackedE.zeros (source.size/3200*1600)).size =
      (source.size/3200*1600)/3200 := by
    unfold pendingEndpointRows
    change min (((source.size/3200*1600)+3199)/3200) ((source.size/3200*1600)/3200) = _
    omega
  rw [pending,endpointRows_forward,packEndpoints_as_fold,foldPacked_size]
  rfl

end LeanVmSecurity.Prover.Keccak

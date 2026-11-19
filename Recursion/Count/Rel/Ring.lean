/-
  Recursion.Count.Rel.Ring

  The counted column claims and ring switching's alive condition decide leanVM's, within their
  prices.
-/

module

public import RecursionStatement.Count.Rel.Ring
public import Recursion.Count.Rel.Pub

/-!
# The column claims and ring switching, counted: values and steps

`columnClaimsHoldC` decides `ColumnClaimsHold` and `ringAliveC` decides `RingAlive`
(`columnClaimsHoldC_iff`, `ringAliveC_iff`); on a stack of at most `30` variables, at most `550`
claims, a point of at most `36` coordinates and a slice table of at most `2^30` words,
`ringAliveC` is within `ringAlivePrice` (`ringAliveC_steps_le`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Ring
open LeanVM.Protocol.KeccakGkr Recursion.Counted

@[expose] public section

theorem stackClaimC_iff (layout : Verifier.Layout) (c : ColumnClaim) (q : Column layout.stackLog) :
    (stackClaimC layout c q).val = true ↔
      StackClaim.Holds layout.stackLog (c.stackClaim layout) q := by
  simp only [stackClaimC, bind_val, priced_val]
  rw [eqStackHoldsC_iff]
  unfold StackClaim.Holds ColumnClaim.stackClaim
  have h : ∀ x : ℕ, eqEval (((layout.placement c.column).stackPoint c.point layout.stackLog).take
      layout.stackLog) (boolPoint layout.stackLog x) =
      eqEval ((layout.placement c.column).stackPoint c.point layout.stackLog)
        (boolPoint layout.stackLog x) := fun x ↦ by
    have := eqEval_take ((layout.placement c.column).stackPoint c.point layout.stackLog)
      (boolPoint layout.stackLog x)
    rwa [length_boolPoint] at this
  simp only [h]

theorem columnClaimsHoldC_iff (layout : Verifier.Layout) (cs : List ColumnClaim)
    (q : Column layout.stackLog) :
    (columnClaimsHoldC layout cs q).val = true ↔ ColumnClaimsHold layout cs q := by
  simp only [columnClaimsHoldC, all_val, List.all_eq_true, stackClaimC_iff, ColumnClaimsHold]

theorem sliceExtC_val {col : ℕ → Counted K} {col' : ℕ → K} (hcol : ∀ n, (col n).val = col' n)
    (h : ℕ) (pt : List E) (i : ℕ) : (sliceExtC h col pt i).val = sliceExt h col' pt i := by
  simp only [sliceExtC, sumRange_val, bind_val, priced_val, hcol, sliceExt]

theorem ringErrC_val {col : ℕ → Counted K} {col' : ℕ → K} (hcol : ∀ n, (col n).val = col' n)
    (h : ℕ) (pt sv : List E) (i : Fin 64) :
    (ringErrC h col pt sv i).val = ringErr h col' pt sv i := by
  simp only [ringErrC, bind_val, getD_val, sliceExtC_val hcol, step_val, ringErr]

theorem frobMapC_val : ∀ (st : List (ℕ × E)) (a : E), (frobMapC st a).val = frobMap st a
  | [], _ => rfl
  | (s, f) :: st, a => by
    simp only [frobMapC, bind_val, pow_val, priced_val, frobMapC_val st, frobMap]

theorem ringAliveC_iff (layout : Verifier.Layout) (claims : List ColumnClaim) (h₅ : ℕ)
    (pt sv acc : List E) (q : Column layout.stackLog) :
    (ringAliveC layout claims h₅ pt sv acc q).val = true ↔
      RingAlive layout claims h₅ pt sv acc q := by
  unfold ringAliveC RingAlive
  rw [andC_val, Bool.and_eq_true, columnClaimsHoldC_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [bind_val, priced_val, ofFn_val, pow_val, range_val, all_val, List.all_eq_true,
    List.mem_range, step_val, decide_eq_true_iff, sumFin_val, Vector.get_ofFn,
    ringErrC_val (col := fun n ↦ priced 2 (q.values.toArray.getD
      ((layout.placement qkeccak).index + n) 0)) (col' := qkOf layout q) (fun n ↦ rfl),
    frobMapC_val, frobPair, ringW]

/-! ## Steps -/

theorem powPrice_lt_64 {e : ℕ} (he : e < 64) : powPrice e ≤ 13 := by
  have := powPrice_lt_pow (κ := 6) he
  unfold powPrice at *
  rcases Nat.eq_zero_or_pos e with rfl | hpos
  · simp
  · have := Nat.log_lt_of_lt_pow hpos.ne' (show e < 2 ^ 6 from he)
    omega

theorem powPrice_two_pow (s : ℕ) : powPrice (2 ^ s) = 2 * (s + 1) + 1 := by
  unfold powPrice
  rw [Nat.log_pow (by norm_num)]

theorem stackClaimC_steps_le (layout : Verifier.Layout) (hμ : layout.stackLog ≤ 30)
    (c : ColumnClaim) (q : Column layout.stackLog) : (stackClaimC layout c q).steps ≤ stackClaimPrice := by
  have h1 := eqStackHoldsC_steps_le layout.stackLog (((layout.placement c.column).stackPoint c.point
    layout.stackLog).take layout.stackLog) c.value q
  have h2 : 2 ^ layout.stackLog * (4 * layout.stackLog + 7) ≤ 2 ^ 30 * (4 * 30 + 7) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hμ) (by omega)
  simp only [stackClaimC, bind_steps, priced_steps, priced_val]
  unfold stackClaimPrice
  omega

theorem columnClaimsHoldC_steps_le (layout : Verifier.Layout) (hμ : layout.stackLog ≤ 30)
    (cs : List ColumnClaim) (hcs : cs.length ≤ 550) (q : Column layout.stackLog) :
    (columnClaimsHoldC layout cs q).steps ≤ 550 * (stackClaimPrice + 1) + 1 :=
  (all_steps_le _ _ _ fun c _ ↦ stackClaimC_steps_le layout hμ c q).trans
    (by have := Nat.mul_le_mul_right (stackClaimPrice + 1) hcs; omega)

theorem frobMapC_steps_le : ∀ (st : List (ℕ × E)) (a : E), (∀ p ∈ st, p.1 ≤ 32) →
    (frobMapC st a).steps ≤ st.length * 160 + 1
  | [], _, _ => by simp [frobMapC]
  | (s, f) :: st, a, h => by
    have hs : s ≤ 32 := h (s, f) (by simp)
    have ih := frobMapC_steps_le st (a + f * a ^ 2 ^ s) fun p hp ↦ h p (by simp [hp])
    have h1 := pow_steps_le (2 : ℕ) s
    have h2 := pow_steps_le a (2 ^ s)
    have h3 := powPrice_le_two_mul s
    rw [powPrice_two_pow] at h2
    simp only [frobMapC, bind_steps, pow_val, priced_steps, priced_val, List.length_cons]
    rw [Nat.add_mul]
    omega

theorem stagesOf_shifts (acc : List E) :
    ∀ p ∈ stagesOf acc, p.1 ≤ 32 ∧ (stagesOf acc).length ≤ 6 := by
  intro p hp
  unfold stagesOf at *
  simp only [List.mem_map, List.length_map, List.length_zip] at *
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp
  have := List.of_mem_zip hab
  refine ⟨?_, by simp [ringMapShifts]⟩
  simp only [ringMapShifts, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this.2 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem length_stagesOf_le (acc : List E) : (stagesOf acc).length ≤ 6 := by
  unfold stagesOf
  simp [ringMapShifts]

theorem ringAliveC_steps_le (layout : Verifier.Layout) (hμ : layout.stackLog ≤ 30)
    (claims : List ColumnClaim) (hcl : claims.length ≤ 550) {h₅ : ℕ} (hh : h₅ + 6 ≤ 30)
    {pt : List E} (hpt : pt.length ≤ 36) (sv acc : List E) (q : Column layout.stackLog) :
    (ringAliveC layout claims h₅ pt sv acc q).steps ≤ ringAlivePrice := by
  have hc := columnClaimsHoldC_steps_le layout hμ claims hcl q
  have hpow : 2 ^ (h₅ + 6) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hh
  have hslice : ∀ (col : ℕ → Counted K), (∀ n, (col n).steps ≤ 2) → ∀ i : ℕ,
      (sliceExtC h₅ col pt i).steps ≤ 2 ^ 30 * (5 * 36 + 1 + 2 + 3 + 1) + 1 := fun col hcol i ↦
    (sumRange_steps_le (B := 5 * 36 + 1 + 2 + 3) fun n _ ↦ by
      have := hcol n
      simp only [bind_steps, priced_steps]
      omega).trans (by
        have := Nat.mul_le_mul_right (5 * 36 + 1 + 2 + 3 + 1) hpow
        omega)
  have hst := length_stagesOf_le acc
  have hbs : ∀ off : ℕ, (ofFn 64 fun i ↦ (do
      let e ← ringErrC h₅ (fun n ↦ priced 2 (q.values.toArray.getD (off + n) 0)) pt sv i
      frobMapC (stagesOf acc) e : Counted E)).steps ≤
      64 * (64 + (2 ^ 30 * (5 * 36 + 1 + 2 + 3 + 1) + 1) + 1 + 6 * 160 + 1 + 1) + 1 := fun off ↦
    (ofFn_steps_le fun i ↦ by
      have h1 := hslice (fun n ↦ priced 2 (q.values.toArray.getD (off + n) 0))
        (fun n ↦ le_refl _) i
      have h2 := getD_steps_le sv i 0
      have h3 := frobMapC_steps_le (stagesOf acc)
        (ringErrC h₅ (fun n ↦ priced 2 (q.values.toArray.getD (off + n) 0)) pt sv i).val
        fun p hp ↦ (stagesOf_shifts acc p hp).1
      have h4 : (stagesOf acc).length * 160 ≤ 6 * 160 := Nat.mul_le_mul_right _ hst
      have h5 : (Counted.getD sv i 0).steps ≤ 64 := by
        simp only [Counted.getD, priced_steps]; omega
      have h6 : (ringErrC h₅ (fun n ↦ priced 2 (q.values.toArray.getD (off + n) 0)) pt sv i).steps ≤
          64 + (2 ^ 30 * (5 * 36 + 1 + 2 + 3 + 1) + 1) + 1 := by
        simp only [ringErrC, bind_steps, step_steps]
        omega
      simp only [bind_steps]
      omega).trans (le_refl _)
  have hn := pow_steps_le (2 : ℕ) (6 - acc.length)
  have hn' := powPrice_lt_64 (e := 6 - acc.length) (by omega)
  have hnv : (Counted.pow (2 : ℕ) (6 - acc.length)).val ≤ 64 := by
    rw [pow_val]
    calc 2 ^ (6 - acc.length) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 64 := by norm_num
  have hall : ∀ (bs : Vector E 64), (Counted.all (List.range (Counted.pow (2 : ℕ)
      (6 - acc.length)).val) fun k ↦ (do
        let s ← sumFin 64 fun i ↦ do
          let w ← Counted.pow g i.val
          let e ← Counted.pow 2 k
          let p ← Counted.pow (bs.get i) e
          priced 3 (algebraMap K E w * p)
        step (decide (s = 0)) : Counted Bool)).steps ≤
        64 * (64 * (15 + 15 + 129 + 3 + 1) + 1 + 1 + 1) + 1 := fun bs ↦ by
    have h := all_steps_le (fun k ↦ (do
        let s ← sumFin 64 fun i ↦ do
          let w ← Counted.pow g i.val
          let e ← Counted.pow 2 k
          let p ← Counted.pow (bs.get i) e
          priced 3 (algebraMap K E w * p)
        step (decide (s = 0)) : Counted Bool)) (64 * (15 + 15 + 129 + 3 + 1) + 1 + 1)
      (List.range (Counted.pow (2 : ℕ) (6 - acc.length)).val) fun k hk ↦ by
        have hk' : k < 64 := lt_of_lt_of_le (List.mem_range.mp hk) hnv
        have hs := sumFin_steps_le (n := 64) (B := 15 + 15 + 129 + 3) (f := fun i ↦ (do
          let w ← Counted.pow g i.val
          let e ← Counted.pow 2 k
          let p ← Counted.pow (bs.get i) e
          priced 3 (algebraMap K E w * p) : Counted E)) fun i ↦ by
            have h1 := pow_steps_le g i.val
            have h1' := powPrice_lt_64 i.isLt
            have h2 := pow_steps_le (2 : ℕ) k
            have h2' := powPrice_lt_64 hk'
            have h3 := pow_steps_le (bs.get i) (Counted.pow (2 : ℕ) k).val
            have h3' : powPrice (Counted.pow (2 : ℕ) k).val = 2 * (k + 1) + 1 := by
              rw [pow_val, powPrice_two_pow]
            simp only [bind_steps, priced_steps]
            omega
        simp only [bind_steps, step_steps]
        omega
    rw [List.length_range] at h
    have : (Counted.pow (2 : ℕ) (6 - acc.length)).val *
        (64 * (15 + 15 + 129 + 3 + 1) + 1 + 1 + 1) ≤
          64 * (64 * (15 + 15 + 129 + 3 + 1) + 1 + 1 + 1) :=
      Nat.mul_le_mul_right _ hnv
    exact h.trans (Nat.add_le_add_right this 1)
  have hb := hbs (layout.placement qkeccak).index
  have hmin : min acc.length 6 + 7 ≤ 13 := by omega
  refine le_trans (andC_steps_le _ _) ?_
  simp only [bind_steps, priced_steps, priced_val, range_steps, range_val]
  have := hall (ofFn 64 fun i ↦ (do
      let e ← ringErrC h₅ (fun n ↦ priced 2 (q.values.toArray.getD
        ((layout.placement qkeccak).index + n) 0)) pt sv i
      frobMapC (stagesOf acc) e : Counted E)).val
  unfold ringAlivePrice
  omega

end
end Recursion.Steps

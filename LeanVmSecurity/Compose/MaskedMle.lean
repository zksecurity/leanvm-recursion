/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.TableRider
public import LeanVmSecurity.Protocol.Algebra.MaskedMle
public import LeanVmSecurity.Keccak.Gkr.StateImages

/-! Finite Boolean-grid decisions for shared Keccak multilinear riders. -/

@[expose] public section
namespace LeanVmSecurity.Compose
open LeanVmSecurity.Field LeanVmSecurity.Protocol

/-- Function-point and list-point multilinear interpolation use the same little-endian cube. -/
theorem mle_list_eq {n : ℕ} (values : Fin (2 ^ n) → E) (point : List E) :
    Protocol.mle n (fun i => values ⟨i % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) point =
      Keccak.Gkr.mle values (fun k => point.getD k.val 0) := by
  unfold Protocol.mle Keccak.Gkr.mle Keccak.Gkr.eqWeight
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  simp only [Nat.mod_eq_of_lt i.isLt, Fin.eta]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  unfold eqFactor bit
  split <;> simp only [sub_self, mul_zero, zero_add, mul_one, sub_zero, add_zero]

/-- Evaluate a function-point extension through the certified sparse list-point evaluator. -/
def mleExecutable {n : ℕ} (values : Fin (2 ^ n) → E) (point : Fin n → E) : E :=
  Protocol.mle n (fun i => values ⟨i % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
    (List.ofFn point)

/-- The sparse executable extension preserves the function-point interpolation. -/
theorem mleExecutable_eq {n : ℕ} (values : Fin (2 ^ n) → E) (point : Fin n → E) :
    mleExecutable values point = Keccak.Gkr.mle values point := by
  simp only [mleExecutable, mle_list_eq, List.getD, List.getElem?_ofFn, Fin.isLt,
    dite_true, Option.getD_some, Fin.eta]

/-- A partial point's finite mixed Boolean grid contains all information in its MLE restriction. -/
def MleGrid {n : ℕ} (values : Fin (2 ^ n) → E) (fixed : Fin n → Option E) : Prop :=
  ∀ i : Fin (2 ^ n), Keccak.Gkr.mle values
    (fun k => (fixed k).getD (bit i.val k.val)) = 0

/-- Restricted multilinear zero testing enumerates only the Boolean cube. -/
instance {n : ℕ} (values : Fin (2 ^ n) → E) (fixed : Fin n → Option E) :
    Decidable (MleGrid values fixed) := by
  by_cases zero : ∀ i, values i = 0
  · exact isTrue (fun _ => by
      simp only [Keccak.Gkr.mle, zero, mul_zero, Finset.sum_const_zero])
  · let grid := ∀ i : Fin (2 ^ n), mleExecutable values
      (fun k => (fixed k).getD (bit i.val k.val)) = 0
    exact decidable_of_iff grid (by simp only [grid, MleGrid, mleExecutable_eq])

/-- Vanishing on the mixed Boolean grid is equivalent to vanishing at all compatible points. -/
theorem zeroOn_mle_iff_grid {n : ℕ} (values : Fin (2 ^ n) → E) (fixed : Fin n → Option E) :
    ZeroOn (Keccak.Gkr.mle values) fixed ↔ MleGrid values fixed := by
  let mask : ℕ → Option E := fun k => if h : k < n then fixed ⟨k, h⟩ else none
  have finite := mle_masked_zero_iff n
    (fun i => values ⟨i % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) mask
  have left : ZeroOn (Keccak.Gkr.mle values) fixed ↔
      ∀ point : List E, point.length = n →
        (∀ k value, mask k = some value → k < n → point.getD k 0 = value) →
        Protocol.mle n (fun i => values ⟨i % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) point = 0 := by
    constructor
    · intro zero point _ agrees
      rw [mle_list_eq]
      apply zero
      intro k value known
      exact agrees k.val value (by simpa only [mask, k.isLt, dite_true] using known) k.isLt
    · intro zero point agrees
      have result := zero (List.ofFn point) (List.length_ofFn) (by
        intro k value known bounded
        simp only [mask, bounded, dite_true] at known
        simpa only [List.getD, List.getElem?_ofFn, bounded, dite_true, Option.getD_some] using
          agrees ⟨k, bounded⟩ value known)
      simpa only [mle_list_eq, List.getD, List.getElem?_ofFn, Fin.isLt,
        dite_true, Option.getD_some, Fin.eta] using result
  rw [left, finite]
  unfold MleGrid
  apply forall_congr'
  intro i
  rw [mle_list_eq]
  have points : (fun k : Fin n => (maskedPoint n mask
      (List.ofFn fun k : Fin n => bit i.val k.val)).getD k.val 0) =
      (fun k : Fin n => (fixed k).getD (bit i.val k.val)) := by
    funext k
    rw [maskedPoint_getD]
    simp only [mask, k.isLt, dite_true, List.getD, List.getElem?_ofFn, Option.getD_some]
  rw [points]

/-- Shared Keccak riders have an executable finite-grid decision. -/
instance {prog : Semantics.Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (draws : List E) (q : Whir.Table K M) :
    Decidable (keccakRider stack draws q) :=
  let image := Keccak.Gkr.initialImage (ofK g) (stack.outputs q) (stack.bits q)
  let values := fun i : Fin (2 ^ (p + 10)) => image[i.val]
  decidable_of_iff (MleGrid values (riderFixed layout p draws)) (by
    have same : values = Keccak.Gkr.initialTable (ofK g) (stack.outputs q) (stack.bits q) :=
      funext (Keccak.Gkr.initialImage_get (ofK g) (stack.outputs q) (stack.bits q))
    rw [same]
    exact ((keccakRider_iff_zeroOn stack draws q).trans (zeroOn_mle_iff_grid _ _)).symm)

end LeanVmSecurity.Compose

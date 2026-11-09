/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.GrandProduct
public import LeanVmSecurity.Protocol.Algebra.MaskedMle

/-! Finite-grid executable decisions for product-tree residual riders. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Protocol.GrandProduct
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Evaluate the multilinear residual of one executable AIR expression. -/
def expressionRider {prog : Program} (l : Layout) (q : Stack prog) (t : Fin 6)
    (expression : Expression K) (point : List E) : E :=
  mle (l.height t) (fun i => rowEval t
    (fun column => ofK (((q.rows t)[i]?.getD #[])[column]?.getD 0)) expression) point

/-- Direct AIR evaluation computes the symbolic rider. -/
theorem expressionRider_eq {prog : Program} (l : Layout) (q : Stack prog) (t : Fin 6)
    (expression : Expression K) (point : List E) :
    expressionRider l q t expression point = rider l q t (rowPolynomial t expression) point := by
  simp only [expressionRider, rider, rowEval_eq]

/-- Restricted riders vanish exactly on their finite mixed Boolean grid. -/
def RiderGrid {prog : Program} (l : Layout) (q : Stack prog) (mask : ℕ → Option E) : Prop :=
  ∀ t, ∀ expression ∈ (opcodeOperations (tableOpcode t)).constraints,
    ∀ i : Fin (2 ^ l.height t), expressionRider l q t expression
      (maskedPoint (l.height t) mask (List.ofFn fun k : Fin (l.height t) => bit i.val k.val)) = 0

/-- Finite residual-grid vanishing has an executable decision. -/
instance {prog : Program} (l : Layout) (q : Stack prog) (mask : ℕ → Option E) :
    Decidable (RiderGrid l q mask) := by
  unfold RiderGrid
  infer_instance

/-- Finite-grid interpolation characterizes the universally restricted rider obligation. -/
theorem ridersRestricted_iff_grid {prog : Program} (l : Layout) (q : Stack prog)
    (mask : ℕ → Option E) : RidersRestricted l q mask ↔ RiderGrid l q mask := by
  unfold RidersRestricted RiderGrid
  simp only [constraints, List.forall_mem_map, ← expressionRider_eq]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro expression
  apply imp_congr_right
  intro _
  exact mle_masked_zero_iff (l.height t)
    (fun i => rowEval t (fun column => ofK (((q.rows t)[i]?.getD #[])[column]?.getD 0)) expression) mask

/-- Check each residual directly on its materialized Boolean rows. -/
@[noinline, nospecialize] def checkRiderRows (t : Fin 6) (height : ℕ)
    (rows : Array (Array K)) : Bool :=
  (List.range (2 ^ height)).all fun i =>
    (opcodeOperations (tableOpcode t)).constraints.all fun expression =>
      decide (rowEval t (fun column => ofK ((rows[i]?.getD #[])[column]?.getD 0)) expression = 0)

/-- The row checker decides exactly the authored polynomial residuals. -/
theorem checkRiderRows_iff {prog : Program} (l : Layout) (q : Stack prog) (t : Fin 6) :
    checkRiderRows t (l.height t) (q.rows t).toArray = true ↔
      ∀ C ∈ constraints t, ∀ i : Fin (2 ^ l.height t),
        MvPolynomial.eval (fun c => ofK (((q.rows t)[i.val]?.getD #[])[c]?.getD 0)) C = 0 := by
  simp only [checkRiderRows, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    List.getElem?_toArray, rowEval_eq, constraints, List.forall_mem_map]
  constructor
  · intro checked expression member i
    exact checked i.val i.isLt expression member
  · intro checked i bound expression member
    exact checked expression member ⟨i, bound⟩

/-- Full rider decisions inspect the residual tables without recomputing their extensions. -/
instance {prog : Program} (l : Layout) (q : Stack prog) : Decidable (RidersZero l q) :=
  decidable_of_iff (∀ t, checkRiderRows t (l.height t) (q.rows t).toArray = true)
    (forall_congr' (fun t => checkRiderRows_iff l q t))

/-- A zero residual table vanishes under every coordinate restriction. -/
theorem RidersZero.restricted {prog : Program} {l : Layout} {q : Stack prog}
    (zero : RidersZero l q) (mask : ℕ → Option E) : RidersRestricted l q mask := by
  intro t C member z length _
  exact (ridersRestricted_none_iff l q).mpr zero t C member z length
    (by intro k a absent _; cases absent)

/-- Restricted riders accept checked zero tables directly and otherwise decide the exact residual grid. -/
instance {prog : Program} (l : Layout) (q : Stack prog) (mask : ℕ → Option E) :
    Decidable (RidersRestricted l q mask) :=
  if zero : RidersZero l q then isTrue (zero.restricted mask)
  else decidable_of_iff (RiderGrid l q mask) (ridersRestricted_iff_grid l q mask).symm

/-- The layer's progressive rider state is decidable at every authored prefix. -/
instance {prog : Program} (l : Layout) (last : Bool) (ρ : ℕ) (χ u : List E) (q : Stack prog) :
    Decidable (riderState l last ρ χ u q) := by
  unfold riderState
  infer_instance

/-- Public layout caps are finite arithmetic and row-count checks. -/
instance (l : Layout) : Decidable l.Valid := by
  unfold Layout.Valid
  infer_instance

/-- Memory shape is its exact power-of-two row-count equality. -/
instance (data : ProverData K) : Decidable (WellShapedData data) :=
  decidable_of_iff ((memRows data).size = 2 ^ (imageOf data).1)
    ⟨WellShapedData.mk, fun shape => shape.memRows_size⟩

/-- Stack layout compatibility is decidable from the materialized rows. -/
instance {prog : Program} (q : Stack prog) (l : Layout) : Decidable (q.Fits l) := by
  unfold Stack.Fits
  infer_instance

/-- Layer-claim truth is a finite collection of scalar equalities. -/
instance (μ m : ℕ) (leaves : Fin 3 → ℕ → E) (claim : Claim) :
    Decidable (claim.Holds μ m leaves) := by
  unfold Claim.Holds
  infer_instance

/-- The normalized round relation has an executable finite-grid decision. -/
instance {prog : Program} (l : Layout) (μ m ρ : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (last : Bool) (point : List E)
    (lam current : E) (χ : List E) (active : Bool) (q : Stack prog) :
    Decidable (roundRelation l μ m ρ leaves last point lam current χ active q) := by
  unfold roundRelation
  infer_instance

/-- The interpolation relation checks the finite unsampled child grid and restricted riders. -/
instance {prog : Program} (l : Layout) (μ m ρ : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (last : Bool) (χ u : List E)
    (children : Fin 3 → Fin (2 ^ ρ) → E) (active : Bool) (q : Stack prog) :
    Decidable (interpolationRelation l μ m ρ leaves last χ u children active q) := by
  unfold interpolationRelation
  infer_instance

/-- The entering layer relation checks full riders and the three claims. -/
instance {prog : Program} (l : Layout) (μ m : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (claim : Claim) (active : Bool) (q : Stack prog) :
    Decidable (layerRelation l μ m leaves claim active q) := by
  unfold layerRelation
  infer_instance

end LeanVmSecurity.Protocol.GrandProduct

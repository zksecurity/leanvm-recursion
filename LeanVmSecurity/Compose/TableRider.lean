/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.GkrEncoding

/-! The multilinear Keccak discrepancy on the table sumcheck's shared coordinates. -/

set_option Elab.async false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

@[expose] public section
namespace LeanVmSecurity.Compose

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol OracleComp

attribute [local irreducible] Keccak.Gkr.segmentState

noncomputable section

/-- The GKR residual before segment/lane batching, evaluated at the recycled instance point. -/
def initialPoint {F : Type} {p : ℕ} (point : Fin (p + 4) → F) (rest : Fin 6 → F) : Fin (p + 10) → F :=
  fun i => if h : i.val < p + 4 then point ⟨i.val, h⟩ else rest ⟨i.val - (p + 4), by omega⟩

/-- The Keccak discrepancy is restricted on the same descending-coordinate draws as the table sumcheck. Its individual degree is one; it is not tested at an independent point. -/
def keccakRider {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (draws : List E) (q : Whir.Table K M) : Prop :=
  ∀ point : Fin (p + 4) → E,
    (∀ i, layout.maxHeight - 1 - i.val < draws.length →
      point i = draws.getD (layout.maxHeight - 1 - i.val) 0) →
    ∀ rest : Fin 6 → E, Keccak.Gkr.initialIdentity (ofK g) (stack.outputs q)
      (stack.bits q) (initialPoint point rest)

/-- The table draws fix exactly their existing descending instance coordinates. -/
def riderFixed (layout : Layout) (packs : ℕ) (draws : List E) : Fin (packs + 10) → Option E :=
  fun coordinate => if coordinate.val < packs + 4 ∧
    layout.maxHeight - 1 - coordinate.val < draws.length then
      some (draws.getD (layout.maxHeight - 1 - coordinate.val) 0) else none

/-- Every full GKR point decomposes into its instance and six segment/lane coordinates. -/
theorem initialPoint_decompose {F : Type} {p : ℕ} (full : Fin (p + 10) → F) :
    initialPoint (fun i => full ⟨i.val, by omega⟩)
      (fun i => full ⟨p + 4 + i.val, by omega⟩) = full := by
  funext i
  simp only [initialPoint]
  split
  · rfl
  · apply congrArg full
    apply Fin.ext
    dsimp only
    omega

/-- The Keccak rider is a restriction of the fixed multilinear discrepancy table. -/
theorem keccakRider_iff_zeroOn {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (draws : List E) (q : Whir.Table K M) :
    keccakRider stack draws q ↔
      ZeroOn (Keccak.Gkr.mle (Keccak.Gkr.initialTable (ofK g) (stack.outputs q) (stack.bits q)))
        (riderFixed layout p draws) := by
  constructor
  · intro rider full agrees
    apply (Keccak.Gkr.initialIdentity_iff_zero (ofK g) (stack.outputs q) (stack.bits q) full).mp
    rw [← initialPoint_decompose full]
    apply rider
    intro coordinate bounded
    exact agrees ⟨coordinate.val, by omega⟩ _ (by
      simp only [riderFixed, coordinate.isLt, bounded, and_self, ite_true])
  · intro known point agrees rest
    apply (Keccak.Gkr.initialIdentity_iff_zero (ofK g) (stack.outputs q) (stack.bits q) _).mpr
    apply known
    intro coordinate scalar assigned
    dsimp only [riderFixed] at assigned
    split at assigned
    · rename_i bounded
      have scalar_eq := Option.some.inj assigned
      change initialPoint point rest coordinate = scalar
      simp only [initialPoint, bounded.1, dite_true]
      exact (agrees ⟨coordinate.val, bounded.1⟩ bounded.2).trans scalar_eq
    · contradiction

/-- The initial discrepancy vanishes pointwise on a valid fixed Keccak witness. -/
theorem initialError_of_input {F : Type} [CommRing F] [CharP F 2] {p : ℕ}
    (x : F) (output : Fin (2 ^ (p + 4)) → Fin 25 → F) (q : Keccak.Gkr.Witness p)
    (good : Keccak.Gkr.InputRelation x output q) (b : Fin (2 ^ (p + 4))) (slot : Fin 64) :
    Keccak.Gkr.initialError x output q b slot = 0 := by
  have chain (lane : Fin 25) : Keccak.Gkr.laneValue x (q b ⟨25 + lane.val, by omega⟩) =
      Keccak.Gkr.segmentLane x q b 0 lane := by
    apply congrArg (Keccak.Gkr.laneValue x)
    funext z
    have bits := good.1 b ⟨64 * lane.val + z.val, by omega⟩
    have div : (64 * lane.val + z.val) / 64 = lane.val := by omega
    have mod : (64 * lane.val + z.val) % 64 = z.val := by omega
    simpa only [Keccak.Gkr.startState, Fin.val_one, mul_one, div, mod] using bits.symm
  have outputLane (lane : Fin 25) : output b lane = Keccak.Gkr.segmentLane x q b 1 lane := by
    apply (good.2 b lane).trans
    apply congrArg (Keccak.Gkr.laneValue x)
    funext z
    exact congrArg (Keccak.Gkr.segmentState q b 1 12 (by omega))
      (Fin.ext (Nat.add_comm z.val (64 * lane.val)))
  unfold Keccak.Gkr.initialError
  split
  · rename_i real
    split
    · exact sub_eq_zero.mpr (chain ⟨slot.val / 2, real⟩)
    · exact sub_eq_zero.mpr (outputLane ⟨slot.val / 2, real⟩)
  · rfl

/-- A valid fixed Keccak witness satisfies the initial identity at every extension-field point. -/
theorem initialIdentity_of_input {F : Type} [CommRing F] [CharP F 2] {p : ℕ}
    (x : F) (output : Fin (2 ^ (p + 4)) → Fin 25 → F) (q : Keccak.Gkr.Witness p)
    (good : Keccak.Gkr.InputRelation x output q) (point : Fin (p + 10) → F) :
    Keccak.Gkr.initialIdentity x output q point := by
  apply (Keccak.Gkr.initialIdentity_iff_zero x output q point).mpr
  have zero : Keccak.Gkr.initialTable x output q = fun _ => 0 := by
    funext b
    exact initialError_of_input x output q good _ _
  rw [zero]
  simp only [Keccak.Gkr.mle, mul_zero, Finset.sum_const_zero]

/-- Before the first table challenge the rider is exactly the fixed Keccak input relation. -/
theorem keccakRider_nil_iff {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (q : Whir.Table K M) :
    keccakRider stack [] q ↔ Keccak.Gkr.InputRelation (ofK g) (stack.outputs q) (stack.bits q) := by
  constructor
  · intro rider
    apply Keccak.Gkr.initialIdentity_all_input (ofK g) independentLanePowers (stack.outputs q) (stack.bits q)
    intro full
    rw [← initialPoint_decompose full]
    exact rider _ (by intro i impossible; cases impossible) _
  · intro good point _ rest
    exact initialIdentity_of_input (ofK g) (stack.outputs q) (stack.bits q) good _

/-- Restricting the initial identity along more table draws preserves a true rider. -/
theorem keccakRider_append {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (draws more : List E) (q : Whir.Table K M)
    (known : keccakRider stack draws q) : keccakRider stack (draws ++ more) q := by
  intro point agrees rest
  apply known point _ rest
  intro i bounded
  rw [← List.getD_append draws more 0 _ bounded]
  exact agrees i (by simp only [List.length_append]; omega)

/-- A table coordinate above the Keccak instance height leaves the rider unchanged. -/
theorem riderFixed_append_high (layout : Layout) (p : ℕ) (draws : List E) (r : E)
    (high : draws.length < layout.maxHeight - (p + 4)) :
    riderFixed layout p (draws ++ [r]) = riderFixed layout p draws := by
  funext i
  unfold riderFixed
  by_cases instCoord : i.val < p + 4
  · have unused : ¬ layout.maxHeight - 1 - i.val < (draws ++ [r]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have old : ¬ layout.maxHeight - 1 - i.val < draws.length := by omega
    simp only [unused, old, and_false, ite_false]
  · simp only [instCoord, false_and, ite_false]

/-- A table draw within the Keccak height fixes the same descending instance coordinate. -/
theorem riderFixed_append_low (layout : Layout) (p : ℕ) (draws : List E) (r : E)
    (height : p + 4 ≤ layout.maxHeight) (low : layout.maxHeight - (p + 4) ≤ draws.length)
    (remaining : draws.length < layout.maxHeight) :
    riderFixed layout p (draws ++ [r]) = Function.update (riderFixed layout p draws)
      ⟨layout.maxHeight - 1 - draws.length, by omega⟩ (some r) := by
  classical
  funext i
  by_cases equal : i = (⟨layout.maxHeight - 1 - draws.length, by omega⟩ : Fin (p + 10))
  · subst i
    rw [Function.update_self]
    have inverse : layout.maxHeight - 1 - (layout.maxHeight - 1 - draws.length) = draws.length := by omega
    simp only [riderFixed, inverse, List.length_append, List.length_singleton]
    have instCoord : layout.maxHeight - 1 - draws.length < p + 4 := by omega
    simp only [instCoord, Nat.lt_succ_self, and_self, ite_true,
      List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, List.getD_cons_zero]
  · rw [Function.update_of_ne equal]
    have distinct : i.val ≠ layout.maxHeight - 1 - draws.length := fun h => equal (Fin.ext h)
    unfold riderFixed
    by_cases instCoord : i.val < p + 4
    · have same : layout.maxHeight - 1 - i.val < (draws ++ [r]).length ↔
          layout.maxHeight - 1 - i.val < draws.length := by
        simp only [List.length_append, List.length_singleton]
        omega
      simp only [instCoord, true_and, same]
      split
      · rename_i fixed
        rw [List.getD_append _ _ _ _ fixed]
      · rfl
    · simp only [instCoord, false_and, ite_false]

/-- A false rider survives one shared table draw with probability at most one field root. -/
theorem keccakRider_local_le {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (draws : List E) (q : Whir.Table K M)
    (remaining : draws.length < layout.maxHeight) :
    Pr{let r ← ($ᵗ E)}[¬ keccakRider stack draws q ∧ keccakRider stack (draws ++ [r]) q] ≤ overE 1 := by
  simp_rw [keccakRider_iff_zeroOn]
  by_cases high : draws.length < layout.maxHeight - (p + 4)
  · have empty (r : E) : ¬ (¬ ZeroOn (Keccak.Gkr.mle (Keccak.Gkr.initialTable (ofK g) (stack.outputs q) (stack.bits q))) (riderFixed layout p draws) ∧
        ZeroOn (Keccak.Gkr.mle (Keccak.Gkr.initialTable (ofK g) (stack.outputs q) (stack.bits q))) (riderFixed layout p (draws ++ [r]))) := by
      rw [riderFixed_append_high layout p draws r high]
      exact fun bad => bad.1 bad.2
    simp only [empty, prEvent_false, zero_le]
  · simp_rw [riderFixed_append_low layout p draws _
      (stack.keccakHeight ▸ height_le_maxHeight layout 5) (by omega) remaining]
    rw [← uniformField_prEvent]
    simp only [overE, Nat.cast_one]
    apply zeroOn_coordinate_le
    simpa only [Keccak.Gkr.mle_eq_eval] using
      Keccak.Gkr.coordinateDegree_eval
        (MvPolynomial.MLE' (Keccak.Gkr.initialTable (ofK g) (stack.outputs q) (stack.bits q)))
        (Keccak.Gkr.tablePolynomial_degree _)

/-- Instance and segment/lane coordinates are the two blocks of the initial discrepancy MLE. -/
theorem initialTable_at_point {F : Type} [CommRing F] [CharP F 2] {p : ℕ}
    (x : F) (output : Fin (2 ^ (p + 4)) → Fin 25 → F) (q : Keccak.Gkr.Witness p)
    (point : Fin (p + 4) → F) (rest : Fin 6 → F) :
    Keccak.Gkr.mle (Keccak.Gkr.initialTable x output q) (initialPoint point rest) =
      Keccak.Gkr.mle (fun slot : Fin 64 =>
        Keccak.Gkr.mle (fun b => Keccak.Gkr.initialError x output q b slot) point) rest := by
  have split := Keccak.Gkr.mle_blocks (a := p + 4) (b := 6) (by omega : p + 10 = p + 4 + 6)
    (fun b slot => Keccak.Gkr.initialError x output q b slot) (initialPoint point rest)
  have lo : (fun i : Fin (p + 4) => initialPoint point rest ⟨i.val, by omega⟩) = point := by
    funext i
    simp only [initialPoint, i.isLt, dite_true, Fin.eta]
  have hi : (fun i : Fin 6 => initialPoint point rest ⟨p + 4 + i.val, by omega⟩) = rest := by
    funext i
    simp only [initialPoint, show ¬ p + 4 + i.val < p + 4 by omega, dite_false,
      Nat.add_sub_cancel_left, Fin.eta]
  simpa only [Keccak.Gkr.initialTable, lo, hi, Keccak.Gkr.mle] using split

/-- All segment/lane challenges satisfy the initial identity exactly when its 64 discrepancy evaluations vanish. -/
theorem initialSuffix_iff_errors {F : Type} [CommRing F] [CharP F 2] {p : ℕ}
    (x : F) (output : Fin (2 ^ (p + 4)) → Fin 25 → F) (q : Keccak.Gkr.Witness p)
    (point : Fin (p + 4) → F) :
    (∀ rest : Fin 6 → F, Keccak.Gkr.initialIdentity x output q (initialPoint point rest)) ↔
      ∀ slot : Fin 64, Keccak.Gkr.mle (fun b => Keccak.Gkr.initialError x output q b slot) point = 0 := by
  simp_rw [Keccak.Gkr.initialIdentity_iff_zero, initialTable_at_point]
  constructor
  · intro all slot
    simpa only [Keccak.Gkr.mle_cubePoint] using all (Keccak.Gkr.cubePoint slot)
  · intro all rest
    change (∑ slot : Fin 64, Keccak.Gkr.eqWeight rest slot.val *
      Keccak.Gkr.mle (fun b => Keccak.Gkr.initialError x output q b slot) point) = 0
    simp only [all, mul_zero, Finset.sum_const_zero]

/-- Changing public output tables with equal evaluations at the supplied instance point preserves the suffix identity. -/
theorem initialSuffix_congr {F : Type} [CommRing F] [CharP F 2] {p : ℕ}
    (x : F) (left right : Fin (2 ^ (p + 4)) → Fin 25 → F) (q : Keccak.Gkr.Witness p)
    (point : Fin (p + 4) → F)
    (equal : ∀ lane, Keccak.Gkr.mle (fun b => left b lane) point =
      Keccak.Gkr.mle (fun b => right b lane) point) :
    (∀ rest : Fin 6 → F, Keccak.Gkr.initialIdentity x left q (initialPoint point rest)) ↔
      ∀ rest : Fin 6 → F, Keccak.Gkr.initialIdentity x right q (initialPoint point rest) := by
  rw [initialSuffix_iff_errors, initialSuffix_iff_errors]
  have errors (slot : Fin 64) :
      Keccak.Gkr.mle (fun b => Keccak.Gkr.initialError x left q b slot) point =
        Keccak.Gkr.mle (fun b => Keccak.Gkr.initialError x right q b slot) point := by
    unfold Keccak.Gkr.initialError
    split
    · split
      · rfl
      · rw [Keccak.Gkr.mle_sub, Keccak.Gkr.mle_sub, equal]
    · rfl
  simp only [errors]

/-- A universally true segment/lane suffix binds each public output lane at its supplied instance point. -/
theorem initialSuffix_output {F : Type} [CommRing F] [CharP F 2] {p : ℕ}
    (x : F) (output : Fin (2 ^ (p + 4)) → Fin 25 → F) (q : Keccak.Gkr.Witness p)
    (point : Fin (p + 4) → F)
    (known : ∀ rest : Fin 6 → F, Keccak.Gkr.initialIdentity x output q (initialPoint point rest))
    (lane : Fin 25) :
    Keccak.Gkr.mle (fun b => output b lane) point =
      Keccak.Gkr.mle (fun b => Keccak.Gkr.segmentLane x q b 1 lane) point := by
  have zero := (initialSuffix_iff_errors x output q point).mp known
    ⟨1 + 2 * lane.val, by omega⟩
  have errors (b : Fin (2 ^ (p + 4))) := Keccak.Gkr.initialError_at x output q b 1 lane
  simp only [Fin.val_one, one_ne_zero, ite_false] at errors
  simp_rw [errors] at zero
  exact sub_eq_zero.mp (Keccak.Gkr.mle_sub _ _ point ▸ zero)

/-- At the end of the table sumcheck every instance coordinate has its actual reversed draw. -/
theorem keccakRider_complete_iff {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (draws : List E) (length : draws.length = layout.maxHeight)
    (q : Whir.Table K M) :
    keccakRider stack draws q ↔ ∀ rest : Fin 6 → E,
      Keccak.Gkr.initialIdentity (ofK g) (stack.outputs q) (stack.bits q)
        (initialPoint (fun i => draws.reverse.getD i.val 0) rest) := by
  have height : p + 4 ≤ layout.maxHeight := stack.keccakHeight ▸ height_le_maxHeight layout 5
  have reversed (i : Fin (p + 4)) :
      draws.reverse.getD i.val 0 = draws.getD (layout.maxHeight - 1 - i.val) 0 := by
    rw [List.getD_reverse _ (by omega), length]
  constructor
  · intro known rest
    apply known _ _ rest
    intro i _
    exact reversed i
  · intro known point agrees rest
    have equal : point = fun i => draws.reverse.getD i.val 0 := by
      funext i
      exact (agrees i (by omega)).trans (reversed i).symm
    rw [equal]
    exact known rest

end
end LeanVmSecurity.Compose

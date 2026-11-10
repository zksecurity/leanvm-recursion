/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.Reduction
public import LeanVmSecurity.Protocol.TableSumcheck
public import LeanVmSecurity.Protocol.RingSwitch
public import LeanVmSecurity.Keccak.Gkr.Knowledge

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-! Structural interfaces between the physical PCS stack, logical VM rows, and the packed Keccak region. These are integration premises, rather than cryptographic assumptions. -/

@[expose] public section

namespace LeanVmSecurity.Compose

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security


/-- The GKR namespace, whose full standalone certificate includes an external instance-point adapter. -/
abbrev GkrWitness := LeanVmSecurity.Keccak.Gkr.Witness

/-- Whether a logical column is an output proved by GKR rather than a physical stack opening. -/
def virtualOutput (claim : ColumnClaim) : Prop :=
  match claim.column with
  | .table table column => table.val = 5 ∧ 90 ≤ column ∧ column < 115
  | .boundary _ => False

/-- Virtual output classification is decided by the column constructor and numeric bounds. -/
instance (claim : ColumnClaim) : Decidable (virtualOutput claim) := by
  unfold virtualOutput
  cases claim.column <;> infer_instance

/-- Polynomial-basis lane powers are independent after embedding into the extension field. -/
theorem independentLanePowers : Keccak.Gkr.IndependentLanePowers (ofK g) := by
  intro coefficients zero
  have bits (z : Fin 64) : ZMod.castHom (dvd_refl 2) E (coefficients z) = 0 ∨
      ZMod.castHom (dvd_refl 2) E (coefficients z) = 1 := by
    have bit_cases (value : ZMod 2) : value = 0 ∨ value = 1 := by
      fin_cases value
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases bit_cases (coefficients z) with h | h
    · exact Or.inl (h ▸ map_zero _)
    · exact Or.inr (h ▸ map_one _)
  have frobenius (z : Fin 64) (k : ℕ) :
      ZMod.castHom (dvd_refl 2) E (coefficients z) ^ 2 ^ k =
        ZMod.castHom (dvd_refl 2) E (coefficients z) := by
    rcases bits z with h | h <;> rw [h]
    · exact zero_pow (Nat.two_pow_pos _).ne'
    · exact one_pow _
  have vanishes := RingSwitch.ringSwitch_injective
    (fun z => ZMod.castHom (dvd_refl 2) E (coefficients z)) (fun k _ => by
      simp only [frobenius]
      change (∑ i : Fin 64, (algebraMap K E) (g ^ i.val) *
        ZMod.castHom (dvd_refl 2) E (coefficients i)) = 0
      change (∑ i : Fin 64, ZMod.castHom (dvd_refl 2) E (coefficients i) *
        (algebraMap K E) g ^ i.val) = 0 at zero
      simpa only [map_pow, mul_comm] using zero)
  intro z
  exact (ZMod.castHom (dvd_refl 2) E).injective (by
    rw [map_zero]
    exact vanishes z)

/-- A scalar identity vanishes at every point compatible with a fixed partial assignment. -/
def ZeroOn {F : Type} [Zero F] {n : ℕ} (value : (Fin n → F) → F)
    (fixed : Fin n → Option F) : Prop :=
  ∀ point, (∀ coordinate scalar, fixed coordinate = some scalar → point coordinate = scalar) →
    value point = 0

/-- Fixing one unused coordinate can hide a false affine identity at only one field element. -/
theorem zeroOn_coordinate_le {F : Type} [Field F] [Fintype F] {n : ℕ}
    (value : (Fin n → F) → F) (degree : Keccak.Gkr.CoordinateDegree value 1)
    (fixed : Fin n → Option F) (coordinate : Fin n) :
    Pr{let scalar ← Keccak.Gkr.uniformField F}[
      ¬ ZeroOn value fixed ∧ ZeroOn value (Function.update fixed coordinate (some scalar))] ≤
      (1 : ENNReal) / Fintype.card F := by
  classical
  by_cases known : ZeroOn value fixed
  · exact (prEvent_mono _ _ (fun _ => False) (fun _ bad => bad.1 known)).trans
      (by simp only [prEvent_false, zero_le])
  · obtain ⟨point, agrees, nonzero⟩ : ∃ point,
        (∀ index scalar, fixed index = some scalar → point index = scalar) ∧ value point ≠ 0 := by
      by_contra absent
      apply known
      intro point agrees
      by_contra nonzero
      exact absent ⟨point, agrees, nonzero⟩
    obtain ⟨polynomial, cap, evaluate⟩ := degree coordinate point
    have nonzero_poly : polynomial ≠ 0 := by
      intro zero
      have equality := evaluate (point coordinate)
      rw [zero, Polynomial.eval_zero, Function.update_eq_self] at equality
      exact nonzero equality.symm
    refine (prEvent_mono _ _ (fun scalar => polynomial.eval scalar = (0 : Polynomial F).eval scalar)
      ?_).trans (by simpa only [Nat.cast_one] using
        Keccak.Gkr.polynomial_collision_bound polynomial 0 nonzero_poly cap (by simp))
    intro scalar event
    rw [evaluate, Polynomial.eval_zero]
    apply event.2
    intro index other assigned
    by_cases equal : index = coordinate
    · subst index
      rw [Function.update_self] at assigned ⊢
      exact Option.some.inj assigned
    · rw [Function.update_of_ne equal] at assigned ⊢
      exact agrees index other assigned

/-- Every table's height is bounded by the announced maximum. -/
theorem height_le_maxHeight (layout : Layout) (table : Fin 6) : layout.height table ≤ layout.maxHeight := by
  have member : layout.height table ∈ List.ofFn layout.height := List.mem_ofFn.mpr ⟨table, rfl⟩
  rw [Layout.maxHeight, List.foldl_max_eq_max (List.ne_nil_of_mem member)]
  exact (List.le_max_of_mem member).trans (le_max_right _ _)

/-- The physical-stack interpretation owed by the stacking and Keccak-layout integration. The fourteen metadata aliases in the Keccak region are included in the bit/packed agreement. -/
structure StackLayout (prog : Program) (layout : Layout) (stackVars packs : ℕ) where
  /-- Logical rows and the execution assignment decoded from the physical stack. -/
  interpret : Whir.Table K stackVars → Stack prog
  /-- Packed-region selectors and all 64 slices for Annex A. -/
  ring : RingSwitch.Layout (packs + 10) stackVars
  /-- Boolean witness in Annex C's permutation/slot/bit order. -/
  bits : Whir.Table K stackVars → GkrWitness packs
  /-- Logical columns transferred through the aligned stacking selectors. -/
  columnClaim : ColumnClaim → Whir.Claim E stackVars
  /-- The Keccak instance dimension is the existing table height. -/
  keccakHeight : layout.height 5 = packs + 4
  /-- The decoded assignment has the announced sizes and physical column widths. -/
  fits : ∀ q, (interpret q).Fits layout
  /-- Every ordinary logical claim is the same weighted physical-stack claim. -/
  column_correct : ∀ q claim, ¬ virtualOutput claim →
    ((columnClaim claim).Holds (fun u => ofK (q u)) ↔ claim.Holds (interpret q) layout)
  /-- The logical virtual outputs are the final permutation outputs, rather than extra committed coordinates. -/
  virtual_correct : ∀ q (b : Fin (2 ^ (packs + 4))) (lane : Fin 25),
    ofK ((((interpret q).rows 5)[b.val]?.getD #[])[90 + lane.val]?.getD 0) =
      Keccak.Gkr.segmentLane (ofK g) (bits q) b 1 lane
  /-- The physical bit slices and Annex C's bit witness have the same MLE at every point. -/
  slices_correct : ∀ q (point : Fin (packs + 10) → E) (z : Fin 64),
    Whir.mle (ring.slices q z) point =
      Keccak.Gkr.mle (fun b : Fin (2 ^ (packs + 10)) =>
        ZMod.castHom (dvd_refl 2) E
          (bits q ⟨b.val % 2 ^ (packs + 4), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
            ⟨b.val / 2 ^ (packs + 4), by
              apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
              simpa only [show packs + 10 = packs + 4 + 6 by omega, pow_add,
                show (2 ^ 6 : ℕ) = 64 by decide, Nat.mul_comm] using b.isLt⟩ z)) point
  /-- The packed word at every point is the lane packing of that same Boolean witness. -/
  packed_correct : ∀ q (point : Fin (packs + 10) → E),
    Whir.mle (fun u => ofK (ring.packed q u)) point =
      Keccak.Gkr.mle (fun b : Fin (2 ^ (packs + 10)) =>
        Keccak.Gkr.laneValue (ofK g)
          (bits q ⟨b.val % 2 ^ (packs + 4), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
            ⟨b.val / 2 ^ (packs + 4), by
              apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
              simpa only [show packs + 10 = packs + 4 + 6 by omega, pow_add,
                show (2 ^ 6 : ℕ) = 64 by decide, Nat.mul_comm] using b.isLt⟩)) point
  /-- The two-segment permutation relation discharges the row-level semantic Keccak obligation. -/
  keccak_semantics : ∀ q,
    Keccak.Gkr.InputRelation (ofK g)
      (fun b lane => ofK ((((interpret q).rows 5)[b.val]?.getD #[])[90 + lane.val]?.getD 0))
      (bits q) → (interpret q).execution.KeccakRowsValid

/-- The logical output-lane table is fixed by the same physical candidate as the bus and AIR summands. -/
@[macro_inline] def StackLayout.outputs {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (q : Whir.Table K M) : Fin (2 ^ (p + 4)) → Fin 25 → E :=
  let rows := (stack.interpret q).rows 5
  fun b lane => ofK (((rows[b.val]?.getD #[])[90 + lane.val]?.getD 0))

/-- Claims on the three memory limbs at the fresh public-input line point; no prover value is sent. -/
def publicInputClaims (layout : Layout) (input : PublicInput) (r : E) : List ColumnClaim :=
  (List.finRange 3).map fun limb =>
    ⟨.boundary (.memory limb), r :: List.replicate (layout.memoryLog - 1) 0,
      if limb.val = 0 then (1 - r) * ofK (input.lanes 0) + r * ofK (input.lanes 2)
      else if limb.val = 1 then (1 - r) * ofK (input.lanes 1) + r * ofK (input.lanes 3)
      else 0⟩

/-- Convert only physical claims into PCS weights, preserving their public order. -/
def physicalClaims {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (claims : List ColumnClaim) : List (Whir.Claim E M) :=
  (claims.filter fun claim => decide (¬ virtualOutput claim)).map stack.columnClaim

/-- The semantic input obligation before the bus: AIR riders, natural bus balance and counts, public input, and both Keccak segments, all on the same physical stack. -/
def StackValid {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (q : Whir.Table K M) : Prop :=
  Bus.Input layout (stack.interpret q) ∧ (stack.interpret q).execution.PublicBoundary input ∧
    Keccak.Gkr.InputRelation (ofK g) (stack.outputs q) (stack.bits q)

/-- Evaluating an AIR polynomial uses the same physical columns as the row environment. -/
theorem rowPolynomial_eval {prog : Program} (witness : Witness prog) (table : Fin 6)
    (row : Array K) (expression : Expression K) :
    MvPolynomial.eval (fun c => ofK (row[c]?.getD 0)) (rowPolynomial table expression) =
      ofK ((witness.environment (tableOpcode table) row) expression) := by
  induction expression with
  | var v =>
      rw [rowPolynomial, MvPolynomial.eval_X]
      change ofK (row[v.index]?.getD 0) =
        ofK ((witness.environment (tableOpcode table) row).get v.index)
      fin_cases table <;> rfl
  | const value => exact MvPolynomial.eval_C _
  | add left right left_ih right_ih =>
      rw [rowPolynomial, MvPolynomial.eval_add, left_ih, right_ih]
      exact (ofK_add _ _).symm
  | mul left right left_ih right_ih =>
      rw [rowPolynomial, MvPolynomial.eval_mul, left_ih, right_ih]
      exact (ofK_mul _ _).symm

/-- Instruction rows use explicit bus interactions and have no Clean lookup assumptions. -/
theorem opcode_lookups_nil (opcode : Opcode) : (opcodeOperations opcode).lookups = [] := by
  cases opcode <;> rfl

/-- Boolean-row riders imply all executed row constraints with the physical column routing. -/
theorem riders_tableConstraints {prog : Program} (layout : Layout) (q : Stack prog)
    (fits : q.Fits layout) (riders : GrandProduct.RidersZero layout q) :
    q.execution.TableConstraints := by
  have rows (table : Fin 6) (row : Array K)
      (member : row ∈ q.execution.rows (tableOpcode table)) :
      row.size = opcodeWidth (tableOpcode table) ∧
        (opcodeOperations (tableOpcode table)).ConstraintsHold
          (q.execution.environment (tableOpcode table) row) := by
    have padded : row ∈ q.rows table := List.mem_append_left _ member
    refine ⟨(fits.2.2.2 table).2.2 row padded, ?_, ?_⟩
    · intro expression member
      obtain ⟨index, bound, equal⟩ := List.mem_iff_getElem.mp padded
      have index_bound : index < 2 ^ layout.height table := by
        rw [← (fits.2.2.2 table).2.1]
        exact bound
      have zero := riders table (rowPolynomial table expression)
        (List.mem_map.mpr ⟨expression, member, rfl⟩) ⟨index, index_bound⟩
      simp only [List.getElem?_eq_getElem bound, Option.getD_some, equal] at zero
      rw [rowPolynomial_eval] at zero
      exact ofK_injective (zero.trans (map_zero (algebraMap K E)).symm)
    · rw [opcode_lookups_nil]
      exact fun _ member => False.elim (List.not_mem_nil member)
  intro opcode
  cases opcode
  · exact rows 0
  · exact rows 1
  · exact rows 2
  · exact rows 3
  · exact rows 4
  · exact rows 5

/-- The retained stack obligation supplies every field of the semantic arithmetization relation. -/
theorem stackValid_satisfiedBy {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (q : Whir.Table K M)
    (valid : StackValid stack input q) : SatisfiedBy prog input (stack.interpret q).execution where
  constraints := riders_tableConstraints layout (stack.interpret q) valid.1.1 valid.1.2.2.2
  balanced := valid.1.2.1
  counts := valid.1.2.2.1
  caps := Stack.caps valid.1.1
  keccak := stack.keccak_semantics q valid.2.2
  boundary := valid.2.1

end LeanVmSecurity.Compose

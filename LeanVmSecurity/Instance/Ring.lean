/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Rows
public import LeanVmSecurity.Protocol.RingSwitch

set_option backward.isDefEq.respectTransparency false

/-! All sixty-four bit slices, their polynomial-basis packing, and the aligned
physical selector of the committed Keccak region. -/

@[expose] public section

namespace LeanVmSecurity.Instance

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol
open CompPoly CMlPolynomialEval

noncomputable section

/-- Interpret a numeric vector as a Boolean-function table, without changing bit order. -/
def vectorTable {F : Type} {n : ℕ} (table : Vector F (2 ^ n)) : Whir.Table F n :=
  fun u => table[((Pcs.cubeEquiv n).symm u).val]

/-- Numeric conversion cancels Boolean-function conversion. -/
theorem numeric_vectorTable {F : Type} {n : ℕ} (table : Vector F (2 ^ n)) :
    numericTable (vectorTable table) = table := by
  apply Vector.ext
  intro i hi
  simp only [numericTable, vectorTable, Vector.getElem_ofFn]
  have equal : (Pcs.cubeEquiv n).symm (Pcs.mask n ⟨i, hi⟩) = ⟨i, hi⟩ :=
    (Pcs.cubeEquiv n).symm_apply_apply ⟨i, hi⟩
  simp only [equal]

/-- A vector's Boolean-function MLE is its mixed-ring physical evaluation. -/
theorem vectorTable_mle {n : ℕ} (table : Vector K (2 ^ n)) (point : Fin n → E) :
    Whir.mle (fun u => ofK (vectorTable table u)) point =
      eval₂Mle table (algebraMap K E) (Vector.ofFn point) := by
  rw [← numericTable_eval₂, numeric_vectorTable]

/-- WHIR and Annex C enumerate the same numeric bit masks. -/
theorem whir_gkr_mle {n : ℕ} (table : Fin (2 ^ n) → E) (point : Fin n → E) :
    Whir.mle (fun u => table ((Pcs.cubeEquiv n).symm u)) point = Keccak.Gkr.mle table point := by
  rw [Whir.mle, ← (Pcs.cubeEquiv n).sum_comp, Keccak.Gkr.mle]
  apply Finset.sum_congr rfl
  intro i _
  rw [Equiv.symm_apply_apply]
  simp only [Whir.eqWeight, Keccak.Gkr.eqWeight,
    Pcs.cubeEquiv, Equiv.ofBijective_apply, Pcs.mask]

/-- Dimension identity for the committed packed Keccak piece. -/
theorem packed_height (prog : Program) (layout : Layout) :
    Piece.height prog layout .keccak = packs layout + 10 := by
  change layout.height 5 + 6 = packs layout + 10
  rw [keccak_height]

/-- The point of the physical stack selecting the packed Keccak region. -/
def packedLift (prog : Program) (layout : Layout) (point : Fin (packs layout + 10) → E) :
    Fin (stackVars prog layout) → E :=
  fun i => (pieceLift prog layout .keccak
    (Vector.cast (packed_height prog layout).symm (Vector.ofFn point)))[i.val]

/-- The packed region's MLE agrees with the physical stack at its lifted selector point. -/
theorem packedWords_eval (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (point : Fin (packs layout + 10) → E) :
    eval₂Mle (packedWords prog layout q) (algebraMap K E) (Vector.ofFn point) =
      Whir.mle (fun u => ofK (q u)) (packedLift prog layout point) := by
  rw [← numericTable_eval₂]
  have hpoint : Vector.ofFn (packedLift prog layout point) =
      pieceLift prog layout .keccak
        (Vector.cast (packed_height prog layout).symm (Vector.ofFn point)) := by
    apply Vector.ext
    intro i hi
    simp only [packedLift, Vector.getElem_ofFn]
  rw [hpoint]
  dsimp only [pieceLift]
  rw [← readPiece_eval]
  simpa only [packedWords, Vector.cast_cast, Vector.cast_rfl] using
    Algebra.eval₂Mle_cast (algebraMap K E) (packed_height prog layout)
      (readPiece prog layout q .keccak)
      (Vector.cast (packed_height prog layout).symm (Vector.ofFn point))

/-- The concrete Annex A layout reads every packed word and each of its 64 actual bits. -/
def ring (prog : Program) (layout : Layout) :
    RingSwitch.Layout (packs layout + 10) (stackVars prog layout) where
  packed q := vectorTable (packedWords prog layout q)
  slices q bit u := ZMod.castHom (dvd_refl 2) E
    (wordBits (vectorTable (packedWords prog layout q) u) bit)
  lift := packedLift prog layout
  boolean q bit u := by
    rcases Pcs.binary_cases (wordBits (vectorTable (packedWords prog layout q) u) bit) with h | h
    · exact Or.inl (h ▸ map_zero _)
    · exact Or.inr (h ▸ map_one _)
  packing q u := by
    rw [← wordBits_laneValue (vectorTable (packedWords prog layout q) u)]
    simp only [Keccak.Gkr.laneValue]
    apply Finset.sum_congr rfl
    intro bit _
    rw [show ofK (g ^ bit.val) = ofK g ^ bit.val from map_pow (algebraMap K E) _ _]
    exact mul_comm _ _
  read q point := by rw [vectorTable_mle, packedWords_eval]

/-- Recombining a packed word's permutation and slot indices recovers the word. -/
theorem slotWord_decompose (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (i : Fin (2 ^ (packs layout + 10))) :
    slotWord prog layout q
      ⟨i.val % 2 ^ (packs layout + 4), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      ⟨i.val / 2 ^ (packs layout + 4), by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        simpa only [show packs layout + 10 = packs layout + 4 + 6 by omega,
          pow_add, show (2 ^ 6 : ℕ) = 64 by decide, Nat.mul_comm] using i.isLt⟩ =
      (packedWords prog layout q)[i.val] := by
  simp only [slotWord]
  congr 1
  exact Nat.mod_add_div _ _

/-- The ring layout's bit slices are Annex C's bit witness in permutation/slot order. -/
theorem slices_correct (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (point : Fin (packs layout + 10) → E)
    (bit : Fin 64) :
    Whir.mle ((ring prog layout).slices q bit) point =
      Keccak.Gkr.mle (fun i : Fin (2 ^ (packs layout + 10)) =>
        ZMod.castHom (dvd_refl 2) E
          (bits prog layout q
            ⟨i.val % 2 ^ (packs layout + 4), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
            ⟨i.val / 2 ^ (packs layout + 4), by
              apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
              simpa only [show packs layout + 10 = packs layout + 4 + 6 by omega,
                pow_add, show (2 ^ 6 : ℕ) = 64 by decide, Nat.mul_comm] using i.isLt⟩ bit)) point := by
  change Whir.mle (fun u =>
    (fun i : Fin (2 ^ (packs layout + 10)) =>
      ZMod.castHom (dvd_refl 2) E (wordBits ((packedWords prog layout q)[i.val]) bit))
        ((Pcs.cubeEquiv (packs layout + 10)).symm u)) point = _
  refine (whir_gkr_mle (fun i : Fin (2 ^ (packs layout + 10)) =>
    ZMod.castHom (dvd_refl 2) E (wordBits ((packedWords prog layout q)[i.val]) bit)) point).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  simp only [bits, slotWord_decompose]

/-- Lane packing of Annex C's bit witness is the same committed physical word. -/
theorem packed_correct (prog : Program) (layout : Layout)
    (q : Whir.Table K (stackVars prog layout)) (point : Fin (packs layout + 10) → E) :
    Whir.mle (fun u => ofK ((ring prog layout).packed q u)) point =
      Keccak.Gkr.mle (fun i : Fin (2 ^ (packs layout + 10)) =>
        Keccak.Gkr.laneValue (ofK g)
          (bits prog layout q
            ⟨i.val % 2 ^ (packs layout + 4), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
            ⟨i.val / 2 ^ (packs layout + 4), by
              apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
              simpa only [show packs layout + 10 = packs layout + 4 + 6 by omega,
                pow_add, show (2 ^ 6 : ℕ) = 64 by decide, Nat.mul_comm] using i.isLt⟩)) point := by
  change Whir.mle (fun u =>
    (fun i : Fin (2 ^ (packs layout + 10)) => ofK ((packedWords prog layout q)[i.val]))
      ((Pcs.cubeEquiv (packs layout + 10)).symm u)) point = _
  refine (whir_gkr_mle (fun i : Fin (2 ^ (packs layout + 10)) =>
    ofK ((packedWords prog layout q)[i.val])) point).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  simp only [bits, slotWord_decompose, wordBits_laneValue]

end
end LeanVmSecurity.Instance

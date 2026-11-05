/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.Reduction
public import LeanVmSecurity.Protocol.TableSumcheck
public import LeanVmSecurity.Protocol.RingSwitch
public import LeanVmSecurity.Keccak.Gkr.Knowledge

/-! Structural interfaces between the physical PCS stack, logical VM rows, and the packed Keccak region. These are integration premises, rather than cryptographic assumptions. -/

@[expose] public section

namespace LeanVmSecurity.Compose

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security

noncomputable section

/-- The GKR namespace, whose full standalone certificate includes an external instance-point adapter. -/
abbrev GkrWitness := LeanVmSecurity.Keccak.Gkr.Witness

/-- Whether a logical column is an output proved by GKR rather than a physical stack opening. -/
def virtualOutput (claim : ColumnClaim) : Prop :=
  match claim.column with
  | .table table column => table.val = 5 ∧ 90 ≤ column ∧ column < 115
  | .boundary _ => False

/-- The physical-stack interpretation owed by the stacking and Keccak-layout integration. The fourteen unused Keccak slots are included in the bit/packed agreement. -/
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
            ⟨b.val / 2 ^ (packs + 4), by sorry⟩ z)) point
  /-- The packed word at every point is the lane packing of that same Boolean witness. -/
  packed_correct : ∀ q (point : Fin (packs + 10) → E),
    Whir.mle (fun u => ofK (ring.packed q u)) point =
      Keccak.Gkr.mle (fun b : Fin (2 ^ (packs + 10)) =>
        Keccak.Gkr.laneValue (ofK g)
          (bits q ⟨b.val % 2 ^ (packs + 4), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
            ⟨b.val / 2 ^ (packs + 4), by sorry⟩)) point
  /-- The two-segment permutation relation discharges the row-level semantic Keccak obligation. -/
  keccak_semantics : ∀ q,
    Keccak.Gkr.InputRelation (ofK g)
      (fun b lane => ofK ((((interpret q).rows 5)[b.val]?.getD #[])[90 + lane.val]?.getD 0))
      (bits q) → (interpret q).execution.KeccakRowsValid

/-- The logical output-lane table is fixed by the same physical candidate as the bus and AIR summands. -/
def StackLayout.outputs {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (q : Whir.Table K M) : Fin (2 ^ (p + 4)) → Fin 25 → E :=
  fun b lane => ofK ((((stack.interpret q).rows 5)[b.val]?.getD #[])[90 + lane.val]?.getD 0)

/-- Claims on the three memory limbs at the fresh public-input line point; no prover value is sent. -/
def publicInputClaims (layout : Layout) (input : PublicInput) (r : E) : List ColumnClaim :=
  (List.finRange 3).map fun limb =>
    ⟨.boundary (.memory limb), r :: List.replicate (layout.memoryLog - 1) 0,
      if limb.val = 0 then (1 - r) * ofK (input.lanes 0) + r * ofK (input.lanes 2)
      else if limb.val = 1 then (1 - r) * ofK (input.lanes 1) + r * ofK (input.lanes 3)
      else 0⟩

/-- Convert only physical claims into PCS weights, preserving their public order. -/
def physicalClaims {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (claims : List ColumnClaim) : List (Whir.Claim E M) := by
  classical
  exact (claims.filter fun claim => decide (¬ virtualOutput claim)).map stack.columnClaim

/-- The semantic input obligation before the bus: AIR riders, natural bus balance and counts, public input, and both Keccak segments, all on the same physical stack. -/
def StackValid {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (q : Whir.Table K M) : Prop :=
  Bus.Input layout (stack.interpret q) ∧ (stack.interpret q).execution.PublicBoundary input ∧
    Keccak.Gkr.InputRelation (ofK g) (stack.outputs q) (stack.bits q)

/-- The retained stack obligation supplies every field of the semantic arithmetization relation. -/
theorem stackValid_satisfiedBy {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (q : Whir.Table K M)
    (valid : StackValid stack input q) : SatisfiedBy prog input (stack.interpret q).execution := by sorry

end
end LeanVmSecurity.Compose

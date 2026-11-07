/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Verifier
public import LeanVmSecurity.Instance.Claims
public import LeanVmSecurity.Instance.Ring
public import LeanVmSecurity.Instance.Bounds
public import LeanVmSecurity.Compose.Coordinates

/-! Runtime setup of the pinned SET byte-verifier fixture. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurityTests.Wire
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol
open LeanVmSecurity.Wire LeanVmSecurity.Instance

/-- The two-instruction fixture writes seven and stops before its final instruction. -/
def program : Program := ⟨1, by decide,
  ![.setConstant (gpow 2) (E.ofLimbs (K.ofBits 7) 0 0), .setConstant (gpow 3) 0]⟩

/-- One executed SET row with the mandatory physical memory and Keccak padding. -/
def layout : Layout := ⟨fun i => if i.val = 2 then 1 else 0, 16⟩


/-- The live physical words. -/
theorem placed_eq : (blocks program layout).total = 308293 := by
  rw [blocks_total]
  decide +kernel

/-- The computed stack dimension. -/
theorem stack_eq : stackVars program layout = 19 := by
  rw [stackVars, placed_eq]
  decide +kernel

/-- The computed Keccak packing dimension. -/
theorem packs_eq : packs layout = 5 := by rfl

/-- Runtime schedule. -/
def schedule : Whir.Schedule K 19 :=
  .more 6 (Pcs.encoding 13 1 (by decide)) 223
    (.more 4 (Pcs.encoding 9 4 (by decide)) 56
      (.last 4 5 (Pcs.encoding 5 7 (by decide)) 32))

/-- Physical column weights, at the fixture's concrete stack width. -/
def fixtureColumns : ColumnClaim → Whir.Claim E 19 := by
  exact stack_eq ▸ columnClaimFast program layout

/-- Packed-region selectors, at the fixture's concrete Keccak and stack widths. -/
def fixtureLift : (Fin 15 → E) → Fin 19 → E := by
  exact stack_eq ▸ packedLift program layout

/-- Exact runtime setup of the pinned honest proof, including the initial lane rotation. -/
def config : SetupData program 19 5 where
  layout := layout
  columnClaim := fun claim => Compose.permuteClaim (Compose.initialPermutation schedule) (fixtureColumns claim)
  packedLift := fun point => fixtureLift point ∘ Compose.initialPermutation schedule
  schedule := schedule
  initialRowWords := 38


end LeanVmSecurityTests.Wire

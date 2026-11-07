/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.Model
public import LeanVmSecurity.Keccak.Native

/-! The fixed Keccak padding state supplies every public padding-row output lane. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Protocol
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Prepare all lanes of the zero-input permutation with one scalar Keccak invocation. -/
def paddingState : Vector K 25 :=
  let state := CompStark.Keccak.f1600 (Array.ofFn (fun _ : Fin 25 => (0 : UInt64)))
  Vector.ofFn fun i : Fin 25 => wordLane (state[i.val]!)

/-- Each prepared lane equals the VM's exact zero-state Keccak output. -/
theorem paddingState_get (i : Fin 25) :
    paddingState[i] = wordLane (keccakState (fun _ => 0) i) := by
  simp only [paddingState, Fin.getElem_fin, Vector.getElem_ofFn, CompStark.Keccak.f1600_eq]
  rfl

/-- Public padding rows read a shared complete permutation image. -/
def paddingRowPrepared (t : Fin 6) (c : Nat) : E :=
  if h : t.val = 5 ∧ 90 ≤ c ∧ c < 115 then
    ofK (paddingState[(⟨c-90,by omega⟩ : Fin 25)])
  else 0

/-- Preparing the fixed permutation preserves every padding-row coordinate. -/
@[csimp] theorem paddingRow_prepared : paddingRow = paddingRowPrepared := by
  funext t c
  simp only [paddingRow, paddingRowPrepared, paddingState_get]

end LeanVmSecurity.Protocol

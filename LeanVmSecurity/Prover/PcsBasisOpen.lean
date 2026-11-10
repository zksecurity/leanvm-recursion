/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsBasisTensor

/-! Certified projected execution of the complete production PCS opener. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus CompStark.Pcs
attribute [local irreducible] setup buildWeight laneRounds openWhirM Keccak.Writer.sample
  Keccak.Writer.sampleMany CompStark.Keccak.f1600

/-- The production combined opener with projected Basis preparation and six small lane rounds. -/
def openBasisM {M : Type → Type} [Monad M] (mark : String → Bool → M Unit) (workers : Nat)
    (logN : Nat) (initial : Commitment.Initial) (stack : ByteArray) (points : Array PointClaim)
    (ringPoint : Array Scalar) (qOffset : Nat) (writer : Keccak.Writer) : ExceptT String M WhirResult := do
  if 6 ≤ logN then
    liftM (mark "pcs" true)
    measuredThen mark "ring" (fun _ => .ok (setup points.size writer)) fun (prepared, writer) =>
      measuredThen mark "basis" (fun _ => prepareOpeningBasis logN stack points ringPoint qOffset prepared) fun basis =>
        measuredThen mark "lanes" (fun _ => .ok (factoredLaneRounds basis writer)) fun (table, weight, writer) => do
          let result ← openWhirM mark workers logN initial table weight writer
          liftM (mark "pcs" false)
          return result
  else throw "combined opening requires six complete lane variables"

/-- Measured pure kernels expose only values certified by their successful result. -/
private theorem measuredThen_congr {M : Type → Type} [Monad M]
    (mark : String → Bool → M Unit) (label : String) (kernel : Unit → Except String α)
    (f g : α → ExceptT String M β)
    (same : ∀ a, kernel () = .ok a → f a = g a) :
    measuredThen mark label kernel f = measuredThen mark label kernel g := by
  unfold measuredThen
  apply congrArg (fun next => (liftM (mark label true) : ExceptT String M Unit) >>= next)
  funext _
  cases result : kernel () with
  | error _ => rfl
  | ok a =>
    apply congrArg (fun next => (liftM (mark label false) : ExceptT String M Unit) >>= next)
    funext _
    exact same a result

/-- The compiled production opener preserves the complete native specification and its completeness. -/
@[csimp] theorem openM_code : @openM = @openBasisM := by
  funext M inst mark workers logN initial stack points ringPoint offset writer
  unfold openM openBasisM
  split
  · rename_i large
    apply bind_congr
    intro _
    apply measuredThen_congr
    intro selected equality
    have retained : selected = setup points.size writer := (Except.ok.inj equality).symm
    subst selected
    cases setting : setup points.size writer with
    | mk prepared next =>
      dsimp only
      apply measuredThen_congr
      intro basis success
      have success' : prepareOpeningBasis logN stack points ringPoint offset
          (setup points.size writer).1 = .ok basis := by
        simpa only [setting] using success
      have same := preparedLaneRounds_setup logN large stack points ringPoint offset writer basis success'
      simp only [setting] at same
      rw [same]
  · rfl

end LeanVmSecurity.Prover.PcsNative

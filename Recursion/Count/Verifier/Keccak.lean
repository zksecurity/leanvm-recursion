/-
  Recursion.Count.Verifier.Keccak

  The counted Keccak reduction and ring switching erase to leanVM's.
-/

module

public import RecursionStatement.Count.Verifier.Keccak
public import Recursion.Count.Verifier.Phases

/-!
# The Keccak reduction: erasures
-/

namespace Recursion.CV

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Recursion.Counted Recursion.CProgram

@[expose] public section

@[simp] theorem erase_keccakPackRoundsC : ∀ (point : List E) (value scale : E),
    (keccakPackRoundsC point value scale).erase = keccakPackRounds point value scale
  | [], _, _ => rfl
  | r :: rs, value, scale => by
    simp only [keccakPackRoundsC, keccakPackRounds, bind_eq, pure_eq, erase_bind,
      erase_sumcheckRoundPolyC, erase_sampleChallenge, erase_comp, VerifierProgram.bind_eq,
      VerifierProgram.pure_eq]
    congr 1; funext m; congr 1; funext c
    show VerifierProgram.bind ((keccakPackRoundsC rs _ _).erase) _ = _
    rw [erase_keccakPackRoundsC rs]
    rfl

@[simp] theorem erase_verifyKeccakLayerC (logSteps step : ℕ) (claim : KeccakClaim) :
    (verifyKeccakLayerC logSteps step claim).erase = verifyKeccakLayer logSteps step claim := by
  simp only [verifyKeccakLayerC, verifyKeccakLayer, bind_eq, erase_bind,
    erase_readScalars, erase_require_priced, erase_sampleChallenge, erase_comp, erase_tick,
    erase_keccakPackRoundsC, erase_sumcheckC, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind]

@[simp] theorem erase_keccakLayersC (logSteps : ℕ) : ∀ (steps : List ℕ) (claim : KeccakClaim),
    (keccakLayersC logSteps steps claim).erase = keccakLayers logSteps steps claim
  | [], _ => rfl
  | d :: ds, claim => by
    simp only [keccakLayersC, keccakLayers, bind_eq, erase_bind, erase_verifyKeccakLayerC,
      VerifierProgram.bind_eq]
    congr 1; funext c; exact erase_keccakLayersC logSteps ds c

@[simp] theorem erase_keccakOpenC (logSteps : ℕ) (claim : KeccakClaim) (first count : ℕ)
    (value : E) : (keccakOpenC logSteps claim first count value).erase =
      keccakOpen logSteps claim first count value := by
  simp only [keccakOpenC, keccakOpen, bind_eq, erase_bind, erase_sumcheckC, erase_comp, erase_tick,
    VerifierProgram.bind_eq, VerifierProgram.pure_eq]

@[simp] theorem erase_verifyKeccakC (logSteps : ℕ) (inst output : List E) :
    (verifyKeccakC logSteps inst output).erase = verifyKeccak logSteps inst output := by
  simp only [verifyKeccakC, verifyKeccak, bind_eq, pure_eq, erase_bind, erase_sampleChallenges,
    erase_ite, erase_readScalar, erase_ret, erase_comp, erase_tick, erase_keccakLayersC,
    erase_keccakOpenC,
    erase_require_priced, erase_sumcheckC, erase_readScalars, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq, VerifierProgram.bind]

@[simp] theorem erase_keccakPhaseClaimsC (layout : Layout) (claims : List ColumnClaim) :
    (keccakPhaseClaimsC layout claims).erase = keccakPhaseClaims layout claims := by
  simp only [keccakPhaseClaimsC, keccakPhaseClaims, bind_eq, erase_bind, erase_comp,
    erase_require_priced, erase_verifyKeccakC, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind]

/-- **Ring switching, described**: the target and the weight's Frobenius coefficients. -/
theorem erase_ringSwitchDC (sv : List E) : (ringSwitchDC sv).erase =
    (VerifierProgram.sampleChallenges ringMapShifts.length).bind fun ch ↦
      .ret (polyEval (sv.map (phiMap · ch)) gen, ringCoefficients ch) := by
  simp only [ringSwitchDC, bind_eq, erase_bind, erase_sampleChallenges, erase_comp]

/-- Ring switching's weight is `ringWeight point · coefficients`. -/
theorem ringSwitch_eq (point sv : List E) : ringSwitch point sv =
    (ringSwitchDC sv).erase.bind fun y ↦ .ret (y.1, fun r' ↦ ringWeight point r' y.2) := by
  rw [erase_ringSwitchDC, ringSwitch, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  rfl

instance (point : List E) (value scale : E) :
    Erases (keccakPackRoundsC point value scale) (keccakPackRounds point value scale) :=
  ⟨erase_keccakPackRoundsC point value scale⟩
instance (logSteps step : ℕ) (claim : KeccakClaim) :
    Erases (verifyKeccakLayerC logSteps step claim) (verifyKeccakLayer logSteps step claim) :=
  ⟨erase_verifyKeccakLayerC logSteps step claim⟩
instance (logSteps : ℕ) (steps : List ℕ) (claim : KeccakClaim) :
    Erases (keccakLayersC logSteps steps claim) (keccakLayers logSteps steps claim) :=
  ⟨erase_keccakLayersC logSteps steps claim⟩
instance (logSteps : ℕ) (claim : KeccakClaim) (first count : ℕ) (value : E) :
    Erases (keccakOpenC logSteps claim first count value)
      (keccakOpen logSteps claim first count value) :=
  ⟨erase_keccakOpenC logSteps claim first count value⟩
instance (logSteps : ℕ) (inst output : List E) :
    Erases (verifyKeccakC logSteps inst output) (verifyKeccak logSteps inst output) :=
  ⟨erase_verifyKeccakC logSteps inst output⟩
instance (layout : Layout) (claims : List ColumnClaim) :
    Erases (keccakPhaseClaimsC layout claims) (keccakPhaseClaims layout claims) :=
  ⟨erase_keccakPhaseClaimsC layout claims⟩

end
end Recursion.CV

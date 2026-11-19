/-
  Recursion.Count.Verifier.Whir

  The counted WHIR opening and verifier erase to leanVM's.
-/

module

public import RecursionStatement.Count.Verifier.Whir
public import Recursion.Count.Verifier.Keccak

/-!
# The WHIR opening and the verifier: erasures
-/

namespace Recursion.CV

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Recursion.Counted Recursion.CProgram

@[expose] public section

@[simp] theorem erase_foldRoundsTC : ∀ (n : ℕ) (s : WhirStateT) (lf : List E),
    (foldRoundsTC n s lf).erase = foldRoundsT n s lf
  | 0, _, _ => rfl
  | n + 1, s, lf => by
    simp only [foldRoundsTC, foldRoundsT, bind_eq, erase_bind, erase_sampleChallenge, erase_comp,
      erase_sumcheckRoundPolyC, VerifierProgram.bind_eq, VerifierProgram.bind]
    congr 1; funext c; congr 1; funext q
    exact erase_foldRoundsTC n _ _

@[simp] theorem erase_tailRoundsTC : ∀ (n : ℕ) (target : E) (quad : List E),
    (tailRoundsTC n target quad).erase = tailRoundsT n target quad
  | 0, _, _ => rfl
  | n + 1, _, quad => by
    simp only [tailRoundsTC, tailRoundsT, bind_eq, pure_eq, erase_bind, erase_sampleChallenge,
      erase_comp, erase_ite, erase_ret, erase_sumcheckRoundPolyC, VerifierProgram.bind_eq,
      VerifierProgram.pure_eq, VerifierProgram.bind]
    congr 1; funext c
    split
    · rfl
    · congr 1; funext q
      show VerifierProgram.bind ((tailRoundsTC n _ q).erase) _ = _
      rw [erase_tailRoundsTC n]

@[simp] theorem erase_foldRoundsC : ∀ (n : ℕ) (s : WhirState) (lf : List E),
    (foldRoundsC n s lf).erase = foldRounds n s lf
  | 0, _, _ => rfl
  | n + 1, s, lf => by
    simp only [foldRoundsC, foldRounds, bind_eq, erase_bind, erase_sampleChallenge, erase_comp,
      erase_sumcheckRoundPolyC, VerifierProgram.bind_eq, VerifierProgram.bind]
    congr 1; funext c; congr 1; funext q
    exact erase_foldRoundsC n _ _

@[simp] theorem erase_tailRoundsC : ∀ (n : ℕ) (quad : List E),
    (tailRoundsC n quad).erase = tailRounds n quad
  | 0, _ => rfl
  | n + 1, quad => by
    simp only [tailRoundsC, tailRounds, bind_eq, pure_eq, erase_bind, erase_sampleChallenge,
      erase_comp, erase_ite, erase_ret, erase_sumcheckRoundPolyC, VerifierProgram.bind_eq,
      VerifierProgram.pure_eq, VerifierProgram.bind]
    congr 1; funext c
    split
    · rfl
    · congr 1; funext q
      show VerifierProgram.bind ((tailRoundsC n q).erase) _ = _
      rw [erase_tailRoundsC n]

@[simp] theorem erase_whirLevelsC (logN laneFolds : ℕ) (eb : List E → E) (bp : ℕ → ℕ) :
    ∀ (index : ℕ) (levels : List Whir.Level) (s : WhirState) (shapes : List WShape),
      (whirLevelsC logN laneFolds eb bp index levels s shapes).erase =
        whirLevels logN laneFolds eb index levels s
  | _, [], _, _ => rfl
  | index, level :: rest, s, shapes => by
    simp only [whirLevelsC, whirLevels, bind_eq, erase_bind, erase_foldRoundsC,
      VerifierProgram.bind_eq]
    congr 1; funext r
    obtain ⟨s1, lf⟩ := r
    cases rest with
    | nil =>
      simp only [erase_comp, erase_tick, erase_readScalars, erase_ret, erase_grindProofOfWork,
        erase_sampleQueriesC, erase_sampleChallenge, erase_queryOpenings, erase_sumcheckRoundPolyC,
        erase_tailRoundsC, erase_require_priced, pure_eq, erase_bind,
        VerifierProgram.pure_eq, VerifierProgram.bind]
    | cons next rest =>
      simp only [erase_comp, erase_tick, erase_readCommitment, erase_sampleChallenges,
        erase_readScalar, erase_ret, erase_grindProofOfWork, erase_sampleQueriesC,
        erase_sampleChallenge, erase_queryOpenings, erase_sumcheckRoundPolyC, pure_eq,
        erase_bind, erase_whirLevelsC logN laneFolds eb bp (index + 1) (next :: rest),
        VerifierProgram.pure_eq, VerifierProgram.bind]

@[simp] theorem erase_verifyWhirC (logN logInvRate : ℕ) (target : E) (eb : List E → E)
    (bp : ℕ → ℕ) : (verifyWhirC logN logInvRate target eb bp).erase =
      verifyWhir logN logInvRate target eb := by
  simp only [verifyWhirC, verifyWhir, bind_eq, erase_bind, erase_tick, erase_liftOption,
    erase_sumcheckRoundPolyC, erase_whirLevelsC, VerifierProgram.bind_eq]

@[simp] theorem erase_verifyStackedOpeningC (stackLog logInvRate : ℕ) (claims : List StackClaim)
    (bp : ℕ → ℕ) : (verifyStackedOpeningC stackLog logInvRate claims bp).erase =
      verifyStackedOpening stackLog logInvRate claims := by
  simp only [verifyStackedOpeningC, verifyStackedOpening, bind_eq, erase_bind,
    erase_sampleChallenge, erase_comp, erase_verifyWhirC, VerifierProgram.bind_eq,
    VerifierProgram.bind]

@[simp] theorem erase_verifyExecutionClaimsC (bytecode : List K) (publicInput : Digest) :
    (verifyExecutionClaimsC bytecode publicInput).erase =
      verifyExecutionClaims computedBytecodeValue bytecode publicInput := by
  simp only [verifyExecutionClaimsC, verifyExecutionClaims, bind_eq, erase_bind,
    erase_readAnnouncedSizesC, erase_commitStackC, erase_verifyBusBalanceC, erase_tablePhaseClaimsC,
    erase_publicInputPhaseC, erase_comp, erase_keccakPhaseClaimsC, erase_verifyStackedOpeningC,
    ringSwitch_eq, VerifierProgram.bind_eq, VerifierProgram.bind_assoc, vp_ret_bind]

/-- **The leanVM verifier program, counted, erases to it.** -/
theorem erase_leanVmVerifierProgramC (bytecode : List K) (publicInput : Digest) :
    (leanVmVerifierProgramC bytecode publicInput).erase =
      leanVmVerifierProgram bytecode publicInput := by
  simp only [leanVmVerifierProgramC, leanVmVerifierProgram, verifyExecution_claims, bind_eq,
    pure_eq, erase_bind, erase_verifyExecutionClaimsC, erase_ret, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq]

instance (n : ℕ) (s : WhirStateT) (lf : List E) :
    Erases (foldRoundsTC n s lf) (foldRoundsT n s lf) :=
  ⟨erase_foldRoundsTC n s lf⟩
instance (n : ℕ) (target : E) (quad : List E) :
    Erases (tailRoundsTC n target quad) (tailRoundsT n target quad) :=
  ⟨erase_tailRoundsTC n target quad⟩
instance (bytecode : List K) (publicInput : Digest) :
    Erases (verifyExecutionClaimsC bytecode publicInput)
      (verifyExecutionClaims computedBytecodeValue bytecode publicInput) :=
  ⟨erase_verifyExecutionClaimsC bytecode publicInput⟩

end
end Recursion.CV

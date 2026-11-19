/-
  Recursion.Count.Verifier.Phases

  The counted phases before the Keccak reduction erase to leanVM's.
-/

module

public import RecursionStatement.Count.Verifier.Phases
public import Recursion.Count.Verifier.Sumcheck

/-!
# The phases before the Keccak reduction: erasures
-/

namespace Recursion.CV

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Recursion.Counted Recursion.CProgram

@[expose] public section

@[simp] theorem erase_comp {α : Type} (n : ℕ) (v : α) : (comp n v).erase = .ret v := rfl

@[simp] theorem erase_readAnnouncedSizesC (bytecode : List K) :
    (readAnnouncedSizesC bytecode).erase = readAnnouncedSizes bytecode := by
  simp only [readAnnouncedSizesC, readAnnouncedSizes, bind_eq, pure_eq, erase_bind,
    erase_readScalars, erase_require_priced, erase_tick, erase_liftOption, erase_ret,
    VerifierProgram.bind_eq, VerifierProgram.pure_eq]

@[simp] theorem erase_commitStackC (logN logInvRate : ℕ) :
    (commitStackC logN logInvRate).erase = commitStack logN logInvRate := by
  simp only [commitStackC, commitStack, bind_eq, erase_bind, erase_tick, erase_liftOption,
    VerifierProgram.bind_eq]
  congr 1; funext config
  rcases config with _ | ⟨level, _⟩
  · rfl
  · simp only [levelShape, erase_tick, erase_readCommitment]

@[simp] theorem erase_verifyBusBalanceC (layout : Layout) :
    (verifyBusBalanceC layout).erase = verifyBusBalance computedBytecodeValue layout := by
  simp only [verifyBusBalanceC, verifyBusBalance, bind_eq, pure_eq, erase_bind, erase_comp,
    erase_sampleChallenges, erase_sampleChallenge, erase_verifyGkrGrandProductsC,
    VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind]
  congr 1; funext alphas; congr 1; funext beta; congr 1; funext r
  obtain ⟨countRoot, point, treeValues⟩ := r
  simp only [erase_require_priced, erase_readScalars, erase_readScalar, erase_comp,
    computedBytecodeValueC, computedBytecodeValue, erase_ret, VerifierProgram.bind]
  rfl

@[simp] theorem erase_tableTermsClaimsC (cP fP point : List E) :
    ∀ rows cursor final claims, (tableTermsClaimsC cP fP point rows cursor final claims).erase =
      tableTermsClaims cP fP point rows cursor final claims
  | [], _, _, _ => rfl
  | (table, height, forms, weight) :: rest, cursor, final, claims => by
    simp only [tableTermsClaimsC, tableTermsClaims, bind_eq, erase_bind, erase_readScalars,
      erase_comp, VerifierProgram.bind_eq]
    congr 1; funext evaluations
    exact erase_tableTermsClaimsC cP fP point rest _ _ _

@[simp] theorem erase_tableSumcheckClaimsC (heights : List ℕ) (busForms : List (List Form))
    (cP fP eqPoint : List E) (target : E) :
    (tableSumcheckClaimsC heights busForms cP fP eqPoint target).erase =
      tableSumcheckClaims heights busForms cP fP eqPoint target := by
  simp only [tableSumcheckClaimsC, tableSumcheckClaims, bind_eq, pure_eq, erase_bind, erase_comp,
    erase_tick, erase_sumcheckC, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind]
  congr 1; funext r
  obtain ⟨challenges, claim⟩ := r
  simp only [erase_tableTermsClaimsC]
  congr 1; funext r
  obtain ⟨final, claims⟩ := r
  simp only [erase_require_priced, erase_ret]

@[simp] theorem erase_tablePhaseClaimsC (layout : Layout) (bus : BusResult) :
    (tablePhaseClaimsC layout bus).erase = tablePhaseClaims layout bus := by
  simp only [tablePhaseClaimsC, tablePhaseClaims, bind_eq, erase_bind, erase_comp,
    erase_sampleChallenge, erase_tableSumcheckClaimsC, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq, VerifierProgram.bind]

@[simp] theorem erase_publicInputPhaseC (layout : Layout) (publicInput : Digest) :
    (publicInputPhaseC layout publicInput).erase = publicInputPhase layout publicInput := by
  simp only [publicInputPhaseC, publicInputPhase, bind_eq, erase_bind, erase_comp,
    erase_sampleChallenge, VerifierProgram.bind_eq, VerifierProgram.pure_eq]

instance (bytecode : List K) :
    Erases (readAnnouncedSizesC bytecode) (readAnnouncedSizes bytecode) :=
  ⟨erase_readAnnouncedSizesC bytecode⟩
instance (logN logInvRate : ℕ) :
    Erases (commitStackC logN logInvRate) (commitStack logN logInvRate) :=
  ⟨erase_commitStackC logN logInvRate⟩
instance (layout : Layout) :
    Erases (verifyBusBalanceC layout) (verifyBusBalance computedBytecodeValue layout) :=
  ⟨erase_verifyBusBalanceC layout⟩
instance (cP fP point : List E) (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E)
    (claims : List ColumnClaim) : Erases (tableTermsClaimsC cP fP point rows cursor final claims)
      (tableTermsClaims cP fP point rows cursor final claims) :=
  ⟨erase_tableTermsClaimsC cP fP point rows cursor final claims⟩
instance (heights : List ℕ) (busForms : List (List Form)) (cP fP eqPoint : List E) (target : E) :
    Erases (tableSumcheckClaimsC heights busForms cP fP eqPoint target)
      (tableSumcheckClaims heights busForms cP fP eqPoint target) :=
  ⟨erase_tableSumcheckClaimsC heights busForms cP fP eqPoint target⟩
instance (layout : Layout) (publicInput : Digest) :
    Erases (publicInputPhaseC layout publicInput) (publicInputPhase layout publicInput) :=
  ⟨erase_publicInputPhaseC layout publicInput⟩
instance (layout : Layout) : Erases ((verifyBusBalanceC layout).bind (tablePhaseClaimsC layout))
    ((verifyBusBalance computedBytecodeValue layout).bind (tablePhaseClaims layout)) :=
  ⟨by rw [erase_bind, erase_verifyBusBalanceC]; simp only [erase_tablePhaseClaimsC]⟩

end
end Recursion.CV

/-
  Recursion.Count.Verifier.Sumcheck

  The counted sumcheck rounds, GKR walk and query groups erase to leanVM's.
-/

module

public import RecursionStatement.Count.Verifier.Sumcheck
public import Recursion.Count.Program

/-!
# Sumcheck and GKR: erasures
-/

namespace Recursion.CV

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile Recursion.Counted
open Recursion.CProgram

@[expose] public section

@[simp] theorem erase_sumcheckRoundPolyC (count : ℕ) (claim : E) (eq : Option E) :
    (sumcheckRoundPolyC count claim eq).erase = sumcheckRoundPoly count claim eq := by
  cases eq <;>
    simp only [sumcheckRoundPolyC, sumcheckRoundPoly, bind_eq, pure_eq, erase_bind,
      erase_readScalar, erase_readScalars, erase_lift, erase_ret, priced_val] <;> rfl

@[simp] theorem erase_sumcheckC (claim : E) (count : ℕ) :
    ∀ eqs, (sumcheckC claim count eqs).erase = sumcheck claim count eqs
  | [] => rfl
  | e :: es => by
    simp only [sumcheckC, sumcheck, bind_eq, pure_eq, erase_bind, erase_sumcheckRoundPolyC,
      erase_sampleChallenge, erase_lift, erase_ret, polyEvalC, priced_val]
    congr 1; funext m; congr 1; funext c
    show (VerifierProgram.bind ((sumcheckC (polyEval m c) count es).erase) _) = _
    rw [erase_sumcheckC (polyEval m c) count es]
    rfl

@[simp] theorem erase_gkrStepC (step : ℕ) (s : GkrState) :
    (gkrStepC step s).erase = gkrStep step s := by
  simp only [gkrStepC, gkrStep, bind_eq, erase_bind, erase_sampleChallenge, erase_lift,
    priced_val, erase_readScalars]
  congr 1; funext c
  show VerifierProgram.bind ((sumcheckC _ _ _).erase) _ = _
  rw [erase_sumcheckC]
  congr 1; funext r
  rcases r with ⟨x, claim⟩
  simp only [erase_require_priced, erase_sampleChallenges]
  rfl

@[simp] theorem erase_gkrLayersC : ∀ (n : ℕ) (s : GkrState),
    (gkrLayersC n s).erase = gkrLayers n s
  | 0, _ => rfl
  | 1, s => by
    simp only [gkrLayersC, gkrLayers, bind_eq, erase_bind, erase_gkrStepC]
    rfl
  | n + 2, s => by
    simp only [gkrLayersC, gkrLayers, erase_tick]
    split
    · simp only [bind_eq, erase_bind, erase_gkrStepC]
      congr 1; funext s'; exact erase_gkrLayersC (n + 1) s'
    · simp only [bind_eq, erase_bind, erase_gkrStepC]
      congr 1; funext s'; exact erase_gkrLayersC n s'

@[simp] theorem erase_verifyGkrGrandProductsC (depth : ℕ) :
    (verifyGkrGrandProductsC depth).erase = verifyGkrGrandProducts depth := by
  simp only [verifyGkrGrandProductsC, verifyGkrGrandProducts, bind_eq, pure_eq, erase_bind,
    erase_readScalar, erase_gkrLayersC, erase_ret]
  rfl

@[simp] theorem erase_abProgC :
    abProgC.erase = LeanVM.Protocol.EndToEnd.Front.abProg := by
  simp only [abProgC, LeanVM.Protocol.EndToEnd.Front.abProg, bind_eq, pure_eq, erase_bind,
    erase_sampleChallenges, erase_sampleChallenge, erase_ret]

@[simp] theorem erase_sampleQueriesAuxC (depth : ℕ) :
    ∀ fuel remaining, (sampleQueriesAuxC depth fuel remaining).erase =
      sampleQueriesAux depth fuel remaining
  | 0, _ => rfl
  | fuel + 1, remaining => by
    simp only [sampleQueriesAuxC, sampleQueriesAux, erase_tick]
    split
    · rfl
    · simp only [bind_eq, erase_bind, erase_sampleChallenge, erase_lift, priced_val]
      congr 1; funext e
      show VerifierProgram.bind ((sampleQueriesAuxC depth fuel _).erase) _ = _
      rw [erase_sampleQueriesAuxC depth fuel]
      rfl

@[simp] theorem erase_sampleQueriesC (depth count : ℕ) :
    (sampleQueriesC depth count).erase = sampleQueries depth count :=
  erase_sampleQueriesAuxC depth count count

@[simp] theorem erase_queryFragC (depth t i : ℕ) :
    (queryFragC depth t i).erase = LeanVM.Protocol.Whir.Sound.queryFrag depth t i := by
  simp only [queryFragC, LeanVM.Protocol.Whir.Sound.queryFrag, bind_eq, pure_eq, erase_bind,
    erase_sampleQueriesC, erase_sampleChallenge, erase_queryOpenings, erase_ret]
  rfl

end
end Recursion.CV

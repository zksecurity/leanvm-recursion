/-
  RecursionStatement.Doom.Table

  The executable doom of leanVM's table sumcheck, and of the bus phase followed by it at leanISA.
-/

module

public import RecursionStatement.Doom.Bus

/-!
# The table sumcheck

* `tableRelB I j`: the rounds' relation at stage `j` (`SumcheckRound.rel (tableFamily I) j`),
  decided through its invariant and running claim; the family's round polynomials are not needed.
* `tableTermsB`, `tableSumcheckB`, `tablePhaseB`: `tableTermsSpec`, `tableSumcheckSpec`,
  `tablePhaseSpec`.
* `busTableB`: `busTableSpec_leanIsa`, the bus phase then the table sumcheck at the leanISA
  instance.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.TableSumcheck
open LeanVM.Protocol.LeanIsa CompPoly

@[expose] public section

section Rel

variable (I : M3Instance)

instance instDecidableAuxStage (ch : List E) (q : Column I.μ) : Decidable (I.auxStage ch q) :=
  decidable_of_iff (I.keccak.all fun r ↦ decide (r.HoldsOn (I.keccakColumn r q)
      ((ch.drop (I.τmax - r.logSteps)).reverse))) (by
    unfold M3Instance.auxStage
    cases I.keccak <;> simp)

instance instDecidableTableInv (ctx : SumcheckRound.Ctx (Data I) (TheOracle I) Unit) (j : ℕ)
    (c : Vector E j) : Decidable (TableSumcheck.inv I ctx j c) :=
  @instDecidableAnd _ _ (@instDecidableAnd _ _ (List.decidableBAll _ _) inferInstance) inferInstance

/-- **The table sumcheck's stage relation, computed**: the invariant, and the running claim of the
virtual polynomial. -/
def tableRelB (j : ℕ) (x : SumcheckRound.Stmt (Data I) E j) (o : ∀ i, TheOracle I i) : Bool :=
  decide (TableSumcheck.inv I ((x.1, o), ()) j x.2.1) &&
    decide (x.2.2 = Sumcheck.claim (tableSummand I) Sumcheck.unitWeights ((x.1, o), ()) j x.2.1)

end Rel

section Phase

variable (I : M3Instance) (hI : Bus.Conditions I) (cl : Word → List (∀ i, TheOracle I i))
  (input : I.Stmt) (layout : Verifier.Layout)

/-- **`tableTermsSpec`'s doom**, keeping the decided property `P`. -/
def tableTermsB (P : List Ev → Bool) : List (Table × ℕ × List Form × E) → List Ev → List Ev → Bool
  | [] => noneB
  | (table, _, _, _) :: rest =>
    bindB (VerifierProgram.readScalars (table.width - 1 + 1)) (readNB P (table.width - 1 + 1))
      fun evaluations ↦
        tableTermsB (fun h ↦ decide (evaluations.length = table.width - 1 + 1) && P h) rest

/-- **`tableSumcheckSpec`'s doom.** -/
def tableSumcheckB (w : BusWit) (ξ : E) : List Ev → List Ev → Bool :=
  let s := busStmt I hI input w
  let bus := w.result layout
  let n := layout.tableLogHeights.foldl max 0
  bindB (sumcheck (dot (fpsOf ξ) bus.totals) (3 + 1) (List.replicate n none))
    (wireSumcheckB cl 3 (tableRelB I) (s, ξ) I.τmax (List.replicate n none) 0 #v[]
      (dot (fpsOf ξ) bus.totals)) fun r ↦
    bindB (tableTermsClaims (cpsOf ξ) (fpsOf ξ) r.1.reverse (rowsOf layout bus r.1.reverse) 0 0 [])
      (tableTermsB (sumcheckPostB cl (tableRelB I) (s, ξ) I.τmax #v[] r)
        (rowsOf layout bus r.1.reverse)) fun _ ↦ noneB

/-- **`tablePhaseSpec`'s doom.** -/
def tablePhaseB (w : BusWit) : List Ev → List Ev → Bool :=
  bindB VerifierProgram.sampleChallenge
    (sampleB fun ξ h ↦ hdoomB cl (tableRelB I 0)
      ((busStmt I hI input w, ξ), (#v[], dot (fpsOf ξ) (w.result layout).totals)) h) fun ξ ↦
  bindB (tableSumcheckClaims layout.tableLogHeights (w.result layout).forms (cpsOf ξ) (fpsOf ξ)
      (w.result layout).point (dot (fpsOf ξ) (w.result layout).totals))
    (tableSumcheckB I hI cl input layout w ξ) fun _ ↦ noneB

end Phase

/-- **`busTableSpec_leanIsa`'s doom**: the bus phase, then the table sumcheck at what it read. -/
def busTableB (prog : LeanIsaProgram) (s : Sizes) (fl : Option (KeccakRegion (shape prog s)))
    (cl : Word → List (∀ i, TheOracle (leanIsaWith prog s fl) i)) (input : PublicInput) :
    List Ev → List Ev → Bool :=
  busThenB4 (leanIsaWith prog s fl) (leanIsaWith_conditions prog s fl) cl input
    (verifierLayout prog s) fun w ↦
      if w.Shaped (leanIsaWith prog s fl) then
        tablePhaseB (leanIsaWith prog s fl) (leanIsaWith_conditions prog s fl) cl input
          (verifierLayout prog s) w
      else fun _ _ ↦ false

end
end Recursion.Doom

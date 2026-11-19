/-
  RecursionStatement.Count.Doom.Bus

  The doom of leanVM's bus phase and table sumcheck, counted.
-/

module

public import RecursionStatement.Count.Doom.Rules
public import RecursionStatement.Doom.Table

/-!
# The bus phase and the table sumcheck, counted

Each definition counts the doom of `RecursionStatement/Doom/Bus.lean` and
`RecursionStatement/Doom/Table.lean` of the same name, over counted candidates `cl`. The relations
(`memB`, `tableRelB`) are asked of each candidate, one oracle call each; the statements they are
asked at and the tests on the values read (lengths, equalities) are the specification's, one step
each.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.TableSumcheck
open LeanVM.Protocol.LeanIsa CompPoly Recursion.Doom
open Recursion.Counted (step priced tick)

@[expose] public section

/-! ## Reads -/

/-- **`readNB`, counted.** -/
def readNB (P : List Ev → Counted Bool) : ℕ → List Ev → List Ev → Counted Bool
  | 0 => Steps.noneB
  | n + 1 => Steps.bindB VerifierProgram.readScalar (Steps.readB fun _ h ↦ P h) fun _ ↦
      Steps.bindB (VerifierProgram.readScalars n) (readNB P n) fun _ ↦ Steps.noneB

/-! ## The wire's sumcheck -/

section Sumcheck

variable {I : M3Instance} (cl : Word → Counted (List (∀ i, TheOracle I i))) {X : Type} (d : ℕ)
  (rel : (j : ℕ) → SumcheckRound.Stmt X E j → (∀ i, TheOracle I i) → Bool)

/-- **`wireRoundPolyB`, counted.** -/
def wireRoundPolyB (j : ℕ) (s : SumcheckRound.Stmt X E j) :
    Option E → List Ev → List Ev → Counted Bool
  | none => Steps.bindB VerifierProgram.readScalar
      (Steps.readB fun _ h ↦ Steps.hdoomB cl (rel j) s h) fun _ ↦
        Steps.bindB (VerifierProgram.readScalars (d + 1 - 2))
          (Steps.readNB (Steps.hdoomB cl (rel j) s) (d + 1 - 2)) fun _ ↦ Steps.noneB
  | some _ => Steps.bindB (VerifierProgram.readScalars (d - 1 + 1))
      (Steps.readNB (Steps.hdoomB cl (rel j) s) (d - 1 + 1)) fun _ ↦ Steps.noneB

/-- **`roundChallengeB`, counted.** -/
def roundChallengeB (j : ℕ) (s : SumcheckRound.Stmt X E j) (msg : List E) :
    List Ev → List Ev → Counted Bool :=
  Steps.sampleB fun c h ↦
    Steps.hdoomB cl (rel (j + 1)) (s.1, (s.2.1.push c, polyEval msg c)) h

/-- **`sumcheckPostB`, counted.** -/
def sumcheckPostB (x : X) (m : ℕ) {j : ℕ} (cv : Vector E j) (r : List E × E) (h : List Ev) :
    Counted Bool :=
  Steps.andThen 1 (decide (j + r.1.length = m))
    (Steps.hdoomB cl (rel m) (x, (vecOf m (cv.toList ++ r.1), r.2)) h)

/-- **`wireSumcheckB`, counted.** -/
def wireSumcheckB (x : X) (m : ℕ) :
    List (Option E) → (j : ℕ) → Vector E j → E → List Ev → List Ev → Counted Bool
  | [], _, _, _ => Steps.noneB
  | eq :: eqs, j, cv, claim =>
    Steps.bindB (sumcheckRoundPoly (d + 1) claim eq)
      (Steps.wireRoundPolyB cl d rel j (x, (cv, claim)) eq) fun msg ↦
        Steps.bindB VerifierProgram.sampleChallenge
          (Steps.roundChallengeB cl rel j (x, (cv, claim)) msg) fun c ↦
            Steps.bindB (sumcheck (polyEval msg c) (d + 1) eqs)
              (wireSumcheckB x m eqs (j + 1) (cv.push c) (polyEval msg c)) fun _ ↦ Steps.noneB

end Sumcheck

/-! ## The GKR walk -/

section Gkr

variable {I : M3Instance} (cl : Word → Counted (List (∀ i, TheOracle I i))) {X : Type} {μ : ℕ}
  (leaves : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ)
  (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))

variable {ρ m : ℕ} (T : Gkr.RiderTrack μ riders ρ m) [∀ x o j v, Decidable (T.inv x o j v)]
  [∀ x o χ i u, Decidable (T.invU x o χ i u)] [∀ x o ζ, Decidable (T.out x o ζ)]

/-- **`interpB`, counted.** -/
def interpB (base : X × (Vector E m × (Fin 3 → CMlPolynomialEval E ρ))) :
    (n i : ℕ) → Vector E i → List Ev → List Ev → Counted Bool
  | 0, _, _ => Steps.noneB
  | n + 1, i, pre => Steps.bindB VerifierProgram.sampleChallenge
      (Steps.sampleB fun c h ↦
        Steps.hdoomB cl (memB (Gkr.childRelT 3 μ leaves riders ρ m T (i + 1))) (base, pre.push c)
          h) fun c ↦
      Steps.bindB (VerifierProgram.sampleChallenges n) (interpB base n (i + 1) (pre.push c))
        fun _ ↦ Steps.noneB

variable (data : X)

/-- **`stepB`, counted.** -/
def stepB (s : GkrState) : List Ev → List Ev → Counted Bool :=
  Steps.iteD 1 (s.point.length = m ∧ s.values.length = 3)
    (Steps.bindB VerifierProgram.sampleChallenge
      (Steps.sampleB fun c h ↦
        Steps.hdoomB cl (memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) 0))
          (Gkr.lambdaNext 3 m (layerStmtOf data m s) c) h) fun combiner ↦
    Steps.bindB (sumcheck (polyEval s.values combiner) (2 ^ ρ + 1) (s.point.map some))
      (Steps.wireSumcheckB cl (2 ^ ρ)
        (fun j ↦ memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) j))
        (layerStmtOf data m s, combiner) m
        (s.point.map some) 0 #v[] (polyEval s.values combiner)) fun r ↦
    let P0 := Steps.sumcheckPostB cl
      (fun j ↦ memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) j))
      (layerStmtOf data m s, combiner) m #v[] r
    Steps.bindB (VerifierProgram.readScalars (2 ^ ρ)) (Steps.readNB P0 (2 ^ ρ - 1 + 1))
      fun child0 ↦
    let P1 := fun h ↦ Steps.andThen 1 (decide (child0.length = 2 ^ ρ - 1 + 1))
      (P0 h)
    Steps.bindB (VerifierProgram.readScalars (2 ^ ρ)) (Steps.readNB P1 (2 ^ ρ - 1 + 1))
      fun child1 ↦
    let P2 := fun h ↦ Steps.andThen 1 (decide (child1.length = 2 ^ ρ - 1 + 1))
      (P1 h)
    Steps.bindB (VerifierProgram.readScalars (2 ^ ρ)) (Steps.readNB P2 (2 ^ ρ - 1 + 1))
      fun child2 ↦
    Steps.iteD 1
      (r.1.length = m ∧ child0.length = 2 ^ ρ ∧ child1.length = 2 ^ ρ ∧ child2.length = 2 ^ ρ)
      (let base : X × (Vector E m × (Fin 3 → CMlPolynomialEval E ρ)) :=
        (data, (vecOf m r.1, childrenOf ρ [child0, child1, child2]))
      Steps.bindB (VerifierProgram.require (r.2 = polyEval ([child0, child1, child2].map prodE)
          combiner))
        Steps.noneB fun _ ↦
      Steps.bindB (VerifierProgram.sampleChallenges ρ)
        (Steps.interpB cl leaves riders T base ρ 0 #v[]) fun _ ↦ Steps.noneB))

end Gkr

section Walk

variable {I : M3Instance} (cl : Word → Counted (List (∀ i, TheOracle I i))) {X : Type} {μ : ℕ}
  (leaves : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ)
  (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))
  (data : X)

/-- **`walkStepB`, counted.** -/
def walkStepB (n m : ℕ) (h : m + n = μ) (s : GkrState) : List Ev → List Ev → Counted Bool :=
  Steps.stepB cl leaves riders (trackOf riders n m h) data s

/-- **`gkrLayersB`, counted.** -/
def gkrLayersB : (n m : ℕ) → m + n = μ → GkrState → List Ev → List Ev → Counted Bool
  | 0, _, _, _ => Steps.noneB
  | 1, m, h, s => Steps.bindB (gkrStep (ρOf 1) s) (Steps.walkStepB cl leaves riders data 1 m h s)
      fun s' ↦ gkrLayersB 0 (m + 1) (by omega) s'
  | n + 2, m, h, s =>
    if n % 2 = 1 then
      Steps.bindB (gkrStep (ρOf (n + 2)) s) (Steps.walkStepB cl leaves riders data (n + 2) m h s)
        fun s' ↦ gkrLayersB (n + 1) (m + 1) (by omega) s'
    else
      Steps.bindB (gkrStep (ρOf (n + 2)) s) (Steps.walkStepB cl leaves riders data (n + 2) m h s)
        fun s' ↦ gkrLayersB n (m + 2) (by omega) s'

end Walk

/-! ## The phase -/

section Phase

variable (I : M3Instance) (hI : Bus.Conditions I) (cl : Word → Counted (List (∀ i, TheOracle I i)))
  (input : I.Stmt) (layout : Verifier.Layout)

/-- **`abB`, counted.** -/
def abB : List Ev → List Ev → Counted Bool :=
  Steps.noMoveB abProg fun ab h ↦
    Steps.hdoomB cl (memB (Bus.afterChallenge I)) (input, (toAlpha ab.1, ab.2)) h

/-- **`abB4`, counted.** -/
def abB4 : List Ev → List Ev → Counted Bool :=
  Steps.bindB abProg (Steps.abB I cl input) fun _ ↦ Steps.noneB

/-- **`gkrB`, counted.** -/
def gkrB (data : Bus.Data I) : List Ev → List Ev → Counted Bool :=
  Steps.bindB VerifierProgram.readScalar
    (Steps.readB fun _ h ↦ Steps.hdoomB cl (memB (Bus.afterChallenge I)) data h) fun shared ↦
  Steps.bindB VerifierProgram.readScalar
    (Steps.readB fun count h ↦ Steps.orC (step (decide (count = 0)))
      (Steps.hdoomB cl (memB (Gkr.relIn 3 I.μBus (Bus.leaves I) (Bus.riders I)))
        (data, ![shared, shared, count]) h)) fun count ↦
  Steps.iteE 1 (count = 0)
    (Steps.bindB (gkrLayers I.μBus ⟨[shared, shared, count], []⟩) (fun _ _ ↦ step true)
      fun _ ↦ Steps.noneB)
    (Steps.bindB (gkrLayers I.μBus ⟨[shared, shared, count], []⟩)
      (Steps.gkrLayersB cl (Bus.leaves I) (Bus.riders I) data I.μBus 0 (by simp)
        ⟨[shared, shared, count], []⟩) fun _ ↦ Steps.noneB)

/-- **`busAtB`, counted.** -/
def busAtB (w : BusWit) (h : List Ev) : Counted Bool :=
  Steps.andThen 1
    (decide (w.point.length = I.μBus) && decide (w.values.length = 3) &&
      decide (w.memory.length = 3))
    (Steps.hdoomB cl (memB (Seam.bus I)) (input, Bus.busOut hI (w.layer I input) (w.vals I)) h)

/-- **`busTailB4`, counted.** -/
def busTailB4 (dK : BusWit → List Ev → List Ev → Counted Bool) (alphas : List E) (beta : E) :
    E × List E × List E → List Ev → List Ev → Counted Bool
  | (countRoot, point, values) =>
    let P : List Ev → Counted Bool := fun h ↦
      Steps.andThen 1
        (decide (point.length = I.μBus) && decide (values.length = 3))
        (Steps.hdoomB cl (memB (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I)))
          (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) h)
    Steps.bindB (VerifierProgram.require (countRoot ≠ 0)) Steps.noneB fun _ ↦
    Steps.bindB (VerifierProgram.readScalars (2 + 1)) (Steps.readNB P (2 + 1)) fun memory ↦
    Steps.bindB VerifierProgram.readScalar
      (Steps.readB fun _ h ↦ Steps.andThen 1 (decide (memory.length = 3)) (P h))
      fun mf ↦
    Steps.bindB VerifierProgram.readScalar
      (Steps.readB fun bf h ↦
        Steps.busAtB I hI cl input ⟨alphas, beta, point, values, memory, mf, bf⟩ h)
      fun bf ↦
    dK ⟨alphas, beta, point, values, memory, mf, bf⟩

/-- **`busThenB4`, counted.** -/
def busThenB4 (dK : BusWit → List Ev → List Ev → Counted Bool) : List Ev → List Ev → Counted Bool :=
  Steps.bindB abProg (Steps.abB4 I cl input) fun ab ↦
    Steps.iteD 1 (ab.1.length = 4)
      (Steps.bindB (verifyGkrGrandProducts
          (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth)
        (Steps.gkrB I cl (input, (toAlpha ab.1, ab.2))) (Steps.busTailB4 I hI cl input dK ab.1 ab.2))

end Phase

/-! ## The table sumcheck -/

section Table

variable (I : M3Instance) (hI : Bus.Conditions I) (cl : Word → Counted (List (∀ i, TheOracle I i)))
  (input : I.Stmt) (layout : Verifier.Layout)

/-- **`tableTermsB`, counted**, keeping the counted property `P`. -/
def tableTermsB (P : List Ev → Counted Bool) :
    List (Table × ℕ × List Form × E) → List Ev → List Ev → Counted Bool
  | [] => Steps.noneB
  | (table, _, _, _) :: rest =>
    Steps.bindB (VerifierProgram.readScalars (table.width - 1 + 1))
      (Steps.readNB P (table.width - 1 + 1)) fun evaluations ↦
        tableTermsB (fun h ↦ Steps.andThen 1
          (decide (evaluations.length = table.width - 1 + 1)) (P h)) rest

/-- **`tableSumcheckB`, counted.** -/
def tableSumcheckB (w : BusWit) (ξ : E) : List Ev → List Ev → Counted Bool :=
  let s := busStmt I hI input w
  let bus := w.result layout
  let n := layout.tableLogHeights.foldl max 0
  Steps.bindB (sumcheck (dot (fpsOf ξ) bus.totals) (3 + 1) (List.replicate n none))
    (Steps.wireSumcheckB cl 3 (tableRelB I) (s, ξ) I.τmax (List.replicate n none) 0 #v[]
      (dot (fpsOf ξ) bus.totals)) fun r ↦
    Steps.bindB (tableTermsClaims (cpsOf ξ) (fpsOf ξ) r.1.reverse (rowsOf layout bus r.1.reverse) 0 0
        [])
      (Steps.tableTermsB (Steps.sumcheckPostB cl (tableRelB I) (s, ξ) I.τmax #v[] r)
        (rowsOf layout bus r.1.reverse)) fun _ ↦ Steps.noneB

/-- **`tablePhaseB`, counted.** -/
def tablePhaseB (w : BusWit) : List Ev → List Ev → Counted Bool :=
  Steps.bindB VerifierProgram.sampleChallenge
    (Steps.sampleB fun ξ h ↦ Steps.hdoomB cl (tableRelB I 0)
      ((busStmt I hI input w, ξ), (#v[], dot (fpsOf ξ) (w.result layout).totals)) h) fun ξ ↦
  Steps.bindB (tableSumcheckClaims layout.tableLogHeights (w.result layout).forms (cpsOf ξ)
      (fpsOf ξ) (w.result layout).point (dot (fpsOf ξ) (w.result layout).totals))
    (Steps.tableSumcheckB I hI cl input layout w ξ) fun _ ↦ Steps.noneB

end Table

/-- **`busTableB`, counted.** -/
def busTableB (prog : LeanIsaProgram) (s : Sizes) (fl : Option (KeccakRegion (shape prog s)))
    (cl : Word → Counted (List (∀ i, TheOracle (leanIsaWith prog s fl) i))) (input : PublicInput) :
    List Ev → List Ev → Counted Bool :=
  Steps.busThenB4 (leanIsaWith prog s fl) (leanIsaWith_conditions prog s fl) cl input
    (verifierLayout prog s) fun w ↦
      Steps.iteD 1 (w.Shaped (leanIsaWith prog s fl))
        (Steps.tablePhaseB (leanIsaWith prog s fl) (leanIsaWith_conditions prog s fl) cl input
          (verifierLayout prog s) w)

end
end Recursion.Steps

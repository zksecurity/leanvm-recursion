/-
  RecursionStatement.Doom.Bus

  The executable doom of leanVM's bus phase: the fingerprint challenges, the GKR walk with its
  sumchecks, and the boundary values.
-/

module

public import RecursionStatement.Doom.Segments

/-!
# The bus phase

Each definition computes the doom of the specification of the same name with `B` for `Spec`,
over the listed candidates `cl` of the stack's word (`hdoomB`):

* `readNB`: `readNSpec`, `readNSuccSpec`;
* `wireRoundPolyB`, `roundChallengeB`, `wireSumcheckB`: a sumcheck round's polynomial and
  challenge, and the wire's sumcheck;
* `interpB`, `stepB`, `gkrLayersB`: the combination challenges, a layer step, the GKR walk;
* `abB`, `abB4`, `gkrB`, `busAtB`, `busTailB4`, `busThenB4`: the fingerprint challenges, the grand
  product, the boundary values, the tail, and the bus phase followed by a continuation of decided
  doom, at the leanISA instance with the relations at segment functions `σ`
  (`RecursionStatement/Doom/Segments`).
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa CompPoly

@[expose] public section

/-! ## Reads -/

/-- **`readNSpec`'s doom** (and `readNSuccSpec`'s, at `n + 1`). -/
def readNB (P : List Ev → Bool) : ℕ → List Ev → List Ev → Bool
  | 0 => noneB
  | n + 1 => bindB VerifierProgram.readScalar (readB fun _ h ↦ P h) fun _ ↦
      bindB (VerifierProgram.readScalars n) (readNB P n) fun _ ↦ noneB

/-! ## The wire's sumcheck -/

section Sumcheck

variable {I : M3Instance} (cl : Word → List (∀ i, TheOracle I i)) {X : Type} (d : ℕ)
  (rel : (j : ℕ) → SumcheckRound.Stmt X E j → (∀ i, TheOracle I i) → Bool)

/-- **`wireRoundPolySpec`'s doom.** -/
def wireRoundPolyB (j : ℕ) (s : SumcheckRound.Stmt X E j) :
    Option E → List Ev → List Ev → Bool
  | none => bindB VerifierProgram.readScalar
      (readB fun _ h ↦ hdoomB cl (rel j) s h) fun _ ↦
        bindB (VerifierProgram.readScalars (d + 1 - 2))
          (readNB (hdoomB cl (rel j) s) (d + 1 - 2)) fun _ ↦ noneB
  | some _ => bindB (VerifierProgram.readScalars (d - 1 + 1))
      (readNB (hdoomB cl (rel j) s) (d - 1 + 1)) fun _ ↦ noneB

/-- **`roundChallengeSpec`'s doom.** -/
def roundChallengeB (j : ℕ) (s : SumcheckRound.Stmt X E j) (msg : List E) :
    List Ev → List Ev → Bool :=
  sampleB fun c h ↦
    hdoomB cl (rel (j + 1)) (s.1, (s.2.1.push c, polyEval msg c)) h

/-- `SumcheckPost`, computed. -/
def sumcheckPostB (x : X) (m : ℕ) {j : ℕ} (cv : Vector E j) (r : List E × E) (h : List Ev) : Bool :=
  decide (j + r.1.length = m) &&
    hdoomB cl (rel m) (x, (vecOf m (cv.toList ++ r.1), r.2)) h

/-- **`wireSumcheckSpec`'s doom.** -/
def wireSumcheckB (x : X) (m : ℕ) :
    List (Option E) → (j : ℕ) → Vector E j → E → List Ev → List Ev → Bool
  | [], _, _, _ => noneB
  | eq :: eqs, j, cv, claim =>
    bindB (sumcheckRoundPoly (d + 1) claim eq) (wireRoundPolyB cl d rel j (x, (cv, claim)) eq)
      fun msg ↦ bindB VerifierProgram.sampleChallenge
        (roundChallengeB cl rel j (x, (cv, claim)) msg) fun c ↦
          bindB (sumcheck (polyEval msg c) (d + 1) eqs)
            (wireSumcheckB x m eqs (j + 1) (cv.push c) (polyEval msg c)) fun _ ↦ noneB

end Sumcheck

/-! ## The GKR walk -/

section Gkr

variable {I : M3Instance} (cl : Word → List (∀ i, TheOracle I i)) {X : Type} {μ : ℕ}
  (leaves : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ)
  (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))

section Track

variable {ρ m : ℕ} (T : Gkr.RiderTrack μ riders ρ m)

instance instDecidableMemChildRelT [∀ x o χ i u, Decidable (T.invU x o χ i u)] (i : ℕ) :
    DecidablePred (· ∈ Gkr.childRelT 3 μ leaves riders ρ m T i) := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

instance instDecidableMemStepOutT [∀ x o ζ, Decidable (T.out x o ζ)] :
    DecidablePred (· ∈ Gkr.stepOutT 3 μ leaves riders ρ m T) := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

instance instDecidableFamilyTInv [∀ x o j v, Decidable (T.inv x o j v)] (ctx) (j : ℕ) (v : Vector E j) :
    Decidable ((Gkr.familyT 3 μ leaves riders ρ m T).inv ctx j v) :=
  inferInstanceAs (Decidable (T.inv _ _ j v))

end Track

instance instDecidableRidersZeroOn (x : X) (o : ∀ i, TheOracle I i) (σ : Partial E) :
    Decidable (Gkr.RidersZeroOn μ riders x o σ) :=
  List.decidableBAll _ _

section Tracks

variable (n m : ℕ) (h : m + n = μ)

instance instDecidableTrackInv (x o j v) : Decidable ((trackOf riders n m h).inv x o j v) := by
  unfold trackOf
  split
  · exact inferInstanceAs (Decidable (Gkr.RidersZeroOn μ riders x o _))
  · exact inferInstanceAs (Decidable (Gkr.RidersZero μ riders x o))

instance instDecidableTrackInvU (x o χ i u) : Decidable ((trackOf riders n m h).invU x o χ i u) := by
  unfold trackOf
  split
  · exact inferInstanceAs (Decidable (Gkr.RidersZeroOn μ riders x o _))
  · exact inferInstanceAs (Decidable (Gkr.RidersZero μ riders x o))

instance instDecidableTrackOut (x o ζ) : Decidable ((trackOf riders n m h).out x o ζ) := by
  unfold trackOf
  split
  · exact List.decidableBAll _ _
  · exact inferInstanceAs (Decidable (Gkr.RidersZero μ riders x o))

end Tracks

variable {ρ m : ℕ} (T : Gkr.RiderTrack μ riders ρ m) [∀ x o j v, Decidable (T.inv x o j v)]
  [∀ x o χ i u, Decidable (T.invU x o χ i u)] [∀ x o ζ, Decidable (T.out x o ζ)]

/-- **`interpSpec`'s doom.** -/
def interpB (base : X × (Vector E m × (Fin 3 → CMlPolynomialEval E ρ))) :
    (n i : ℕ) → Vector E i → List Ev → List Ev → Bool
  | 0, _, _ => noneB
  | n + 1, i, pre => bindB VerifierProgram.sampleChallenge
      (sampleB fun c h ↦
        hdoomB cl (memB (Gkr.childRelT 3 μ leaves riders ρ m T (i + 1))) (base, pre.push c) h) fun c ↦
      bindB (VerifierProgram.sampleChallenges n) (interpB base n (i + 1) (pre.push c)) fun _ ↦
        noneB

variable (data : X)

/-- **`stepSpec`'s doom.** -/
def stepB (s : GkrState) : List Ev → List Ev → Bool :=
  if s.point.length = m ∧ s.values.length = 3 then
    bindB VerifierProgram.sampleChallenge
      (sampleB fun c h ↦
        hdoomB cl (memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) 0))
          (Gkr.lambdaNext 3 m (layerStmtOf data m s) c) h) fun combiner ↦
    bindB (sumcheck (polyEval s.values combiner) (2 ^ ρ + 1) (s.point.map some))
      (wireSumcheckB cl (2 ^ ρ) (fun j ↦ memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) j))
        (layerStmtOf data m s, combiner) m
        (s.point.map some) 0 #v[] (polyEval s.values combiner)) fun r ↦
    let P0 := sumcheckPostB cl (fun j ↦ memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) j))
      (layerStmtOf data m s, combiner) m #v[] r
    bindB (VerifierProgram.readScalars (2 ^ ρ)) (readNB P0 (2 ^ ρ - 1 + 1)) fun child0 ↦
    let P1 := fun h ↦ decide (child0.length = 2 ^ ρ - 1 + 1) && P0 h
    bindB (VerifierProgram.readScalars (2 ^ ρ)) (readNB P1 (2 ^ ρ - 1 + 1)) fun child1 ↦
    let P2 := fun h ↦ decide (child1.length = 2 ^ ρ - 1 + 1) && P1 h
    bindB (VerifierProgram.readScalars (2 ^ ρ)) (readNB P2 (2 ^ ρ - 1 + 1)) fun child2 ↦
    if r.1.length = m ∧ child0.length = 2 ^ ρ ∧ child1.length = 2 ^ ρ ∧ child2.length = 2 ^ ρ then
      let base : X × (Vector E m × (Fin 3 → CMlPolynomialEval E ρ)) :=
        (data, (vecOf m r.1, childrenOf ρ [child0, child1, child2]))
      bindB (VerifierProgram.require (r.2 = polyEval ([child0, child1, child2].map prodE) combiner))
        noneB fun _ ↦
      bindB (VerifierProgram.sampleChallenges ρ) (interpB cl leaves riders T base ρ 0 #v[]) fun _ ↦
        noneB
    else fun _ _ ↦ false
  else fun _ _ ↦ false

end Gkr

section Walk

variable {I : M3Instance} (cl : Word → List (∀ i, TheOracle I i)) {X : Type} {μ : ℕ}
  (leaves : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ)
  (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))
  (data : X)

/-- **`walkStepSpec`'s doom.** -/
def walkStepB (n m : ℕ) (h : m + n = μ) (s : GkrState) : List Ev → List Ev → Bool :=
  stepB cl leaves riders (trackOf riders n m h) data s

/-- **`gkrLayersSpec`'s doom.** -/
def gkrLayersB : (n m : ℕ) → m + n = μ → GkrState → List Ev → List Ev → Bool
  | 0, _, _, _ => noneB
  | 1, m, h, s => bindB (gkrStep (ρOf 1) s) (walkStepB cl leaves riders data 1 m h s) fun s' ↦
      gkrLayersB 0 (m + 1) (by omega) s'
  | n + 2, m, h, s =>
    if n % 2 = 1 then
      bindB (gkrStep (ρOf (n + 2)) s) (walkStepB cl leaves riders data (n + 2) m h s) fun s' ↦
        gkrLayersB (n + 1) (m + 1) (by omega) s'
    else
      bindB (gkrStep (ρOf (n + 2)) s) (walkStepB cl leaves riders data (n + 2) m h s) fun s' ↦
        gkrLayersB n (m + 2) (by omega) s'

end Walk

/-! ## The phase -/

section Phase

variable (σ : Segments) (prog : LeanIsaProgram) (s : Sizes)
  (cl : Word → List (∀ i, TheOracle (Seg.inst prog s) i)) (input : PublicInput)

/-- **`abSpec`'s doom** at `σ`: the doom after the challenges at the return. -/
def abB : List Ev → List Ev → Bool :=
  noMoveB abProg fun ab h ↦
    hdoomB cl (memB (Seg.afterChallenge σ prog s)) (input, (toAlpha ab.1, ab.2)) h

/-- **`abSpec4`'s doom** at `σ`. -/
def abB4 : List Ev → List Ev → Bool :=
  bindB abProg (abB σ prog s cl input) fun _ ↦ noneB

/-- **`gkrSpec`'s doom** at `σ`. -/
def gkrB (data : Bus.Data (Seg.inst prog s)) : List Ev → List Ev → Bool :=
  bindB VerifierProgram.readScalar
    (readB fun _ h ↦ hdoomB cl (memB (Seg.afterChallenge σ prog s)) data h) fun shared ↦
  bindB VerifierProgram.readScalar
    (readB fun count h ↦ decide (count = 0) ||
      hdoomB cl (memB (Gkr.relIn 3 (Seg.inst prog s).μBus (Seg.leaves σ prog s)
        (Seg.riders σ prog s))) (data, ![shared, shared, count]) h) fun count ↦
  if count = 0 then
    bindB (gkrLayers (Seg.inst prog s).μBus ⟨[shared, shared, count], []⟩) (fun _ _ ↦ true)
      fun _ ↦ noneB
  else
    bindB (gkrLayers (Seg.inst prog s).μBus ⟨[shared, shared, count], []⟩)
      (gkrLayersB cl (Seg.leaves σ prog s) (Seg.riders σ prog s) data (Seg.inst prog s).μBus 0
        (by simp) ⟨[shared, shared, count], []⟩) fun _ ↦ noneB

/-- `BusAt` at `σ`, computed. -/
def busAtB (w : BusWit) (h : List Ev) : Bool :=
  decide (w.point.length = (Seg.inst prog s).μBus) && decide (w.values.length = 3) &&
    decide (w.memory.length = 3) &&
    hdoomB cl (memB (Seg.busSeam σ prog s))
      (input, Bus.busOut (leanIsaWith_conditions prog s (some (keccakRegion prog s)))
        (w.layer (Seg.inst prog s) input) (w.vals (Seg.inst prog s))) h

/-- **`busTailSpec4`'s doom** at `σ`, for a continuation of doom `dK`. -/
def busTailB4 (dK : BusWit → List Ev → List Ev → Bool) (alphas : List E) (beta : E) :
    E × List E × List E → List Ev → List Ev → Bool
  | (countRoot, point, values) =>
    let P : List Ev → Bool := fun h ↦ decide (point.length = (Seg.inst prog s).μBus) &&
      decide (values.length = 3) &&
      hdoomB cl (memB (Gkr.relOut 3 (Seg.inst prog s).μBus (Seg.leaves σ prog s)
          (Seg.riders σ prog s)))
        (layerStmtOf (input, (toAlpha alphas, beta)) (Seg.inst prog s).μBus ⟨values, point⟩) h
    bindB (VerifierProgram.require (countRoot ≠ 0)) noneB fun _ ↦
    bindB (VerifierProgram.readScalars (2 + 1)) (readNB P (2 + 1)) fun memory ↦
    bindB VerifierProgram.readScalar
      (readB fun _ h ↦ decide (memory.length = 3) && P h) fun mf ↦
    bindB VerifierProgram.readScalar
      (readB fun bf h ↦ busAtB σ prog s cl input ⟨alphas, beta, point, values, memory, mf, bf⟩ h)
      fun bf ↦
    dK ⟨alphas, beta, point, values, memory, mf, bf⟩

/-- **`busThenSpec4`'s doom** at `σ`, for a continuation of doom `dK`. -/
def busThenB4 (layout : Verifier.Layout) (dK : BusWit → List Ev → List Ev → Bool) :
    List Ev → List Ev → Bool :=
  bindB abProg (abB4 σ prog s cl input) fun ab ↦
    if ab.1.length = 4 then
      bindB (verifyGkrGrandProducts
          (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth)
        (gkrB σ prog s cl (input, (toAlpha ab.1, ab.2))) (busTailB4 σ prog s cl input dK ab.1 ab.2)
    else fun _ _ ↦ false

end Phase

end
end Recursion.Doom

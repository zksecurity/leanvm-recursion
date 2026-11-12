/-
  RecursionStatement.Doom.Bus

  The executable doom of leanVM's bus phase: the fingerprint challenges, the GKR walk with its
  sumchecks, and the boundary values.
-/

module

public import RecursionStatement.Doom.Relations

/-!
# The bus phase

Each definition computes the doom of the specification of the same name with `B` for `Spec`,
over the listed candidates `cl` of the stack's word (`hdoomB`):

* `readNB`: `readNSpec`, `readNSuccSpec`;
* `wireRoundPolyB`, `roundChallengeB`, `wireSumcheckB`: a sumcheck round's polynomial and
  challenge, and the wire's sumcheck;
* `interpB`, `stepB`, `gkrLayersB`: the combination challenges, a layer step, the GKR walk;
* `abB`, `abB4`, `gkrB`, `busTailB4`, `busThenB4`: the fingerprint challenges, the grand product,
  the tail, and the bus phase followed by a continuation of decided doom.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front CompPoly

@[expose] public section

/-- The doom of `Spec.require c` with postcondition `post`: `post` where `c` holds. -/
def requireB (c : Prop) [Decidable c] (post : List Ev → Bool) (h₀ _ : List Ev) : Bool :=
  if c then post h₀ else true

/-! ## Reads -/

/-- **`readNSpec`'s doom** (and `readNSuccSpec`'s, at `n + 1`). -/
def readNB (P : List Ev → Bool) : ℕ → List Ev → List Ev → Bool
  | 0 => fun h₀ _ ↦ P h₀
  | n + 1 => bindB VerifierProgram.readScalar (readB P fun _ h ↦ P h) fun x ↦
      bindB (VerifierProgram.readScalars n) (readNB P n) fun xs h₀ _ ↦
        decide ((x :: xs).length = n + 1) && P h₀

/-! ## The wire's sumcheck -/

section Sumcheck

variable {I : M3Instance} (cl : Word → List (∀ i, TheOracle I i)) {X : Type} {d : ℕ}
  (Φ : SumcheckRound.Family E X (TheOracle I) Unit d) [∀ ctx j c, Decidable (Φ.inv ctx j c)]

/-- `RoundPolyPost`, computed. -/
def roundPolyPostB (j : ℕ) (s : SumcheckRound.Stmt X E j) (eq : Option E) (msg : List E)
    (h : List Ev) : Bool :=
  decide (msg.length = d + 1) &&
    decide (SumcheckRound.weightedSum d (wireDomain eq) (toMessage d msg) = s.2.2) &&
    hdoomB cl (SumcheckRound.relMid Φ j) (s, toMessage d msg) h

/-- **`wireRoundPolySpec`'s doom.** -/
def wireRoundPolyB (j : ℕ) (s : SumcheckRound.Stmt X E j) :
    Option E → List Ev → List Ev → Bool
  | none => bindB VerifierProgram.readScalar
      (readB (hdoomB cl (SumcheckRound.rel Φ j) s) fun _ h ↦ hdoomB cl (SumcheckRound.rel Φ j) s h)
      fun c ↦ bindB (VerifierProgram.readScalars (d + 1 - 2))
        (readNB (hdoomB cl (SumcheckRound.rel Φ j) s) (d + 1 - 2)) fun tail h₀ _ ↦
          roundPolyPostB cl Φ j s none (c :: (s.2.2 + sumE tail) :: tail) h₀
  | some r => bindB (VerifierProgram.readScalars (d - 1 + 1))
      (readNB (hdoomB cl (SumcheckRound.rel Φ j) s) (d - 1 + 1)) fun tail h₀ _ ↦
        roundPolyPostB cl Φ j s (some r) ((s.2.2 + r * sumE tail) :: tail) h₀

/-- **`roundChallengeSpec`'s doom.** -/
def roundChallengeB (j : ℕ) (s : SumcheckRound.Stmt X E j) (eq : Option E) (msg : List E) :
    List Ev → List Ev → Bool :=
  sampleB (roundPolyPostB cl Φ j s eq msg) fun c h ↦
    hdoomB cl (SumcheckRound.rel Φ (j + 1)) (s.1, (s.2.1.push c, polyEval msg c)) h

/-- `SumcheckPost`, computed. -/
def sumcheckPostB (x : X) (m : ℕ) {j : ℕ} (cv : Vector E j) (r : List E × E) (h : List Ev) : Bool :=
  decide (j + r.1.length = m) &&
    hdoomB cl (SumcheckRound.rel Φ m) (x, (vecOf m (cv.toList ++ r.1), r.2)) h

/-- **`wireSumcheckSpec`'s doom.** -/
def wireSumcheckB (x : X) (m : ℕ) :
    List (Option E) → (j : ℕ) → Vector E j → E → List Ev → List Ev → Bool
  | [], _, cv, claim => fun h₀ _ ↦ sumcheckPostB cl Φ x m cv ([], claim) h₀
  | eq :: eqs, j, cv, claim =>
    bindB (sumcheckRoundPoly (d + 1) claim eq) (wireRoundPolyB cl Φ j (x, (cv, claim)) eq)
      fun msg ↦ bindB VerifierProgram.sampleChallenge
        (roundChallengeB cl Φ j (x, (cv, claim)) eq msg) fun c ↦
          bindB (sumcheck (polyEval msg c) (d + 1) eqs)
            (wireSumcheckB x m eqs (j + 1) (cv.push c) (polyEval msg c)) fun r h₀ _ ↦
              sumcheckPostB cl Φ x m cv (c :: r.1, r.2) h₀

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
  | 0, i, pre => fun h₀ _ ↦ decide (([] : List E).length = 0) &&
      hdoomB cl (Gkr.childRelT 3 μ leaves riders ρ m T (i + 0))
        (base, vecOf (i + 0) (pre.toList ++ [])) h₀
  | n + 1, i, pre => bindB VerifierProgram.sampleChallenge
      (sampleB (hdoomB cl (Gkr.childRelT 3 μ leaves riders ρ m T i) (base, pre)) fun c h ↦
        hdoomB cl (Gkr.childRelT 3 μ leaves riders ρ m T (i + 1)) (base, pre.push c) h) fun c ↦
      bindB (VerifierProgram.sampleChallenges n) (interpB base n (i + 1) (pre.push c)) fun ys h₀ _ ↦
        decide ((c :: ys).length = n + 1) &&
          hdoomB cl (Gkr.childRelT 3 μ leaves riders ρ m T (i + (n + 1)))
            (base, vecOf (i + (n + 1)) (pre.toList ++ c :: ys)) h₀

variable (data : X)

/-- `StepPre`, computed. -/
def stepPreB (s : GkrState) (h : List Ev) : Bool :=
  decide (s.point.length = m) && decide (s.values.length = 3) &&
    hdoomB cl (Gkr.layerRel 3 μ leaves riders m) (layerStmtOf data m s) h

/-- `StepPost`, computed. -/
def stepPostB (s : GkrState) (h : List Ev) : Bool :=
  decide (s.point.length = m + ρ) && decide (s.values.length = 3) &&
    hdoomB cl (Gkr.stepOutT 3 μ leaves riders ρ m T) (layerStmtOf data (m + ρ) s) h

/-- **`stepSpec`'s doom.** -/
def stepB (s : GkrState) : List Ev → List Ev → Bool :=
  if s.point.length = m ∧ s.values.length = 3 then
    bindB VerifierProgram.sampleChallenge
      (sampleB (stepPreB cl leaves riders data (m := m) s) fun c h ↦
        hdoomB cl (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) 0)
          (Gkr.lambdaNext 3 m (layerStmtOf data m s) c) h) fun combiner ↦
    bindB (sumcheck (polyEval s.values combiner) (2 ^ ρ + 1) (s.point.map some))
      (wireSumcheckB cl (Gkr.familyT 3 μ leaves riders ρ m T) (layerStmtOf data m s, combiner) m
        (s.point.map some) 0 #v[] (polyEval s.values combiner)) fun r ↦
    let P0 := sumcheckPostB cl (Gkr.familyT 3 μ leaves riders ρ m T)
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
        (requireB (r.2 = polyEval ([child0, child1, child2].map prodE) combiner) fun h ↦
          hdoomB cl (Gkr.childRelT 3 μ leaves riders ρ m T 0) (base, #v[]) h) fun _ ↦
      bindB (VerifierProgram.sampleChallenges ρ) (interpB cl leaves riders T base ρ 0 #v[]) fun y ↦
        if y.length = ρ then fun h₀ _ ↦
          stepPostB cl leaves riders T data ⟨[child0, child1, child2].map (multilinearEval · y), y ++ r.1⟩ h₀
        else fun _ _ ↦ false
    else fun _ _ ↦ false
  else fun _ _ ↦ false

end Gkr

section Walk

variable {I : M3Instance} (cl : Word → List (∀ i, TheOracle I i)) {X : Type} {μ : ℕ}
  (leaves : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ)
  (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))
  (data : X)

/-- `LayersPre`, computed. -/
def layersPreB (n m : ℕ) (s : GkrState) (hist : List Ev) : Bool :=
  if n = 0 then
    decide (s.point.length = μ) && decide (s.values.length = 3) &&
      hdoomB cl (Gkr.relOut 3 μ leaves riders) (layerStmtOf data μ s) hist
  else stepPreB cl leaves riders data (m := m) s hist

/-- **`walkStepSpec`'s doom.** -/
def walkStepB (n m : ℕ) (h : m + n = μ) (s : GkrState) : List Ev → List Ev → Bool :=
  stepB cl leaves riders (trackOf riders n m h) data s

/-- **`gkrLayersSpec`'s doom.** -/
def gkrLayersB : (n m : ℕ) → m + n = μ → GkrState → List Ev → List Ev → Bool
  | 0, _, _, s => fun h₀ _ ↦ layersPreB cl leaves riders data 0 μ s h₀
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

variable (I : M3Instance) (hI : Bus.Conditions I) (cl : Word → List (∀ i, TheOracle I i))
  (input : I.Stmt) (layout : Verifier.Layout)

/-- **`abSpec`'s doom**: the doom after the challenges at the return. -/
def abB : List Ev → List Ev → Bool :=
  noMoveB abProg fun ab h ↦ hdoomB cl (Bus.afterChallenge I) (input, (toAlpha ab.1, ab.2)) h

/-- **`abSpec4`'s doom.** -/
def abB4 : List Ev → List Ev → Bool :=
  bindB abProg (abB I cl input) fun ab ↦
    if ab.1.length = 4 then fun h₀ _ ↦ decide (ab.1.length = 4) &&
      hdoomB cl (Bus.afterChallenge I) (input, (toAlpha ab.1, ab.2)) h₀
    else fun _ _ ↦ true

/-- `GkrPost`, computed. -/
def gkrPostB (data : Bus.Data I) (r : E × List E × List E) (h : List Ev) : Bool :=
  decide (r.1 = 0) || (decide (r.2.1.length = I.μBus) && decide (r.2.2.length = 3) &&
    hdoomB cl (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I))
      (layerStmtOf data I.μBus ⟨r.2.2, r.2.1⟩) h)

/-- **`gkrSpec`'s doom.** -/
def gkrB (data : Bus.Data I) : List Ev → List Ev → Bool :=
  bindB VerifierProgram.readScalar
    (readB (hdoomB cl (Bus.afterChallenge I) data) fun _ h ↦
      hdoomB cl (Bus.afterChallenge I) data h) fun shared ↦
  bindB VerifierProgram.readScalar
    (readB (hdoomB cl (Bus.afterChallenge I) data) fun count h ↦ decide (count = 0) ||
      hdoomB cl (Gkr.relIn 3 I.μBus (Bus.leaves I) (Bus.riders I)) (data, ![shared, shared, count])
        h) fun count ↦
  if count = 0 then
    bindB (gkrLayers I.μBus ⟨[shared, shared, count], []⟩) (fun _ _ ↦ true) fun s h₀ _ ↦
      gkrPostB I cl data (count, s.point, s.values) h₀
  else
    bindB (gkrLayers I.μBus ⟨[shared, shared, count], []⟩)
      (gkrLayersB cl (Bus.leaves I) (Bus.riders I) data I.μBus 0 (by simp)
        ⟨[shared, shared, count], []⟩) fun s h₀ _ ↦
      gkrPostB I cl data (count, s.point, s.values) h₀

/-- `BusAt`, computed. -/
def busAtB (w : BusWit) (h : List Ev) : Bool :=
  decide (w.point.length = I.μBus) && decide (w.values.length = 3) &&
    decide (w.memory.length = 3) &&
    hdoomB cl (Seam.bus I) (input, Bus.busOut hI (w.layer I input) (w.vals I)) h

/-- **`busTailSpec4`'s doom**, for a continuation of doom `dK`. -/
def busTailB4 (dK : BusWit → List Ev → List Ev → Bool) (alphas : List E) (beta : E) :
    E × List E × List E → List Ev → List Ev → Bool
  | (countRoot, point, values) =>
    let P : List Ev → Bool := fun h ↦ decide (point.length = I.μBus) && decide (values.length = 3) &&
      hdoomB cl (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I))
        (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) h
    bindB (VerifierProgram.require (countRoot ≠ 0)) (requireB (countRoot ≠ 0) P) fun _ ↦
    bindB (VerifierProgram.readScalars (2 + 1)) (readNB P (2 + 1)) fun memory ↦
    bindB VerifierProgram.readScalar
      (readB (fun h ↦ decide (memory.length = 2 + 1) && P h) fun _ h ↦
        decide (memory.length = 3) && P h) fun mf ↦
    bindB VerifierProgram.readScalar
      (readB (fun h ↦ decide (memory.length = 3) && P h) fun bf h ↦
        busAtB I hI cl input ⟨alphas, beta, point, values, memory, mf, bf⟩ h) fun bf ↦
    dK ⟨alphas, beta, point, values, memory, mf, bf⟩

/-- **`busThenSpec4`'s doom**, for a continuation of doom `dK`. -/
def busThenB4 (dK : BusWit → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  bindB abProg (abB4 I cl input) fun ab ↦
    if ab.1.length = 4 then
      bindB (verifyGkrGrandProducts
          (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth)
        (gkrB I cl (input, (toAlpha ab.1, ab.2))) (busTailB4 I hI cl input dK ab.1 ab.2)
    else fun _ _ ↦ false

end Phase

end
end Recursion.Doom

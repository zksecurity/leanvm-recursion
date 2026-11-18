/-
  RecursionStatement.Count.Doom.Whir

  The doom of leanVM's WHIR opening and of the stacked opening, counted.
-/

module

public import RecursionStatement.Count.Doom.Keccak
public import RecursionStatement.Doom.Whir

/-!
# The WHIR opening, counted

Each definition counts the function of `RecursionStatement/Doom/WhirList.lean`,
`RecursionStatement/Doom/WhirInv.lean` and `RecursionStatement/Doom/Whir.lean` of the same name.
The interleaved decoding at a level (`Extraction.pruneUpTo` on the oracle's lanes) is an oracle;
its survivors are read back a step each. The closeness test (`closeB`) intersects two list-backed
finite sets, a step per pair of their elements, and counts the intersection. The level's
specification (the agreement set of two oracles, the claim sums `claimSum`, the encodings `enc`,
the running weights `runW`, the listed columns `listedO`, the out-of-domain values `oodVal`, the
equality of two decoded messages, the sums of `GlueFinC` and the stack claims `StackClaim.Holds`)
is asked as oracles, one step each. A commitment invariant reads the history's commitments, a
step per event.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open Recursion.Doom VerifierProgram
open Recursion.Counted (step priced tick)

@[expose] public section

/-! ## The lists -/

/-- **`decodeMsgs`, counted**: the pruning an oracle, the survivors read back. -/
def decodeMsgs (κ R A m : ℕ) (O : (Fin m → Bool) → ℕ → E) :
    Counted (List ((Fin m → Bool) → (Fin κ → Bool) → E)) := do
  let ss ← step (Extraction.pruneUpTo κ R A (limbWord m O) (3 * 2 ^ m))
  priced (ss.length + 1) (ss.map fun s ↦ msgOfLanes m κ s.1)

/-- **`closeB`, counted**: the agreement set an oracle, its intersection with `Λ`, and its card. -/
def closeB {n m : ℕ} (thr : ℕ) (Λ : Finset (Fin n)) (O U : (Fin m → Bool) → Fin n → E) :
    Counted Bool := do
  let A ← step (agreeSet O U)
  priced (Λ.card * A.card + Λ.card + 2) (decide (thr ≤ (Λ ∩ A).card))

/-- **`violB`, counted.** -/
def violB (κ R thr : ℕ) {m : ℕ} (Λ : Finset (Fin (2 ^ (κ + R))))
    (O : (Fin m → Bool) → Fin (2 ^ (κ + R)) → E) (Φ : List E → E) (σ : E) : Counted Bool := do
  let gs ← Steps.decodeMsgs κ R thr m (natOracle O)
  Counted.all gs fun g ↦ Steps.orC (Steps.notC (Steps.closeB thr Λ O (fun u ↦ enc κ R (g u))))
    (step (decide (claimSum Φ g ≠ σ)))

/-- **`violC`, counted.** -/
def violC (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) {m : ℕ}
    (O : (Fin m → Bool) → ℕ → E) (Φ : List E → E) (σ : E) : Counted Bool := do
  tick 1
  Steps.violB c.κ c.R (certThr c) Λ (fun u (x : Fin (2 ^ (c.κ + c.R))) ↦ O u x) Φ σ

/-- **`oodSepC`, counted**: per pair of decoded messages, both closeness tests and the values. -/
def oodSepC (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) {m : ℕ}
    (Q : (Fin m → Bool) → ℕ → E) (z : List E) : Counted Bool := do
  tick 1
  let Q' := fun u (x : Fin (2 ^ (c.κ + c.R))) ↦ Q u x
  let L ← Steps.decodeMsgs c.κ c.R (certThr c) m (natOracle Q')
  Counted.all L fun g ↦ Counted.all L fun g' ↦
    Steps.orC (Steps.orC (Steps.orC
        (Steps.notC (Steps.closeB (certThr c) Λ Q' (fun u ↦ enc c.κ c.R (g u))))
        (Steps.notC (Steps.closeB (certThr c) Λ Q' (fun u ↦ enc c.κ c.R (g' u)))))
      (step (decide (g = g')))) (step (decide (oodVal z g ≠ oodVal z g')))

/-! ## The invariants -/

/-- A counted commitment invariant. -/
abbrev CInvB : Type := List (ℕ × ℕ × Word) → Counted Bool

/-- **`quadOKB`, counted.** -/
def quadOKB (quad : List E) (σ : E) : Counted Bool := step (Doom.quadOKB quad σ)

/-- **`shapeOKB`, counted**: the commitments' count and the `i`-th. -/
def shapeOKB (i ht wd : ℕ) (cs : List (ℕ × ℕ × Word)) : Counted Bool :=
  step (Doom.shapeOKB i ht wd cs)

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (c c' : Params.Cert) (ℓ ℓ' pre : ℕ)

/-- **`foldInvB`, counted.** -/
def foldInvB (s : WhirStateT) (lf : List E) (cs : List (ℕ × ℕ × Word)) : Counted Bool :=
  Steps.andC (Steps.andThen 1
      (decide (s.folds.length = pre + lf.length) && decide (lf.length ≤ ℓ) &&
        decide (c.κ + pre + ℓ = μ)) (Steps.quadOKB s.quad s.target)) (do
    let Λ ← step (listedO i cs (2 ^ (c.κ + c.R)))
    Steps.violC c Λ (Whir.Sound.rowsOf (ℓ - lf.length) (foldsN lf (laneOI i cs))) (runW w ℓ₀ s)
      s.target)

/-- **`foldMidB`, counted.** -/
def foldMidB (s : WhirStateT) (lf : List E) (ch : E) (cs : List (ℕ × ℕ × Word)) : Counted Bool :=
  Steps.andThen 1
    (decide (s.folds.length = pre + lf.length) && decide (lf.length < ℓ) &&
      decide (c.κ + pre + ℓ = μ)) (do
    let Λ ← step (listedO i cs (2 ^ (c.κ + c.R)))
    Steps.violC c Λ (Whir.Sound.rowsOf (ℓ - (lf.length + 1)) (foldsN (lf ++ [ch]) (laneOI i cs)))
      (fun r ↦ runW w ℓ₀ s (ch :: r)) (polyEval s.quad ch))

/-- **`afterFoldB`, counted.** -/
def afterFoldB (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) : Counted Bool :=
  Steps.andC (Steps.andC (Steps.foldInvB μ ℓ₀ w i c ℓ pre r.1 r.2 cs)
      (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) cs))
    (step (decide (r.2.length = ℓ)))

/-- **`midCB`, counted.** -/
def midCB (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) : Counted Bool := do
  let e ← Counted.getLast? cs
  match e with
  | some (ht, wd, _) =>
    Steps.andThen 1 (decide (ht = c'.κ + c'.R) && decide (wd = 3 * 2 ^ ℓ')) (do
      let cs' ← priced (cs.length + 1) cs.dropLast
      Steps.afterFoldB μ ℓ₀ w i c ℓ pre r cs')
  | none => step false

/-- **`oodCB`, counted.** -/
def oodCB (r : WhirStateT × List E) (z : List E) (cs : List (ℕ × ℕ × Word)) : Counted Bool :=
  Steps.andC (Steps.andC (Steps.midCB μ ℓ₀ w i c c' ℓ ℓ' pre r cs)
      (step (decide (z.length = c.κ)))) (do
    let Λ ← step (listedO (i + 1) cs (2 ^ (c'.κ + c'.R)))
    Steps.oodSepC c' Λ (Whir.Sound.rowsOf ℓ' (laneOI (i + 1) cs)) z)

/-- **`glueCB`, counted.** -/
def glueCB (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E)
    (g : List ℕ × E × List (List K)) (cs : List (ℕ × ℕ × Word)) : Counted Bool :=
  Steps.andC (Steps.andC (Steps.quadOKB hy y) (Steps.oodCB μ ℓ₀ w i c c' ℓ ℓ' pre r z cs)) (do
    let Λ ← step (listedO (i + 1) cs (2 ^ (c'.κ + c'.R)))
    let st ← step (glueMid μ i r z y hy g.1 g.2.1 g.2.2 [])
    Steps.violC c' Λ (Whir.Sound.rowsOf ℓ' (laneOI (i + 1) cs)) (runW w ℓ₀ st) st.target)

/-- **`glueFinCB`, counted.** -/
def glueFinCB (r : WhirStateT × List E) (res : List E) (g : List ℕ × E × List (List K))
    (cs : List (ℕ × ℕ × Word)) : Counted Bool :=
  Steps.andC (Steps.andThen 1
      (decide (res.length = 2 ^ (μ - r.1.folds.length))) (Steps.afterFoldB μ ℓ₀ w i c ℓ pre r cs))
    (step (decide (∑ x : Fin c.κ → Bool,
        runW w ℓ₀ (glueFin μ i r g.1 g.2.1 g.2.2 []) (bitsL x) * resMsg res x ≠
      (glueFin μ i r g.1 g.2.1 g.2.2 []).target)))

variable (s : WhirStateT) (res : List E)

/-- **`tailMidB`, counted.** -/
def tailMidB (τ : List E) (n : ℕ) (ch : E) (quad : List E) : Counted Bool :=
  Steps.andThen 1 (decide (res.length = 2 ^ (τ.length + 1 + n)))
    (step (decide (claimSum (fun r ↦ runW w ℓ₀ s ((τ ++ [ch]) ++ r)) (tailMsg (τ ++ [ch]) res n) ≠
      polyEval quad ch)))

/-- **`whirPreWithB`, counted**, the stack's candidates from the counted source `pc`. -/
def whirPreWithB (R : ℕ) (t : E) (pc : Word → Counted (List (Column μ)))
    (cs : List (ℕ × ℕ × Word)) : Counted Bool :=
  Steps.andC (Steps.shapeOKB 0 (μ - EndToEnd.laneBits + R) (2 ^ EndToEnd.laneBits) cs) (do
    tick (cs.length + 1)
    let qs ← pc (wordOf cs 0)
    Counted.all qs fun q ↦ step (!decide (EndToEnd.StackClaim.Holds μ (w, t) q)))

end

/-! ## The opening -/

@[expose] public section

/-- **`readInvB`, counted.** -/
def readInvB (I : CInvB) : List Ev → List Ev → Counted Bool :=
  Steps.readB fun _ h ↦ do
    let cs ← priced (h.length + 1) (commits h)
    I cs

/-- **`readNInvB`, counted.** -/
def readNInvB (I : CInvB) : ℕ → List Ev → List Ev → Counted Bool
  | 0 => Steps.noneB
  | n + 1 => Steps.bindB VerifierProgram.readScalar (Steps.readInvB I) fun _ ↦
      Steps.bindB (VerifierProgram.readScalars n) (readNInvB I n) fun _ ↦ Steps.noneB

/-- **`roundPolyInvB`, counted.** -/
def roundPolyInvB (I : CInvB) : List Ev → List Ev → Counted Bool :=
  Steps.bindB VerifierProgram.readScalar (Steps.readInvB I) fun _ ↦
    Steps.bindB (VerifierProgram.readScalars 1) (Steps.readNInvB I 1) fun _ ↦ Steps.noneB

/-- **`oneInvB`, counted.** -/
def oneInvB (I : CInvB) : List Ev → List Ev → Counted Bool :=
  Steps.oneB fun h ↦ do
    let cs ← priced (h.length + 1) (commits h)
    I cs

variable (μ ℓ₀ : ℕ) (w : List E → E)

/-- **`foldRoundsB`, counted.** -/
def foldRoundsB (i : ℕ) (c : Params.Cert) (ℓ pre : ℕ) (X : CInvB) :
    ℕ → WhirStateT → List E → List Ev → List Ev → Counted Bool
  | 0, _, _ => Steps.noneB
  | n + 1, s, lf =>
    Steps.bindB VerifierProgram.sampleChallenge
      (Steps.sampleB fun ch h ↦ do
        let cs ← priced (h.length + 1) (commits h)
        Steps.andC (Steps.andC (Steps.foldMidB μ ℓ₀ w i c ℓ pre s lf ch cs) (X cs))
          (step (decide (lf.length + (n + 1) = ℓ)))) fun ch ↦
    Steps.bindB (sumcheckRoundPoly 3 (polyEval s.quad ch) none)
      (Steps.roundPolyInvB fun cs ↦
        Steps.andC (Steps.andC (Steps.foldMidB μ ℓ₀ w i c ℓ pre s lf ch cs) (X cs))
          (step (decide (lf.length + (n + 1) = ℓ)))) fun quad ↦
    foldRoundsB i c ℓ pre X n
      { s with target := polyEval s.quad ch, quad := quad, folds := s.folds ++ [ch] } (lf ++ [ch])

/-- **`tailB`, counted.** -/
def tailB (s : WhirStateT) (res : List E) :
    ℕ → List E → E → List E → List Ev → List Ev → Counted Bool
  | 0, _, _, _ => Steps.noneB
  | n + 1, τ, _, quad =>
    Steps.bindB VerifierProgram.sampleChallenge
      (Steps.sampleB fun ch _ ↦ Steps.tailMidB ℓ₀ w s res τ n ch quad) fun ch ↦
    Steps.iteE 1 (n = 0) Steps.noneB
      (Steps.bindB (sumcheckRoundPoly 3 (polyEval quad ch) none)
        (Steps.roundPolyInvB fun _ ↦ Steps.tailMidB ℓ₀ w s res τ n ch quad) fun quad' ↦
      Steps.bindB (tailRoundsT n (polyEval quad ch) quad')
        (tailB s res n (τ ++ [ch]) (polyEval quad ch) quad') fun _ ↦ Steps.noneB)

section Level

variable (i : ℕ) (c c' : Params.Cert) (level next : Whir.Level) (pre : ℕ)

/-- **`midQueryB`, counted.** -/
def midQueryB (K : WhirStateT → List Ev → List Ev → Counted Bool) (r : WhirStateT × List E)
    (z : List E) (y : E) (hy : List E) : List Ev → List Ev → Counted Bool :=
  Steps.bindB (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i)
    (Steps.noMoveB (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i) fun g h ↦
      do
      let cs ← priced (h.length + 1) (commits h)
      Steps.glueCB μ ℓ₀ w i c c' level.fold next.fold pre r z y hy g cs) fun g ↦
  Steps.bindB (sumcheckRoundPoly 3 (enfOf i r.2 g.1 g.2.1 g.2.2) none)
    (Steps.roundPolyInvB (Steps.glueCB μ ℓ₀ w i c c' level.fold next.fold pre r z y hy g)) fun hq ↦
  K (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq)

/-- **`midTailB`, counted.** -/
def midTailB (K : WhirStateT → List Ev → List Ev → Counted Bool) (r : WhirStateT × List E) :
    List Ev → List Ev → Counted Bool :=
  Steps.bindB (readCommitment (μ - r.1.folds.length - next.fold + next.logInvRate)
      (3 * 2 ^ next.fold))
    (Steps.oneInvB (Steps.midCB μ ℓ₀ w i c c' level.fold next.fold pre r)) fun _ ↦
  Steps.bindB (sampleChallenges (μ - r.1.folds.length))
    (Steps.noMoveB (sampleChallenges (μ - r.1.folds.length)) fun z h ↦ do
      let cs ← priced (h.length + 1) (commits h)
      Steps.oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z cs) fun z ↦
  Steps.bindB readScalar (Steps.readInvB (Steps.oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z))
    fun y ↦
  Steps.bindB (sumcheckRoundPoly 3 y none)
    (Steps.roundPolyInvB (Steps.oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z)) fun hy ↦
  Steps.bindB (grindProofOfWork Whir.queryGrindingBits)
    (Steps.oneInvB fun cs ↦
      Steps.andC (Steps.quadOKB hy y) (Steps.oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z cs))
    fun _ ↦
  Steps.midQueryB μ ℓ₀ w i c c' level next pre K r z y hy

/-- **`midB`, counted.** -/
def midB (K : WhirStateT → List Ev → List Ev → Counted Bool) (s : WhirStateT) :
    List Ev → List Ev → Counted Bool :=
  Steps.bindB (foldRoundsT level.fold s [])
    (Steps.foldRoundsB μ ℓ₀ w i c level.fold pre (Steps.shapeOKB i (c.κ + c.R) (wdOf i level.fold))
      level.fold s []) fun r ↦
  Steps.midTailB μ ℓ₀ w i c c' level next pre K r

/-- **`finQueryB`, counted.** -/
def finQueryB (r : WhirStateT × List E) (res : List E) : List Ev → List Ev → Counted Bool :=
  Steps.bindB (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i)
    (Steps.noMoveB (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i) fun g h ↦
      do
      let cs ← priced (h.length + 1) (commits h)
      Steps.glueFinCB μ ℓ₀ w i c level.fold pre r res g cs) fun g ↦
  Steps.bindB (sumcheckRoundPoly 3 (enfOf i r.2 g.1 g.2.1 g.2.2) none)
    (Steps.roundPolyInvB (Steps.glueFinCB μ ℓ₀ w i c level.fold pre r res g)) fun hq ↦
  Steps.bindB (tailRoundsT (μ - r.1.folds.length) (glueFin μ i r g.1 g.2.1 g.2.2 hq).target
      (glueFin μ i r g.1 g.2.1 g.2.2 hq).quad)
    (Steps.tailB ℓ₀ w (glueFin μ i r g.1 g.2.1 g.2.2 hq) res (μ - r.1.folds.length) []
      (glueFin μ i r g.1 g.2.1 g.2.2 hq).target (glueFin μ i r g.1 g.2.1 g.2.2 hq).quad) fun _ ↦
    Steps.noneB

/-- **`finTailB`, counted.** -/
def finTailB (r : WhirStateT × List E) : List Ev → List Ev → Counted Bool :=
  Steps.bindB (readScalars (2 ^ (μ - r.1.folds.length)))
    (Steps.readNInvB (Steps.afterFoldB μ ℓ₀ w i c level.fold pre r) (2 ^ (μ - r.1.folds.length)))
    fun res ↦
  Steps.bindB (grindProofOfWork Whir.queryGrindingBits)
    (Steps.oneInvB fun cs ↦ Steps.andThen 1
      (decide (res.length = 2 ^ (μ - r.1.folds.length)))
      (Steps.afterFoldB μ ℓ₀ w i c level.fold pre r cs)) fun _ ↦
  Steps.finQueryB μ ℓ₀ w i c level pre r res

/-- **`finB`, counted.** -/
def finB (s : WhirStateT) : List Ev → List Ev → Counted Bool :=
  Steps.bindB (foldRoundsT level.fold s [])
    (Steps.foldRoundsB μ ℓ₀ w i c level.fold pre (Steps.shapeOKB i (c.κ + c.R) (wdOf i level.fold))
      level.fold s []) fun r ↦
  Steps.finTailB μ ℓ₀ w i c level pre r

end Level

/-- **`levelsB`, counted.** -/
def levelsB (cert : ℕ → Params.Cert) :
    List Whir.Level → ℕ → ℕ → WhirStateT → List Ev → List Ev → Counted Bool
  | [], _, _, _ => Steps.noneB
  | [level], i, pre, s => Steps.finB μ ℓ₀ w i (cert i) level pre s
  | level :: next :: rest, i, pre, s =>
    Steps.midB μ ℓ₀ w i (cert i) (cert (i + 1)) level next pre
      (fun s' ↦ levelsB cert (next :: rest) (i + 1) (pre + level.fold) s') s

/-- **`whirB`, counted.** -/
def whirB (R : ℕ) (t : E) : List Ev → List Ev → Counted Bool := fun h₀ l ↦ do
  tick 1
  match Whir.ladder μ R with
  | some (level :: rest) =>
    Steps.bindB (sumcheckRoundPoly 3 t none)
      (Steps.roundPolyInvB (Steps.whirPreWithB μ w R t (Steps.candList μ R)))
      (fun quad ↦ Steps.levelsB μ laneBits w (Params.certOf μ R) (level :: rest) 0 0
        ⟨t, quad, [], []⟩) h₀ l
  | _ => step false

/-- **`stackedWithB`, counted.** -/
def stackedWithB (R : ℕ) (claims : List StackClaim) (pc : Word → Counted (List (Column μ)))
    (tail : E → List Ev → List Ev → Counted Bool) : List Ev → List Ev → Counted Bool :=
  Steps.bindB sampleChallenge
    (Steps.sampleB fun ρ h ↦ do
      let cs ← priced (h.length + 1) (commits h)
      Steps.whirPreWithB μ (batchedW claims ρ) R (batchedT claims ρ) pc cs) tail

end
end Recursion.Steps

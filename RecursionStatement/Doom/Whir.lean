/-
  RecursionStatement.Doom.Whir

  The executable doom of leanVM's WHIR opening and of the stacked opening.
-/

module

public import RecursionStatement.Doom.WhirInv
public import RecursionStatement.Doom.Ring

/-!
# The WHIR opening

Each definition computes the doom of the specification of the same name with `B` for `Spec`, a
level's code read off its certificate `cert i`:

* `readInvB`, `readNInvB`, `roundPolyInvB`, `grindInvB`, `commitInvB`: the moves keeping a
  commitment invariant;
* `foldRoundsB`, `tailB`: the fold rounds and the tail rounds;
* `midQueryB`, `midTailB`, `midB`: a level with a next level; `finQueryB`, `finTailB`, `finB`: the
  final level; `levelsB`: the levels;
* `whirB`: the WHIR opening; `stackedWithB`: the stacked opening, the stack's candidates from a
  source, followed by a given doom after the batching challenge (`stackedSpec`, with `whirB` after
  the challenge); `stackClaims`: the stacked opening's claims after ring switching
  (`stackedPart`).
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open VerifierProgram

@[expose] public section

/-- A commitment invariant, computed. -/
abbrev CInvB : Type := List (ℕ × ℕ × Word) → Bool

/-- **`readInv`'s doom.** -/
def readInvB (I : CInvB) : List Ev → List Ev → Bool := readB fun _ h ↦ I (commits h)

/-- **`readNInv`'s doom.** -/
def readNInvB (I : CInvB) : ℕ → List Ev → List Ev → Bool
  | 0 => noneB
  | n + 1 => bindB VerifierProgram.readScalar (readInvB I) fun _ ↦
      bindB (VerifierProgram.readScalars n) (readNInvB I n) fun _ ↦ noneB

/-- **`roundPolyInv`'s doom.** -/
def roundPolyInvB (I : CInvB) : List Ev → List Ev → Bool :=
  bindB VerifierProgram.readScalar (readInvB I) fun _ ↦
    bindB (VerifierProgram.readScalars 1) (readNInvB I 1) fun _ ↦ noneB

/-- **`grindInv`'s and `commitInv`'s doom.** -/
def oneInvB (I : CInvB) : List Ev → List Ev → Bool := oneB fun h ↦ I (commits h)

variable (μ ℓ₀ : ℕ) (w : List E → E)

/-- **`foldRoundsSpec`'s doom.** -/
def foldRoundsB (i : ℕ) (c : Params.Cert) (ℓ pre : ℕ) (X : CInvB) :
    ℕ → WhirStateT → List E → List Ev → List Ev → Bool
  | 0, _, _ => noneB
  | n + 1, s, lf =>
    bindB VerifierProgram.sampleChallenge
      (sampleB fun ch h ↦ (foldMidB μ ℓ₀ w i c ℓ pre s lf ch (commits h) && X (commits h)) &&
        decide (lf.length + (n + 1) = ℓ)) fun ch ↦
    bindB (sumcheckRoundPoly 3 (polyEval s.quad ch) none)
      (roundPolyInvB fun cs ↦ (foldMidB μ ℓ₀ w i c ℓ pre s lf ch cs && X cs) &&
        decide (lf.length + (n + 1) = ℓ)) fun quad ↦
    foldRoundsB i c ℓ pre X n
      { s with target := polyEval s.quad ch, quad := quad, folds := s.folds ++ [ch] } (lf ++ [ch])

/-- **`tailSpec`'s doom.** -/
def tailB (s : WhirStateT) (res : List E) :
    ℕ → List E → E → List E → List Ev → List Ev → Bool
  | 0, _, _, _ => noneB
  | n + 1, τ, _, quad =>
    bindB VerifierProgram.sampleChallenge (sampleB fun ch _ ↦ tailMidB ℓ₀ w s res τ n ch quad)
      fun ch ↦
    if n = 0 then noneB
    else
      bindB (sumcheckRoundPoly 3 (polyEval quad ch) none)
        (roundPolyInvB fun _ ↦ tailMidB ℓ₀ w s res τ n ch quad) fun quad' ↦
      bindB (tailRoundsT n (polyEval quad ch) quad')
        (tailB s res n (τ ++ [ch]) (polyEval quad ch) quad') fun _ ↦ noneB

section Level

variable (i : ℕ) (c c' : Params.Cert) (level next : Whir.Level) (rest : List Whir.Level) (pre : ℕ)

/-- **`midQuerySpec`'s doom**, followed by the next level's doom `K`. -/
def midQueryB (K : WhirStateT → List Ev → List Ev → Bool) (r : WhirStateT × List E) (z : List E)
    (y : E) (hy : List E) : List Ev → List Ev → Bool :=
  bindB (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i)
    (noMoveB (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i) fun g h ↦
      glueCB μ ℓ₀ w i c c' level.fold next.fold pre r z y hy g (commits h)) fun g ↦
  bindB (sumcheckRoundPoly 3 (enfOf i r.2 g.1 g.2.1 g.2.2) none)
    (roundPolyInvB (glueCB μ ℓ₀ w i c c' level.fold next.fold pre r z y hy g)) fun hq ↦
  K (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq)

/-- **`midTailSpec`'s doom.** -/
def midTailB (K : WhirStateT → List Ev → List Ev → Bool) (r : WhirStateT × List E) :
    List Ev → List Ev → Bool :=
  bindB (readCommitment (μ - r.1.folds.length - next.fold + next.logInvRate) (3 * 2 ^ next.fold))
    (oneInvB (midCB μ ℓ₀ w i c c' level.fold next.fold pre r)) fun _ ↦
  bindB (sampleChallenges (μ - r.1.folds.length))
    (noMoveB (sampleChallenges (μ - r.1.folds.length)) fun z h ↦
      oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z (commits h)) fun z ↦
  bindB readScalar (readInvB (oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z)) fun y ↦
  bindB (sumcheckRoundPoly 3 y none)
    (roundPolyInvB (oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z)) fun hy ↦
  bindB (grindProofOfWork Whir.queryGrindingBits)
    (oneInvB fun cs ↦ quadOKB hy y && oodCB μ ℓ₀ w i c c' level.fold next.fold pre r z cs) fun _ ↦
  midQueryB μ ℓ₀ w i c c' level next pre K r z y hy

/-- **`midSpec`'s doom.** -/
def midB (K : WhirStateT → List Ev → List Ev → Bool) (s : WhirStateT) : List Ev → List Ev → Bool :=
  bindB (foldRoundsT level.fold s [])
    (foldRoundsB μ ℓ₀ w i c level.fold pre (shapeOKB i (c.κ + c.R) (wdOf i level.fold))
      level.fold s []) fun r ↦
  midTailB μ ℓ₀ w i c c' level next pre K r

/-- **`finQuerySpec`'s doom.** -/
def finQueryB (r : WhirStateT × List E) (res : List E) : List Ev → List Ev → Bool :=
  bindB (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i)
    (noMoveB (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i) fun g h ↦
      glueFinCB μ ℓ₀ w i c level.fold pre r res g (commits h)) fun g ↦
  bindB (sumcheckRoundPoly 3 (enfOf i r.2 g.1 g.2.1 g.2.2) none)
    (roundPolyInvB (glueFinCB μ ℓ₀ w i c level.fold pre r res g)) fun hq ↦
  bindB (tailRoundsT (μ - r.1.folds.length) (glueFin μ i r g.1 g.2.1 g.2.2 hq).target
      (glueFin μ i r g.1 g.2.1 g.2.2 hq).quad)
    (tailB ℓ₀ w (glueFin μ i r g.1 g.2.1 g.2.2 hq) res (μ - r.1.folds.length) []
      (glueFin μ i r g.1 g.2.1 g.2.2 hq).target (glueFin μ i r g.1 g.2.1 g.2.2 hq).quad) fun _ ↦
    noneB

/-- **`finTailSpec`'s doom.** -/
def finTailB (r : WhirStateT × List E) : List Ev → List Ev → Bool :=
  bindB (readScalars (2 ^ (μ - r.1.folds.length)))
    (readNInvB (afterFoldB μ ℓ₀ w i c level.fold pre r) (2 ^ (μ - r.1.folds.length))) fun res ↦
  bindB (grindProofOfWork Whir.queryGrindingBits)
    (oneInvB fun cs ↦ decide (res.length = 2 ^ (μ - r.1.folds.length)) &&
      afterFoldB μ ℓ₀ w i c level.fold pre r cs) fun _ ↦
  finQueryB μ ℓ₀ w i c level pre r res

/-- **`finSpec`'s doom.** -/
def finB (s : WhirStateT) : List Ev → List Ev → Bool :=
  bindB (foldRoundsT level.fold s [])
    (foldRoundsB μ ℓ₀ w i c level.fold pre (shapeOKB i (c.κ + c.R) (wdOf i level.fold))
      level.fold s []) fun r ↦
  finTailB μ ℓ₀ w i c level pre r

end Level

/-- **`levelsSpec`'s doom**, the levels' codes read off the certificates `cert`. -/
def levelsB (cert : ℕ → Params.Cert) :
    List Whir.Level → ℕ → ℕ → WhirStateT → List Ev → List Ev → Bool
  | [], _, _, _ => noneB
  | [level], i, pre, s => finB μ ℓ₀ w i (cert i) level pre s
  | level :: next :: rest, i, pre, s =>
    midB μ ℓ₀ w i (cert i) (cert (i + 1)) level next pre
      (fun s' ↦ levelsB cert (next :: rest) (i + 1) (pre + level.fold) s') s

/-- **`whirSpec`'s doom** at the deployed ladder of `(μ, R)`. -/
def whirB (R : ℕ) (t : E) : List Ev → List Ev → Bool :=
  match Whir.ladder μ R with
  | some (level :: rest) =>
    bindB (sumcheckRoundPoly 3 t none) (roundPolyInvB (whirPreB μ w R t)) fun quad ↦
      levelsB μ laneBits w (Params.certOf μ R) (level :: rest) 0 0 ⟨t, quad, [], []⟩
  | _ => fun _ _ ↦ false

/-- The claims batched at `ρ`: the weight. -/
def batchedW (claims : List StackClaim) (ρ : E) : List E → E :=
  fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point)

/-- The claims batched at `ρ`: the value. -/
def batchedT (claims : List StackClaim) (ρ : E) : E :=
  dot (powers ρ claims.length) (claims.map (·.2))

/-- **The claims of the stacked opening** after the claims `cl` and ring switching's value `y`:
ring switching's claim, then the claims on the stack. -/
def stackClaims (prog : LeanIsaProgram) (s : Sizes) (cl : List ColumnClaim) (y : E × (List E → E)) :
    List StackClaim :=
  ringSwitchClaim (verifierLayout prog s) y.1 y.2 :: cl.map (·.stackClaim (verifierLayout prog s))

/-- **`stackedSpec`'s doom**, the stack's candidates from the source `pc`, followed by the doom
`tail ρ` of what follows the batching challenge `ρ`. -/
def stackedWithB (R : ℕ) (claims : List StackClaim) (pc : Word → List (Column μ))
    (tail : E → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  bindB sampleChallenge
    (sampleB fun ρ h ↦
      whirPreWithB μ (batchedW claims ρ) R (batchedT claims ρ) pc (commits h)) tail

end
end Recursion.Doom

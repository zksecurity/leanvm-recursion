/-
  RecursionStatement.Count.Verifier.Whir

  The verifier's WHIR opening and the whole verifier, counted.
-/

module

public import RecursionStatement.Count.Verifier.Keccak
public import LeanVM.Protocol.Verifier.WhirTarget

/-!
# The WHIR opening and the verifier, counted

Each program counts the program of leanVM of the same name (without the `C`) at its operation
count: a fold round's claim by Horner's rule and its state updated (the challenge appended to the
folds); a level's enforced sum (the batching powers, per opened row its words embedded and an inner
product with the folds' equality kernel); its pending claims glued (per claim the quadratic updated
and the claim appended); and the final test: the running weight at the terminal point, the batched
claims' weight (`bp`, its price at a point of `P` coordinates) and per glued claim its weight, and
the residual's multilinear extension.

The verifier holds a glued claim's weight as a function. Its price is its shape's (`WShape`): an
out-of-domain point's equality weight, three steps per coordinate; a level's induced weight on `n`
message coordinates and `Q` queries, `inducedEvalPrice n Q P` (the subspace's roots and their
inverses, the powers of `λ`, per query and coordinate twelve operations). The level programs carry
the shapes of the glued claims with the state, in the order they are glued.
-/

namespace Recursion.CV

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Recursion.Counted
open Recursion.CProgram (lift readScalar readScalars sampleChallenge sampleChallenges)

@[expose] public section

/-! ## Prices -/

/-- **A glued claim's weight**, by its shape. -/
inductive WShape
  /-- An out-of-domain point's equality weight. -/
  | eq
  /-- A level's induced weight on `n` message coordinates and `Q` queries. -/
  | induced (n Q : ℕ)

/-- **An induced weight** at a point of `P` coordinates. -/
def inducedEvalPrice (n Q P : ℕ) : ℕ := 4 * n * n + 210 * n + 2 * Q + Q * (12 * P + 8) + 20

/-- **A glued claim's weight** at a point of `P` coordinates. -/
def WShape.price : WShape → ℕ → ℕ
  | .eq, P => 3 * P + 2
  | .induced n Q, P => inducedEvalPrice n Q P

/-- **A level's enforced sum**: the powers, the rows embedded, an inner product per row. -/
def enforcedPrice (words : List (List K)) (levelFolds : List E) (queries : ℕ) : ℕ :=
  eqKPrice levelFolds.length + queries + 2 +
    (words.map fun w ↦ 3 * w.length + 2 * 2 ^ levelFolds.length + 20).sum

/-- **A level's claims glued**: per claim the quadratic updated and the claim appended. -/
def gluePrice (s : WhirState) (pending : ℕ) : ℕ :=
  (pending + 1) * (s.glued.length + s.folds.length + 3 * s.runningQuad.length + 20)

/-- **The final test**: the batched weight, per glued claim its point and weight, the residual. -/
def finalPrice (bp : ℕ → ℕ) (s : WhirState) (shapes : List WShape) (tail residual : List E) : ℕ :=
  bp (s.folds.length + tail.length) + 2 * (s.folds.length + tail.length) + 4 * residual.length +
    tail.length + 10 +
    (shapes.map fun sh ↦ sh.price (s.folds.length + tail.length) + s.folds.length + tail.length +
      5).sum

/-! ## The levels as the doom walks them -/

/-- **`foldRoundsT`, counted.** -/
def foldRoundsTC : ℕ → WhirStateT → List E → CProgram (WhirStateT × List E)
  | 0, s, levelFolds => return (s, levelFolds)
  | n + 1, s, levelFolds => do
    let challenge ← sampleChallenge
    let target ← comp (2 * s.quad.length + 1) (polyEval s.quad challenge)
    let quad ← sumcheckRoundPolyC 3 target none
    let next ← comp (s.folds.length + levelFolds.length + 4)
      ({ s with target, quad, folds := s.folds ++ [challenge] }, levelFolds ++ [challenge])
    foldRoundsTC n next.1 next.2

/-- **`tailRoundsT`, counted.** -/
def tailRoundsTC : ℕ → E → List E → CProgram (List E × E)
  | 0, target, _ => return ([], target)
  | n + 1, _, quad => do
    let challenge ← sampleChallenge
    let target ← comp (2 * quad.length + 2) (polyEval quad challenge)
    if n = 0 then return ([challenge], target)
    else do
      let quad ← sumcheckRoundPolyC 3 target none
      let (rest, target) ← tailRoundsTC n target quad
      return (challenge :: rest, target)

/-! ## The levels as the verifier runs them -/

/-- **`foldRounds`, counted.** -/
def foldRoundsC : ℕ → WhirState → List E → CProgram (WhirState × List E)
  | 0, s, levelFolds => return (s, levelFolds)
  | n + 1, s, levelFolds => do
    let challenge ← sampleChallenge
    let target ← comp (2 * s.runningQuad.length + 1) (polyEval s.runningQuad challenge)
    let quad ← sumcheckRoundPolyC 3 target none
    let next ← comp (s.folds.length + levelFolds.length + 4)
      ({ s with runningQuad := quad, folds := s.folds ++ [challenge] }, levelFolds ++ [challenge])
    foldRoundsC n next.1 next.2

/-- **`tailRounds`, counted.** -/
def tailRoundsC : ℕ → List E → CProgram (List E × E)
  | 0, _ => CProgram.fail
  | n + 1, quad => do
    let challenge ← sampleChallenge
    let target ← comp (2 * quad.length + 2) (polyEval quad challenge)
    if n = 0 then return ([challenge], target)
    else do
      let quad ← sumcheckRoundPolyC 3 target none
      let (rest, target) ← tailRoundsC n quad
      return (challenge :: rest, target)

/-- The shapes a level glues: the next commitment's out-of-domain claim, unless it is the last,
and its queries'. -/
def levelShapes (rest : List Whir.Level) (messageLog queries : ℕ) : List WShape :=
  (match rest with
    | [] => []
    | _ :: _ => [WShape.eq]) ++ [WShape.induced messageLog queries]

/-- **`whirLevels`, counted**, the glued claims' shapes `shapes` with the state. -/
def whirLevelsC (logN laneFolds : ℕ) (evaluateBasis : List E → E) (bp : ℕ → ℕ) :
    ℕ → List Whir.Level → WhirState → List WShape → CProgram Unit
  | _, [], _, _ => CProgram.fail
  | index, level :: rest, s, shapes => do
    let (s, levelFolds) ← foldRoundsC level.fold s []
    let messageLog ← comp (s.folds.length + 2) (logN - s.folds.length)
    let (residual, pending) ← match rest with
      | [] => do
        let residual ← CProgram.tick (messageLog + 2) (readScalars (2 ^ messageLog))
        pure (residual, ([] : List (List E × (List E → E))))
      | next :: _ => do
        let (height, width) := levelShape messageLog next (3 * 2 ^ next.fold)
        CProgram.tick 80 (CProgram.readCommitment height width)
        let oodPoint ← sampleChallenges messageLog
        let oodValue ← readScalar
        let intro ← sumcheckRoundPolyC 3 oodValue none
        pure ([], [(intro, fun x ↦ eqEval oodPoint x)])
    CProgram.tick 2 (CProgram.grindProofOfWork Whir.queryGrindingBits)
    let queries ← sampleQueriesC (messageLog + level.logInvRate) level.queries
    let lam ← sampleChallenge
    let queryWeights := powers lam queries.length
    let words ← CProgram.queryOpenings index queries
    let rows : List (List E) :=
      if index = 0 then words.map fun row ↦ row.reverse.map ofK else words.map extRow
    let enforced ← comp (enforcedPrice words levelFolds queries.length)
      (enforcedSum rows levelFolds queryWeights)
    let intro ← sumcheckRoundPolyC 3 enforced none
    let pending := pending ++ [(intro, fun x ↦ inducedWeight messageLog queries queryWeights x)]
    let s' ← comp (gluePrice s pending.length) (glue lam s pending)
    let shapes := shapes ++ levelShapes rest messageLog queries.length
    match rest with
    | [] => do
      let (tailFolds, target) ← tailRoundsC messageLog s'.runningQuad
      let point := s'.folds ++ tailFolds
      let weight := s'.glued.foldl
        (fun weight claim ↦
          weight + claim.scalar * claim.weightAt (s'.folds.drop claim.foldStart ++ tailFolds))
        (evaluateBasis (point.drop laneFolds ++ point.take laneFolds))
      let terminal := weight * multilinearEval residual tailFolds
      CProgram.require (priced (finalPrice bp s' shapes tailFolds residual)
        (decide (terminal = target)))
    | _ :: _ => whirLevelsC logN laneFolds evaluateBasis bp (index + 1) rest s' shapes

/-- **`verifyWhir`, counted.** -/
def verifyWhirC (logN logInvRate : ℕ) (target : E) (evaluateBasis : List E → E) (bp : ℕ → ℕ) :
    CProgram Unit := do
  let config ← CProgram.tick 1000 (CProgram.liftOption (Whir.ladder logN logInvRate))
  let quad ← sumcheckRoundPolyC 3 target none
  whirLevelsC logN ((config.head?.map (·.fold)).getD 0) evaluateBasis bp 0 config ⟨quad, [], []⟩ []

/-- **`verifyStackedOpening`, counted**, the batched weight at a point of `P` coordinates priced
`bp P`. -/
def verifyStackedOpeningC (stackLog logInvRate : ℕ) (claims : List StackClaim) (bp : ℕ → ℕ) :
    CProgram Unit := do
  let x ← sampleChallenge
  let scales ← comp (claims.length + 1) (powers x claims.length)
  let target ← comp (2 * claims.length + 1) (dot scales (claims.map (·.2)))
  verifyWhirC stackLog logInvRate target (fun point ↦ dot scales (claims.map fun c ↦ c.1 point)) bp

/-! ## The verifier -/

/-- **The stacked opening's batched weight** at a point of `P` coordinates: ring switching's claim
(the placement's equality weight above its window, and per Frobenius coefficient a pass over the
point), the column claims' equality weights, and the inner product with the scales. -/
def basisPrice (claims : ℕ) (r cf : List E) (P : ℕ) : ℕ :=
  10 * P + 20 + cf.length * (5 * P + r.length + 5) + claims * (3 * P + 2) + 2 * claims + 3

/-- **`verifyExecution` on the claim list, counted.** -/
def verifyExecutionClaimsC (bytecode : List K) (publicInput : Digest) : CProgram Unit := do
  let (layout, logInverseRate) ← readAnnouncedSizesC bytecode
  commitStackC layout.stackLog logInverseRate
  let bus ← verifyBusBalanceC layout
  let claims ← tablePhaseClaimsC layout bus
  let publicClaims ← publicInputPhaseC layout publicInput
  let claims ← comp (claims.length + 1) (claims ++ publicClaims)
  let (claims, keccakPoint, keccakSlices) ← keccakPhaseClaimsC layout claims
  let (ringTarget, ringCf) ← ringSwitchDC keccakSlices
  let stacked ← comp (claims.length * 240 + 200)
    (ringSwitchClaim layout ringTarget (fun r' ↦ ringWeight keccakPoint r' ringCf) ::
      claims.map (·.stackClaim layout))
  verifyStackedOpeningC layout.stackLog logInverseRate stacked
    (basisPrice claims.length keccakPoint ringCf)

/-- **The verifier's lead**: the steps its computation spends past `gapMax` per event, the bus
phase's layouts and the claims' lists built. -/
def verifierLead : ℕ := 2 ^ 29

/-- **The leanVM verifier program, counted.** -/
def leanVmVerifierProgramC (bytecode : List K) (publicInput : Digest) : CProgram Bool := do
  verifyExecutionClaimsC bytecode publicInput
  return true

end
end Recursion.CV

/-
  RecursionStatement.Count.Verifier.Sumcheck

  The verifier's sumcheck rounds, GKR walk, fingerprint challenges and query groups, counted.
-/

module

public import RecursionStatement.Count.Verifier.Basic
public import LeanVM.Protocol.EndToEnd.Front.BusPhase
public import LeanVM.Protocol.Whir.Sound.Group

/-!
# Sumcheck and GKR, counted

Each program counts the program of leanVM of the same name (without the `C`): the same reads,
challenges and openings, and between them its computation, a counted computation lifted
(`CProgram.lift`). A round polynomial's derived coefficient is its sum and one or two operations,
a round's next claim Horner's rule; a GKR step folds the claim by Horner's rule, multiplies the
children's values, and evaluates each child's table at the new challenges; a query group splits
each challenge's bits into positions.
-/

namespace Recursion.CV

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile Recursion.Counted
open Recursion.CProgram (lift readScalar readScalars sampleChallenge sampleChallenges)

@[expose] public section

/-- **`sumcheckRoundPoly`, counted**: the coefficients read, and the derived one. -/
def sumcheckRoundPolyC (count : ℕ) (claim : E) : Option E → CProgram (List E)
  | none => do
    let constant ← readScalar
    let tail ← readScalars (count - 2)
    let v ← lift (priced (tail.length + 2) (claim + sumE tail))
    return constant :: v :: tail
  | some eqFactor => do
    let tail ← readScalars (count - 1)
    let v ← lift (priced (tail.length + 3) (claim + eqFactor * sumE tail))
    return v :: tail

/-- **`sumcheck`, counted**: per round the polynomial, the challenge, and the next claim. -/
def sumcheckC (claim : E) (count : ℕ) : List (Option E) → CProgram (List E × E)
  | [] => return ([], claim)
  | equality :: equalities => do
    let message ← sumcheckRoundPolyC count claim equality
    let challenge ← sampleChallenge
    let next ← lift (polyEvalC message challenge)
    let (point, final) ← sumcheckC next count equalities
    return (challenge :: point, final)

/-- **`gkrStep`, counted**: the claim folded, the sumcheck, the children read, their products
tested, and their tables evaluated at the new challenges. -/
def gkrStepC (step : ℕ) (state : GkrState) : CProgram GkrState := do
  let combiner ← sampleChallenge
  let claim ← lift (priced (2 * state.values.length + state.point.length + step + 4)
    (polyEval state.values combiner))
  let (x, claim) ← sumcheckC claim (2 ^ step + 1) (state.point.map some)
  let child0 ← readScalars (2 ^ step)
  let child1 ← readScalars (2 ^ step)
  let child2 ← readScalars (2 ^ step)
  CProgram.require (priced (child0.length + child1.length + child2.length + 12)
    (decide (claim = polyEval ([child0, child1, child2].map prodE) combiner)))
  let y ← sampleChallenges step
  lift (priced (4 * (child0.length + child1.length + child2.length) + 4 * y.length + 8)
    (⟨[child0, child1, child2].map (multilinearEval · y), y ++ x⟩ : GkrState))

/-- **`gkrLayers`, counted**: the depth's parity tested at each step. -/
def gkrLayersC : ℕ → GkrState → CProgram GkrState
  | 0, s => return s
  | 1, s => do
    let s ← gkrStepC 1 s
    gkrLayersC 0 s
  | n + 2, s => CProgram.tick 1 <|
    if n % 2 = 1 then do
      let s ← gkrStepC 1 s
      gkrLayersC (n + 1) s
    else do
      let s ← gkrStepC 2 s
      gkrLayersC n s

/-- **`verifyGkrGrandProducts`, counted.** -/
def verifyGkrGrandProductsC (depth : ℕ) : CProgram (E × List E × List E) := do
  let shared ← readScalar
  let count ← readScalar
  let s ← gkrLayersC depth ⟨[shared, shared, count], []⟩
  return (count, s.point, s.values)

/-- **`abProg`, counted.** -/
def abProgC : CProgram (List E × E) := do
  let as ← sampleChallenges 4
  let b ← sampleChallenge
  return (as, b)

/-- **`sampleQueriesAux`, counted**: per challenge its bits, and per position a shift and a
remainder; the positions appended. -/
def sampleQueriesAuxC (depth : ℕ) : ℕ → ℕ → CProgram (List ℕ)
  | 0, _ => return []
  | fuel + 1, remaining => CProgram.tick 1 <|
    if remaining = 0 then return []
    else do
      let e ← sampleChallenge
      let chunk ← lift (priced (4 * min (192 / depth) remaining + 8)
        ((List.range (min (192 / depth) remaining)).map fun c ↦
          (eToNat e >>> (c * depth)) % 2 ^ depth))
      let rest ← sampleQueriesAuxC depth fuel (remaining - min (192 / depth) remaining)
      lift (Counted.append chunk rest)

/-- **`sampleQueries`, counted.** -/
def sampleQueriesC (depth count : ℕ) : CProgram (List ℕ) := sampleQueriesAuxC depth count count

/-- **`queryFrag`, counted.** -/
def queryFragC (depth t i : ℕ) : CProgram (List ℕ × E × List (List K)) := do
  let qs ← sampleQueriesC depth t
  let lam ← sampleChallenge
  let words ← CProgram.queryOpenings i qs
  return (qs, lam, words)

end
end Recursion.CV

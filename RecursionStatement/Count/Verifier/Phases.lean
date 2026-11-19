/-
  RecursionStatement.Count.Verifier.Phases

  The verifier's announced sizes, stack commitment, bus phase, table sumcheck and public input,
  counted.
-/

module

public import RecursionStatement.Count.Verifier.Sumcheck
public import LeanVM.Protocol.Verifier.Claims

/-!
# The phases before the Keccak reduction, counted

Each program counts the program of leanVM of the same name (without the `C`), the computation
between its events at its operation count:

* **the announced sizes**: the limb tests, a step per limb; the layout (`buildLayout`) at a step
  per bytecode word, the length of the bytecode taken, and `2^24` for the rest, which reads only the
  six row counts and the verifier's constant tables (the tables' columns and flushes, the column
  sizes, their placements on the stack: at most `165` columns, `753` blocks a side, sorted and
  placed in at most `165²` steps); the WHIR ladder at `1000` (at most `30` levels from a constant
  table);
* **the bus phase**: a side's stacked layout of `n` blocks at `busLayoutPrice n` (the blocks
  sorted, placed by `List.set`, quadratic); the fingerprint weights at the equality kernel's price;
  the bytecode's value at five steps per word; a side's leaves accumulated at `accPrice` (per block
  its selector, its form built and added into its table's form, quadratic in the forms' terms,
  and its padding rows' value; the framework's blocks and fingerprints);
* **the table sumcheck**: the challenge's powers, the tables' weights (per coordinate of the point
  and table a step, and the equality point read), per table its constraints, its forms evaluated
  on its row (per term its monomial, each column read at a step per column before it), and its
  column claims appended;
* **the public input**: the digest's halves, three lines and the point.
-/

namespace Recursion.CV

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Recursion.Counted
open Recursion.CProgram (lift readScalar readScalars sampleChallenge sampleChallenges)

@[expose] public section

/-- A computation of `n` steps with value `v`. -/
abbrev comp {α : Type} (n : ℕ) (v : α) : CProgram α := lift (priced n v)

/-! ## Prices -/

/-- **The layout**: a step per bytecode word, and `2^24`. -/
def buildLayoutPrice (bytecode : List K) : ℕ := bytecode.length + 2 ^ 24

/-- **A stacked side of `n` blocks**: sorted and placed, quadratic. -/
def busLayoutPrice (n : ℕ) : ℕ := 50 * (n + 3) ^ 2 + 2000

/-- A form's terms, each weighed by its monomial's columns and one. -/
def termsWeight (f : Form) : ℕ := (f.terms.map fun t ↦ t.1.length + 1).sum

/-- The weighed terms of a table's forms. -/
def formsSize (forms : List (List Form)) : ℕ :=
  (forms.map fun row ↦ (row.map termsWeight).sum).sum

/-- The weighed terms of the blocks' coordinates, with one per coordinate and one per block. -/
def blocksSize (blocks : List BusBlock) : ℕ :=
  (blocks.map fun b ↦ (b.coordinates.map fun f ↦ termsWeight f + 1).sum + 1).sum

/-- **A side's leaves accumulated** into the forms: per block its selector and its padding rows'
weight, and its form built and added into its table's form, each term of it compared with the
terms already there, and evaluated on the padding row. -/
def accPrice (forms : List (List Form)) (blocks : List BusBlock) (point : List E) : ℕ :=
  (blocks.length + 1) * (20 * point.length + 2000) +
    (blocksSize blocks + 1) * (formsSize forms + 3 * blocksSize blocks + 100)

/-- **A side's fingerprints**: two index evaluations, three inner products. -/
def fpPrice (point : List E) : ℕ := 20 * point.length + 200

/-- **A table's terms**: its constraints, its forms on the row, its claims appended. -/
def termsPrice (cursor : ℕ) (forms : List Form) (evaluations point : List E)
    (claims : List ColumnClaim) : ℕ :=
  cursor + 200 + evaluations.length * (point.length + 6) + claims.length +
    (forms.map fun f ↦ termsWeight f * (evaluations.length + 2) + 2).sum

/-- **The tables' weights**: per coordinate of the point the equality point read, and a step
per table. -/
def weightsPrice (heights : List ℕ) (equalityPoint point : List E) : ℕ :=
  (point.length + 1) * (equalityPoint.length + 6 * heights.length + 6) + heights.length + 1

/-! ## The announced sizes and the stack's commitment -/

/-- **`readAnnouncedSizes`, counted.** -/
def readAnnouncedSizesC (bytecode : List K) : CProgram (Layout × ℕ) := do
  let announced ← readScalars (2 + tables.length)
  CProgram.require (priced (4 * announced.length + 1)
    (decide ((announced.all fun value ↦ value.limb 1 = 0 ∧ value.limb 2 = 0) = true)))
  let logMemory := kToNat ((announced.headD 0).limb 0)
  let tableRows := ((announced.drop 1).take tables.length).map fun value ↦ kToNat (value.limb 0)
  let logInverseRate := kToNat ((announced.getLastD 0).limb 0)
  CProgram.require (priced (4 * announced.length + 20)
    (decide (1 ≤ logInverseRate ∧ logInverseRate ≤ 4)))
  let layout ← CProgram.tick (buildLayoutPrice bytecode)
    (CProgram.liftOption (buildLayout bytecode logMemory tableRows))
  CProgram.require (priced 3
    (decide (Whir.minLogStack ≤ layout.stackLog ∧ layout.stackLog ≤ Whir.maxLogStack)))
  return (layout, logInverseRate)

/-- **`commitStack`, counted**: the ladder, then the shape. -/
def commitStackC (logN logInvRate : ℕ) : CProgram Unit := do
  let config ← CProgram.tick 1000 (CProgram.liftOption (Whir.ladder logN logInvRate))
  match config with
  | [] => CProgram.fail
  | level :: _ =>
    let (height, width) := levelShape logN level (2 ^ level.fold)
    CProgram.tick 80 (CProgram.readCommitment height width)

/-! ## The bus phase -/

/-- **`computedBytecodeValue`, counted**: the words embedded and the multilinear extension. -/
def computedBytecodeValueC (words : List K) (point : List E) : CProgram E :=
  comp (5 * words.length + point.length + 2) (multilinearEval (words.map ofK) point)

/-- **`verifyBusBalance`, counted**, at the computed bytecode value. -/
def verifyBusBalanceC (layout : Layout) : CProgram BusResult := do
  let frameworkLogRows := [0, layout.logMemory, layout.logBytecode]
  let pushLayout ← comp (busLayoutPrice layout.push.length)
    (busLayout frameworkLogRows layout.push)
  let pullLayout ← comp (busLayoutPrice layout.pull.length)
    (busLayout frameworkLogRows layout.pull)
  let countLayout ← comp (busLayoutPrice layout.count.length) (busLayout [] layout.count)
  let alphas ← sampleChallenges busBits
  let weights ← comp (3 * 2 ^ alphas.length + alphas.length + 1) (eqKernel alphas)
  let beta ← sampleChallenge
  let (countRoot, point, treeValues) ← verifyGkrGrandProductsC pushLayout.depth
  CProgram.require (priced 2 (decide (countRoot ≠ 0)))
  let memoryLow := point.take layout.logMemory
  let bytecodeLow := point.take layout.logBytecode
  let memory ← readScalars 3
  let memoryFinal ← readScalar
  let bytecodeFinal ← readScalar
  let claims ← comp (2 * point.length + 40)
    ((List.zipWith (fun column value ↦ (⟨column, memoryLow, value⟩ : ColumnClaim))
      [memory0, memory1, memory2] memory) ++
    [⟨memoryFinalCounters, memoryLow, memoryFinal⟩, ⟨bytecodeFinalCounters, bytecodeLow,
      bytecodeFinal⟩])
  let bytecodeValue ← computedBytecodeValueC layout.bytecode (bytecodeLow ++ alphas)
  let fp := fingerprints weights memory memoryLow bytecodeLow bytecodeValue
  let pcFinal ← comp 200 (gpow (2 ^ layout.logBytecode - 1))
  let forms0 ← comp 40 (tables.map fun _ ↦ ([{}, {}, {}] : List Form))
  let (forms1, total0) ← comp (fpPrice point + accPrice forms0 layout.push point)
    (accumulateSide forms0 0 layout.push pushLayout (fp (gpow 0) 1 1) weights beta point
      (treeValues.getD 0 0))
  let (forms2, total1) ← comp (fpPrice point + accPrice forms1 layout.pull point)
    (accumulateSide forms1 1 layout.pull pullLayout (fp pcFinal memoryFinal bytecodeFinal) weights
      beta point (treeValues.getD 1 0))
  let (forms3, total2) ← comp (accPrice forms2 layout.count point)
    (accumulateSide forms2 2 layout.count countLayout [] [1] 0 point (treeValues.getD 2 0))
  return ⟨claims, point, forms3, [total0, total1, total2]⟩

/-! ## The table sumcheck -/

/-- **`tableTermsClaims`, counted.** -/
def tableTermsClaimsC (constraintPowers formPowers point : List E) :
    List (Table × ℕ × List Form × E) → ℕ → E → List ColumnClaim →
      CProgram (E × List ColumnClaim)
  | [], _, final, claims => return (final, claims)
  | (table, height, forms, weight) :: rest, cursor, final, claims => do
    let evaluations ← readScalars table.width
    let (final, claims) ← comp (termsPrice cursor forms evaluations point claims)
      (final + weight * (dot ((constraintPowers.drop cursor).take table.nConstraints)
        (table.constraints evaluations) + dot formPowers (forms.map (·.evaluate
          (evaluations.getD · 0)))),
        claims ++ evaluations.zipIdx.map fun (value, column) ↦
          (⟨globalColumnBases.getD table.opcode 0 + column, point.take height, value⟩ :
            ColumnClaim))
    tableTermsClaimsC constraintPowers formPowers point rest (cursor + table.nConstraints) final
      claims

/-- **`tableSumcheckClaims`, counted.** -/
def tableSumcheckClaimsC (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) :
    CProgram (List ColumnClaim) := do
  let nRounds ← comp (heights.length + 1) (heights.foldl max 0)
  let (challenges, claim) ← CProgram.tick (nRounds + 1)
    (sumcheckC target 4 (List.replicate nRounds none))
  let point ← comp (challenges.length + 1) challenges.reverse
  let weights ← comp (weightsPrice heights equalityPoint point)
    (tableWeights heights equalityPoint point)
  let rows ← comp 40 (List.zip tables (List.zip heights (List.zip busForms weights)))
  let (final, claims) ← tableTermsClaimsC constraintPowers formPowers point rows 0 0 []
  CProgram.require (priced 1 (decide (final = claim)))
  return claims

/-- **`tablePhaseClaims`, counted**: the powers of the challenge, the target, the sumcheck. -/
def tablePhaseClaimsC (layout : Layout) (bus : BusResult) : CProgram (List ColumnClaim) := do
  let xi ← sampleChallenge
  let nConstraints ← comp 2000 (tables.map Table.nConstraints).sum
  let xiPowers ← comp (nConstraints + 4) (powers xi (nConstraints + 3))
  let tableClaims ← tableSumcheckClaimsC layout.tableLogHeights bus.forms
    (xiPowers.take nConstraints) (xiPowers.drop nConstraints) bus.point
    (dot (xiPowers.drop nConstraints) bus.totals)
  comp (bus.claims.length + 1) (bus.claims ++ tableClaims)

/-! ## The public input -/

/-- **`publicInputPhase`, counted.** -/
def publicInputPhaseC (layout : Layout) (publicInput : Digest) : CProgram (List ColumnClaim) := do
  let publicChallenge ← sampleChallenge
  comp ((layout.placement memory0).variableCount + 400)
    (let halves := digestHalves publicInput
    let publicLimbs := ([0, 1, 2] : List (Fin 3)).map fun limb ↦
      multilinearEval [ofK (halves.1.limb limb), ofK (halves.2.limb limb)] [publicChallenge]
    let publicPoint := publicChallenge ::
      List.replicate ((layout.placement memory0).variableCount - 1) 0
    List.zipWith (fun column value ↦ ⟨column, publicPoint, value⟩)
      [memory0, memory1, memory2] publicLimbs)

end
end Recursion.CV

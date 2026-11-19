/-
  RecursionStatement.Count.Doom.Whir

  The doom of leanVM's WHIR opening and of the stacked opening, counted.
-/

module

public import RecursionStatement.Count.Doom.Keccak
public import RecursionStatement.Count.Doom.WhirList
public import RecursionStatement.Doom.Whir
public import RecursionStatement.Count.Doom.WhirWeight

/-!
# The WHIR opening, counted

Each definition counts the function of `RecursionStatement/Doom/WhirInv.lean` and
`RecursionStatement/Doom/Whir.lean` of the same name. The lists of a WHIR level (`Viol`,
`OodSep`) and the listed columns (`listedO`) are counted in
`RecursionStatement/Count/Doom/WhirList.lean`: the interleaved list decoding at leanVM's compiled
pruning's price, each decoded message's closeness, claim and out-of-domain values. The weights are
counted from their descriptions (`RecursionStatement/Count/Doom/WhirWeight.lean`): the stacked
opening's claims `bc` batched at `bρ`, and with every state `s` the descriptions `ds` of its glued
weights, extended at each level by the out-of-domain point's and the queries' weights; the running
weight (`runWC`), the sums of `GlueFinC` and `TailMid` and the stack claims (`stackHoldsC`) are
evaluated from them. A state glued at the end of a level is priced by its operation count. A
commitment invariant reads the history's commitments, a step per event.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open Recursion.Doom
open Recursion.Counted (step priced tick)

@[expose] public section

/-! ## The invariants -/

/-- A counted commitment invariant. -/
abbrev CInvB : Type := List (ℕ × ℕ × Word) → Counted Bool

/-- **`quadOKB`, counted.** -/
def quadOKB (quad : List E) (σ : E) : Counted Bool := priced 20 (Doom.quadOKB quad σ)

/-- **`shapeOKB`, counted**: the commitments' count and the `i`-th. -/
def shapeOKB (i ht wd : ℕ) (cs : List (ℕ × ℕ × Word)) : Counted Bool :=
  priced (lenTest cs (i + 1) + min i cs.length + 4) (Doom.shapeOKB i ht wd cs)

variable (μ ℓ₀ : ℕ) (bc : List (SDesc × E)) (bρ : E) (i : ℕ) (c c' : Params.Cert) (ℓ ℓ' pre : ℕ)

/-- The glued weights after a level with a next level: the out-of-domain point's and the
queries'. -/
def midDescs (r : WhirStateT × List E) (ds : List WDesc) (z : List E)
    (g : List ℕ × E × List (List K)) : List WDesc :=
  ds ++ [.eq z, .induced (μ - r.1.folds.length) g.1 g.2.1]

/-- The glued weights after the final level: the queries'. -/
def finDescs (r : WhirStateT × List E) (ds : List WDesc) (g : List ℕ × E × List (List K)) :
    List WDesc :=
  ds ++ [.induced (μ - r.1.folds.length) g.1 g.2.1]

/-- **A state glued at the end of a level**, priced by its operation count: the batching powers,
the quadratic and the target updated, the glued claims copied. -/
def gluePriced {α : Type} (s : WhirStateT) (a : α) : Counted α := priced (s.glued.length + 40) a

/-- **`foldInvB`, counted.** -/
def foldInvB (s : WhirStateT) (ds : List WDesc) (lf : List E) (cs : List (ℕ × ℕ × Word)) :
    Counted Bool :=
  Steps.andC (Steps.andThen (lenTest lf ℓ + lenTest s.folds (pre + ℓ) + 6)
      (decide (s.folds.length = pre + lf.length) && decide (lf.length ≤ ℓ) &&
        decide (c.κ + pre + ℓ = μ)) (Steps.quadOKB s.quad s.target)) (do
    let Λ ← listedOC i cs (2 ^ (c.κ + c.R))
    Steps.violC c Λ (ℓ - lf.length) (foldsNC lf (laneOIC i cs)) (runWC bc bρ ℓ₀ s ds)
      s.target)

/-- **`foldMidB`, counted.** -/
def foldMidB (s : WhirStateT) (ds : List WDesc) (lf : List E) (ch : E)
    (cs : List (ℕ × ℕ × Word)) : Counted Bool :=
  Steps.andThen (lenTest lf ℓ + lenTest s.folds (pre + ℓ) + 6)
    (decide (s.folds.length = pre + lf.length) && decide (lf.length < ℓ) &&
      decide (c.κ + pre + ℓ = μ)) (do
    let Λ ← listedOC i cs (2 ^ (c.κ + c.R))
    Steps.violC c Λ (ℓ - (lf.length + 1)) (foldsNC (lf ++ [ch]) (laneOIC i cs))
      (fun r ↦ runWC bc bρ ℓ₀ s ds (ch :: r)) (polyEval s.quad ch))

/-- **`afterFoldB`, counted.** -/
def afterFoldB (r : WhirStateT × List E) (ds : List WDesc) (cs : List (ℕ × ℕ × Word)) :
    Counted Bool :=
  Steps.andC (Steps.andC (Steps.foldInvB μ ℓ₀ bc bρ i c ℓ pre r.1 ds r.2 cs)
      (Steps.shapeOKB i (c.κ + c.R) (wdOf i ℓ) cs))
    (priced (lenTest r.2 ℓ) (decide (r.2.length = ℓ)))

/-- **`midCB`, counted.** -/
def midCB (r : WhirStateT × List E) (ds : List WDesc) (cs : List (ℕ × ℕ × Word)) :
    Counted Bool := do
  let e ← Counted.getLast? cs
  match e with
  | some (ht, wd, _) =>
    Steps.andThen (ℓ' + 6) (decide (ht = c'.κ + c'.R) && decide (wd = 3 * 2 ^ ℓ')) (do
      let cs' ← priced (cs.length + 1) cs.dropLast
      Steps.afterFoldB μ ℓ₀ bc bρ i c ℓ pre r ds cs')
  | none => step false

/-- **`oodCB`, counted.** -/
def oodCB (r : WhirStateT × List E) (ds : List WDesc) (z : List E) (cs : List (ℕ × ℕ × Word)) :
    Counted Bool :=
  Steps.andC (Steps.andC (Steps.midCB μ ℓ₀ bc bρ i c c' ℓ ℓ' pre r ds cs)
      (priced (lenTest z c.κ) (decide (z.length = c.κ)))) (do
    let Λ ← listedOC (i + 1) cs (2 ^ (c'.κ + c'.R))
    Steps.oodSepC c' Λ ℓ' (laneOIC (i + 1) cs) z)

/-- **`glueCB`, counted.** -/
def glueCB (r : WhirStateT × List E) (ds : List WDesc) (z : List E) (y : E) (hy : List E)
    (g : List ℕ × E × List (List K)) (cs : List (ℕ × ℕ × Word)) : Counted Bool :=
  Steps.andC (Steps.andC (Steps.quadOKB hy y) (Steps.oodCB μ ℓ₀ bc bρ i c c' ℓ ℓ' pre r ds z cs))
    (do
    let Λ ← listedOC (i + 1) cs (2 ^ (c'.κ + c'.R))
    let st ← Steps.gluePriced r.1 (glueMid μ i r z y hy g.1 g.2.1 g.2.2 [])
    Steps.violC c' Λ ℓ' (laneOIC (i + 1) cs) (runWC bc bρ ℓ₀ st (Steps.midDescs μ r ds z g))
      st.target)

/-- **`glueFinCB`, counted.** -/
def glueFinCB (r : WhirStateT × List E) (ds : List WDesc) (res : List E)
    (g : List ℕ × E × List (List K)) (cs : List (ℕ × ℕ × Word)) : Counted Bool :=
  Steps.andC (Steps.andThen (r.1.folds.length + μ + 4 + lenTest res (2 ^ (μ - r.1.folds.length)))
      (decide (res.length = 2 ^ (μ - r.1.folds.length)))
        (Steps.afterFoldB μ ℓ₀ bc bρ i c ℓ pre r ds cs)) (do
    let st ← Steps.gluePriced r.1 (glueFin μ i r g.1 g.2.1 g.2.2 [])
    let v ← Counted.sumCube c.κ fun x ↦ do
      let p ← priced (c.κ + 1) (bitsL x)
      let a ← runWC bc bρ ℓ₀ st (Steps.finDescs μ r ds g) p
      let j ← priced (2 * c.κ + 1) (bitsToNat x)
      let b ← Counted.getD res j 0
      priced 2 (a * b)
    step (decide (v ≠ st.target)))

variable (s : WhirStateT) (ds : List WDesc) (res : List E)

/-- **`tailMidB`, counted.** -/
def tailMidB (τ : List E) (n : ℕ) (ch : E) (quad : List E) : Counted Bool :=
  Steps.andThen (τ.length + n + 5 + lenTest res (2 ^ (τ.length + 1 + n)))
    (decide (res.length = 2 ^ (τ.length + 1 + n))) (do
    let v ← wClaimSumC (m := n) (κ := 0) (fun r ↦ runWC bc bρ ℓ₀ s ds ((τ ++ [ch]) ++ r))
      (fun u (_ : Fin 0 → Bool) ↦ do
        let j ← priced (2 * n + 1) (bitsToNat u)
        tailFoldC (τ ++ [ch]) res j)
    step (decide (v ≠ polyEval quad ch)))

/-- **`whirPreWithB`, counted**, the stack's candidates from the counted source `pc`. -/
def whirPreWithB (R : ℕ) (t : E) (pc : Word → Counted (List (Column μ)))
    (cs : List (ℕ × ℕ × Word)) : Counted Bool :=
  Steps.andC (Steps.shapeOKB 0 (μ - EndToEnd.laneBits + R) (2 ^ EndToEnd.laneBits) cs) (do
    tick (cs.length + 1)
    let qs ← pc (wordOf cs 0)
    Counted.all qs fun q ↦ notC (stackHoldsC μ bc bρ t q))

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
  | n + 1 => Steps.bindB CProgram.readScalar (Steps.readInvB I) fun _ ↦
      Steps.bindB (CProgram.readScalars n) (readNInvB I n) fun _ ↦ Steps.noneB

/-- **`roundPolyInvB`, counted.** -/
def roundPolyInvB (I : CInvB) : List Ev → List Ev → Counted Bool :=
  Steps.bindB CProgram.readScalar (Steps.readInvB I) fun _ ↦
    Steps.bindB (CProgram.readScalars 1) (Steps.readNInvB I 1) fun _ ↦ Steps.noneB

/-- **`oneInvB`, counted.** -/
def oneInvB (I : CInvB) : List Ev → List Ev → Counted Bool :=
  Steps.oneB fun h ↦ do
    let cs ← priced (h.length + 1) (commits h)
    I cs

variable (μ ℓ₀ : ℕ) (bc : List (SDesc × E)) (bρ : E)

/-- **`foldRoundsB`, counted.** -/
def foldRoundsB (i : ℕ) (c : Params.Cert) (ℓ pre : ℕ) (X : CInvB) (ds : List WDesc) :
    ℕ → WhirStateT → List E → List Ev → List Ev → Counted Bool
  | 0, _, _ => Steps.noneB
  | n + 1, s, lf =>
    Steps.bindB CProgram.sampleChallenge
      (Steps.sampleB fun ch h ↦ do
        let cs ← priced (h.length + 1) (commits h)
        Steps.andC (Steps.andC (Steps.foldMidB μ ℓ₀ bc bρ i c ℓ pre s ds lf ch cs) (X cs))
          (priced (lenTest lf ℓ + 2) (decide (lf.length + (n + 1) = ℓ)))) fun ch ↦
    Steps.bindB (CV.sumcheckRoundPolyC 3 (polyEval s.quad ch) none)
      (Steps.roundPolyInvB fun cs ↦
        Steps.andC (Steps.andC (Steps.foldMidB μ ℓ₀ bc bρ i c ℓ pre s ds lf ch cs) (X cs))
          (priced (lenTest lf ℓ + 2) (decide (lf.length + (n + 1) = ℓ)))) fun quad ↦
    foldRoundsB i c ℓ pre X ds n
      { s with target := polyEval s.quad ch, quad := quad, folds := s.folds ++ [ch] } (lf ++ [ch])

/-- **`tailB`, counted.** -/
def tailB (s : WhirStateT) (ds : List WDesc) (res : List E) :
    ℕ → List E → E → List E → List Ev → List Ev → Counted Bool
  | 0, _, _, _ => Steps.noneB
  | n + 1, τ, _, quad =>
    Steps.bindB CProgram.sampleChallenge
      (Steps.sampleB fun ch _ ↦ Steps.tailMidB ℓ₀ bc bρ s ds res τ n ch quad) fun ch ↦
    Steps.iteE 1 (n = 0) Steps.noneB
      (Steps.bindB (CV.sumcheckRoundPolyC 3 (polyEval quad ch) none)
        (Steps.roundPolyInvB fun _ ↦ Steps.tailMidB ℓ₀ bc bρ s ds res τ n ch quad) fun quad' ↦
      Steps.bindB (CV.tailRoundsTC n (polyEval quad ch) quad')
        (tailB s ds res n (τ ++ [ch]) (polyEval quad ch) quad') fun _ ↦ Steps.noneB)

section Level

variable (i : ℕ) (c c' : Params.Cert) (level next : Whir.Level) (pre : ℕ)

/-- **`midQueryB`, counted.** -/
def midQueryB (K : WhirStateT → List WDesc → List Ev → List Ev → Counted Bool)
    (r : WhirStateT × List E) (ds : List WDesc) (z : List E) (y : E) (hy : List E) :
    List Ev → List Ev → Counted Bool :=
  Steps.bindB (CV.queryFragC (μ - r.1.folds.length + level.logInvRate) level.queries i)
    (Steps.noMoveB (CV.queryFragC (μ - r.1.folds.length + level.logInvRate) level.queries i)
      fun g h ↦ do
        let cs ← priced (h.length + 1) (commits h)
        Steps.glueCB μ ℓ₀ bc bρ i c c' level.fold next.fold pre r ds z y hy g cs) fun g ↦
  Steps.bindB (CV.sumcheckRoundPolyC 3 (enfOf i r.2 g.1 g.2.1 g.2.2) none)
    (Steps.roundPolyInvB (Steps.glueCB μ ℓ₀ bc bρ i c c' level.fold next.fold pre r ds z y hy g))
    fun hq ↦
  K (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq) (Steps.midDescs μ r ds z g)

/-- **`midTailB`, counted.** -/
def midTailB (K : WhirStateT → List WDesc → List Ev → List Ev → Counted Bool)
    (r : WhirStateT × List E) (ds : List WDesc) : List Ev → List Ev → Counted Bool :=
  Steps.bindB (CProgram.readCommitment (μ - r.1.folds.length - next.fold + next.logInvRate)
      (3 * 2 ^ next.fold))
    (Steps.oneInvB (Steps.midCB μ ℓ₀ bc bρ i c c' level.fold next.fold pre r ds)) fun _ ↦
  Steps.bindB (CProgram.sampleChallenges (μ - r.1.folds.length))
    (Steps.noMoveB (CProgram.sampleChallenges (μ - r.1.folds.length)) fun z h ↦ do
      let cs ← priced (h.length + 1) (commits h)
      Steps.oodCB μ ℓ₀ bc bρ i c c' level.fold next.fold pre r ds z cs) fun z ↦
  Steps.bindB CProgram.readScalar
    (Steps.readInvB (Steps.oodCB μ ℓ₀ bc bρ i c c' level.fold next.fold pre r ds z)) fun y ↦
  Steps.bindB (CV.sumcheckRoundPolyC 3 y none)
    (Steps.roundPolyInvB (Steps.oodCB μ ℓ₀ bc bρ i c c' level.fold next.fold pre r ds z))
    fun hy ↦
  Steps.bindB (CProgram.grindProofOfWork Whir.queryGrindingBits)
    (Steps.oneInvB fun cs ↦
      Steps.andC (Steps.quadOKB hy y) (Steps.oodCB μ ℓ₀ bc bρ i c c' level.fold next.fold pre r ds
        z cs))
    fun _ ↦
  Steps.midQueryB μ ℓ₀ bc bρ i c c' level next pre K r ds z y hy

/-- **`midB`, counted.** -/
def midB (K : WhirStateT → List WDesc → List Ev → List Ev → Counted Bool) (s : WhirStateT)
    (ds : List WDesc) : List Ev → List Ev → Counted Bool :=
  Steps.bindB (CV.foldRoundsTC level.fold s [])
    (Steps.foldRoundsB μ ℓ₀ bc bρ i c level.fold pre
      (Steps.shapeOKB i (c.κ + c.R) (wdOf i level.fold)) ds level.fold s []) fun r ↦
  Steps.midTailB μ ℓ₀ bc bρ i c c' level next pre K r ds

/-- **`finQueryB`, counted.** -/
def finQueryB (r : WhirStateT × List E) (ds : List WDesc) (res : List E) :
    List Ev → List Ev → Counted Bool :=
  Steps.bindB (CV.queryFragC (μ - r.1.folds.length + level.logInvRate) level.queries i)
    (Steps.noMoveB (CV.queryFragC (μ - r.1.folds.length + level.logInvRate) level.queries i)
      fun g h ↦ do
        let cs ← priced (h.length + 1) (commits h)
        Steps.glueFinCB μ ℓ₀ bc bρ i c level.fold pre r ds res g cs) fun g ↦
  Steps.bindB (CV.sumcheckRoundPolyC 3 (enfOf i r.2 g.1 g.2.1 g.2.2) none)
    (Steps.roundPolyInvB (Steps.glueFinCB μ ℓ₀ bc bρ i c level.fold pre r ds res g)) fun hq ↦
  Steps.bindB (CV.tailRoundsTC (μ - r.1.folds.length) (glueFin μ i r g.1 g.2.1 g.2.2 hq).target
      (glueFin μ i r g.1 g.2.1 g.2.2 hq).quad)
    (Steps.tailB ℓ₀ bc bρ (glueFin μ i r g.1 g.2.1 g.2.2 hq) (Steps.finDescs μ r ds g) res
      (μ - r.1.folds.length) [] (glueFin μ i r g.1 g.2.1 g.2.2 hq).target
      (glueFin μ i r g.1 g.2.1 g.2.2 hq).quad) fun _ ↦
    Steps.noneB

/-- **`finTailB`, counted.** -/
def finTailB (r : WhirStateT × List E) (ds : List WDesc) : List Ev → List Ev → Counted Bool :=
  Steps.bindB (CProgram.readScalars (2 ^ (μ - r.1.folds.length)))
    (Steps.readNInvB (Steps.afterFoldB μ ℓ₀ bc bρ i c level.fold pre r ds)
      (2 ^ (μ - r.1.folds.length)))
    fun res ↦
  Steps.bindB (CProgram.grindProofOfWork Whir.queryGrindingBits)
    (Steps.oneInvB fun cs ↦ Steps.andThen
      (r.1.folds.length + μ + 4 + lenTest res (2 ^ (μ - r.1.folds.length)))
      (decide (res.length = 2 ^ (μ - r.1.folds.length)))
      (Steps.afterFoldB μ ℓ₀ bc bρ i c level.fold pre r ds cs)) fun _ ↦
  Steps.finQueryB μ ℓ₀ bc bρ i c level pre r ds res

/-- **`finB`, counted.** -/
def finB (s : WhirStateT) (ds : List WDesc) : List Ev → List Ev → Counted Bool :=
  Steps.bindB (CV.foldRoundsTC level.fold s [])
    (Steps.foldRoundsB μ ℓ₀ bc bρ i c level.fold pre
      (Steps.shapeOKB i (c.κ + c.R) (wdOf i level.fold)) ds level.fold s []) fun r ↦
  Steps.finTailB μ ℓ₀ bc bρ i c level pre r ds

end Level

/-- **`levelsB`, counted.** -/
def levelsB (cert : ℕ → Params.Cert) :
    List Whir.Level → ℕ → ℕ → WhirStateT → List WDesc → List Ev → List Ev → Counted Bool
  | [], _, _, _, _ => Steps.noneB
  | [level], i, pre, s, ds => Steps.finB μ ℓ₀ bc bρ i (cert i) level pre s ds
  | level :: next :: rest, i, pre, s, ds =>
    Steps.midB μ ℓ₀ bc bρ i (cert i) (cert (i + 1)) level next pre
      (fun s' ds' ↦ levelsB cert (next :: rest) (i + 1) (pre + level.fold) s' ds') s ds

/-- **The batched value** (`batchedT`), counted: the powers of `ρ` and the inner product with the
claims' values. -/
def batchedTC (claims : List (SDesc × E)) (ρ : E) : Counted E :=
  priced (3 * claims.length + 2) (dot (powers ρ claims.length) (claims.map (·.2)))

/-- **`whirB`, counted.** -/
def whirB (R : ℕ) (t : E) : List Ev → List Ev → Counted Bool := fun h₀ l ↦ do
  tick 1
  match Whir.ladder μ R with
  | some (level :: rest) =>
    Steps.bindB (CV.sumcheckRoundPolyC 3 t none)
      (Steps.roundPolyInvB (Steps.whirPreWithB μ bc bρ R t (Steps.candList μ R)))
      (fun quad ↦ Steps.levelsB μ laneBits bc bρ (Params.certOf μ R) (level :: rest) 0 0
        ⟨t, quad, [], []⟩ []) h₀ l
  | _ => step false

/-- **`stackedWithB`, counted.** -/
def stackedWithB (R : ℕ) (claims : List (SDesc × E)) (pc : Word → Counted (List (Column μ)))
    (tail : E → List Ev → List Ev → Counted Bool) : List Ev → List Ev → Counted Bool :=
  Steps.bindB CProgram.sampleChallenge
    (Steps.sampleB fun ρ h ↦ do
      let cs ← priced (h.length + 1) (commits h)
      let t ← Steps.batchedTC claims ρ
      Steps.whirPreWithB μ claims ρ R t pc cs) tail

/-! ## Prices -/

/-- **A stack claim's weight** at a point of at most `P` coordinates, at most `64` Frobenius
coefficients. -/
def sdescPrice (P : ℕ) : ℕ := 10 * P + 20 + 64 * (5 * P + 5)

/-- **The batched weight** of at most `C` claims at a point of at most `P` coordinates. -/
def batchedPrice (C P : ℕ) : ℕ := C + 1 + (C * (sdescPrice P + 1) + 1) + (2 * C + 1)

/-- **A running weight** of at most `C` claims and `D` glued claims, at a point whose coordinates
and the state's folds are at most `P`; a glued weight induced on at most `30` coordinates by at
most `256` queries. -/
def runWPrice (C D P : ℕ) : ℕ :=
  P + 2 + batchedPrice C P + (D * (P + 2 + inducedPrice 30 256 P + 2 + 1) + 1)

/-- **The running weight at every point the doom evaluates it**: at most `551` claims, `16` glued
claims, `48` folds and `35` coordinates. -/
@[irreducible] def whirWPrice : ℕ := runWPrice 551 16 83

/-- **A stack claim on a candidate** of at most `2^30` positions, at most `551` claims. -/
def holdPrice : ℕ := 2 ^ 30 * (31 + batchedPrice 551 83 + 3 + 1) + 1 + 1

/-- **`GlueFinC`'s sum**: the state glued, and per point of at most `2^28` the running weight and
the residual's entry, of at most `2^30`. -/
def glueSumPrice : ℕ := 56 + (2 ^ 28 * (29 + whirWPrice + 57 + (2 ^ 30 + 1) + 2 + 1) + 1) + 1

/-- **`TailMid`**: the residual's length tested, the claim's sum over at most `2^30` points, the
residual of at most `2^30` entries folded at each. -/
def tailClaimPrice : ℕ := wClaimPrice 30 0 whirWPrice (61 + 2 ^ 30 * (2 ^ 30 + 1 + 4)) + 2 ^ 30 + 40

/-- **The weights of the WHIR opening**: the stack claims on at most `2^12` candidates, the sums
of `GlueFinC` and `TailMid`. -/
def whirWeightPrice : ℕ := 2 ^ 12 * (holdPrice + 2) + glueSumPrice + tailClaimPrice

end
end Recursion.Steps

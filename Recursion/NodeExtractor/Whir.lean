/-
  Recursion.NodeExtractor.Whir

  The WHIR opening of the verifier, state-passing, with the glued claims and the stacked claims
  as data, and its equality with the run of the opening's program.
-/

module

public import Recursion.NodeExtractor.Moves
public import Recursion.NodeExtractor.Arith
public import LeanVM.Protocol.Whir.Sound.LevelMid
public import LeanVM.Protocol.Whir.Sound.LevelFinal
public import LeanVM.Protocol.Whir.Sound.Weights
public import RecursionStatement.Doom.Whir
public import Recursion.Extractor.Programs

/-!
# The WHIR opening, state-passing

leanVM's WHIR opening with a threaded running claim (`verifyWhirT`, `whirLevelsT`) holds functions
in its state: every glued claim's weight (`GluedClaim.weightAt`) and the stacked claims' weights
(`StackClaim`). Here they are data:

* `WeightD`: a glued claim's weight, the out-of-domain point's equality weight (`ood`) or a query
  group's induced weight (`induced`); `GluedD`, `WhirD` the glued claim and the state;
  `WhirD.toT` the state they stand for;
* `StackD`: a stacked claim, ring switching's (`ring`: the selector of its placement times
  `ringWeight` at its point and coefficients) or a column's (`column`: the equality weight at its
  point on the stack); `StackD.toT` the claim it stands for; `batchedTD`, `batchedWD` the claims
  batched at `ρ`.

The opening: `foldRoundsS`, `tailRoundsS`, `glueTD`, the moves of a level after its fold rounds
(`midStepS`, `finStepS`), the last level's finish (`finFinishS`, the terminal check by `runWD`),
the levels (`levelsS`) and the opening (`whirS`). The levels return every level's fold challenges
and the residual, what the extractor's backward pass reads (`WhirOut`).

Each is the run without history of its program (`vrun_foldRoundsT`, `vrun_midStep`,
`vrun_finStep`, `vrun_tailRoundsT`, `vrun_finFinish`, `vrun_whirLevelsT`, `vrun_verifyWhirT`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open VerifierProgram

@[expose] public section

/-! ## The glued claims and the state as data -/

/-- **A glued claim's weight**: the out-of-domain point's equality weight, or a query group's
induced weight at its message log, positions and weights. -/
inductive WeightD where
  /-- `eqEval point`. -/
  | ood (point : List E)
  /-- `inducedWeight messageLog queries queryWeights`. -/
  | induced (messageLog : ℕ) (queries : List ℕ) (queryWeights : List E)

/-- The weight's value at a point (`inducedWeightD` is `inducedWeight`). -/
def WeightD.eval : WeightD → List E → E
  | .ood point, x => eqEval point x
  | .induced messageLog queries queryWeights, x => inducedWeightD messageLog queries queryWeights x

/-- **A glued claim**, its weight as data. -/
structure GluedD where
  /-- The power of the level's `λ` it was glued with. -/
  scalar : E
  /-- How many fold challenges preceded the level. -/
  foldStart : ℕ
  /-- Its weight. -/
  weight : WeightD

/-- The glued claim it stands for. -/
def GluedD.toT (c : GluedD) : GluedClaim := ⟨c.scalar, c.foldStart, c.weight.eval⟩

/-- **The opening's running state**, the glued claims as data. -/
structure WhirD where
  /-- The running claim. -/
  target : E
  /-- The running quadratic. -/
  quad : List E
  /-- Every fold challenge so far. -/
  folds : List E
  /-- The glued claims so far. -/
  glued : List GluedD

/-- The state it stands for. -/
def WhirD.toT (d : WhirD) : WhirStateT := ⟨d.target, d.quad, d.folds, d.glued.map GluedD.toT⟩

@[simp] theorem WhirD.toT_target (d : WhirD) : d.toT.target = d.target := rfl
@[simp] theorem WhirD.toT_quad (d : WhirD) : d.toT.quad = d.quad := rfl
@[simp] theorem WhirD.toT_folds (d : WhirD) : d.toT.folds = d.folds := rfl
@[simp] theorem WhirD.toT_glued (d : WhirD) : d.toT.glued = d.glued.map GluedD.toT := rfl

/-! ## The stacked claims as data -/

/-- **A claim of the stacked opening**: ring switching's, on `q_keccak`'s placement, with its
point, the map's Frobenius coefficients and its value; or a column's, its point on the stack and
its value. -/
inductive StackD where
  /-- `ringSwitchClaim`. -/
  | ring (placement : Placement) (point coefficients : List E) (target : E)
  /-- A column's claim on the stack. -/
  | column (point : List E) (value : E)

/-- The claim's weight at a point. -/
def StackD.weight : StackD → List E → E
  | .ring placement point coefficients _, x =>
    let selector := placement.eqAbove x
    let weight := ringWeightD point (x.take placement.variableCount) coefficients
    selector * weight
  | .column point _, x => eqEval point x

/-- The claim's value. -/
def StackD.value : StackD → E
  | .ring _ _ _ target => target
  | .column _ value => value

/-- The claim it stands for. -/
def StackD.toT (c : StackD) : StackClaim := (c.weight, c.value)

/-- **The claims batched at `ρ`: the value.** -/
def batchedTD (cs : List StackD) (ρ : E) : E := dot (powers ρ cs.length) (cs.map StackD.value)

/-- **The claims batched at `ρ`: the weight** at a point. -/
def batchedWD (cs : List StackD) (ρ : E) (x : List E) : E :=
  dot (powers ρ cs.length) (cs.map fun c ↦ c.weight x)

theorem batchedTD_eq (cs : List StackD) (ρ : E) :
    batchedTD cs ρ = Doom.batchedT (cs.map StackD.toT) ρ := by
  simp only [batchedTD, Doom.batchedT, List.length_map, List.map_map]
  rfl

theorem batchedWD_eq (cs : List StackD) (ρ : E) :
    batchedWD cs ρ = Doom.batchedW (cs.map StackD.toT) ρ := by
  funext x
  simp only [batchedWD, Doom.batchedW, List.length_map, List.map_map]
  rfl

/-! ## The fold rounds and the tail rounds -/

/-- **A level's fold rounds** (`foldRoundsT`): sample, fold the running claim, read the next
quadratic; the state and the level's own challenges. -/
def foldRoundsS : ℕ → WhirD → List E → VerifierProgramState →
    Option ((WhirD × List E) × VerifierProgramState)
  | 0, d, lf, s => some ((d, lf), s)
  | n + 1, d, lf, s =>
    match sampleS s with
    | (c, s1) =>
      match roundPlainS 3 (polyEval d.quad c) s1 with
      | some (quad, s2) =>
        foldRoundsS n { d with target := polyEval d.quad c, quad := quad, folds := d.folds ++ [c] }
          (lf ++ [c]) s2
      | none => none

/-- **The last level's tail rounds** (`tailRoundsT`): sample, fold, and read the next quadratic
unless it is the last round; the tail challenges and the final running claim. -/
def tailRoundsS : ℕ → E → List E → VerifierProgramState →
    Option ((List E × E) × VerifierProgramState)
  | 0, target, _, s => some (([], target), s)
  | n + 1, _, quad, s =>
    match sampleS s with
    | (c, s1) =>
      if n = 0 then some (([c], polyEval quad c), s1)
      else
        match roundPlainS 3 (polyEval quad c) s1 with
        | some (quad', s2) =>
          (tailRoundsS n (polyEval quad c) quad' s2).map fun r ↦ ((c :: r.1.1, r.1.2), r.2)
        | none => none

/-- **A level's pending claims glued** with powers of `λ` (`glueT`): each claim's value, intro
polynomial and weight. -/
def glueTD (lam : E) (d : WhirD) (pending : List (E × List E × WeightD)) : WhirD :=
  (pending.foldl (fun (acc : WhirD × E) (c : E × List E × WeightD) ↦
    match acc, c with
    | (d, scalar), (value, intro, weight) =>
      ({ d with quad := List.zipWith (fun q i ↦ q + scalar * lam * i) d.quad intro,
                target := d.target + scalar * lam * value,
                glued := d.glued ++ [⟨scalar * lam, d.folds.length, weight⟩] },
        scalar * lam)) (d, 1)).1

/-! ## A level after its fold rounds -/

/-- **A level with a next commitment, after its fold rounds** (`midStep`), `len` fold challenges so
far and `lf` the level's: the next root, the out-of-domain point, answer and intro polynomial, the
proof of work, the positions, `λ`, the rows and the query intro polynomial. -/
def midStepS (H : Bytes → Option Digest) (μ i : ℕ) (level next : Whir.Level) (len : ℕ)
    (lf : List E) (s : VerifierProgramState) : Option (MidValues × VerifierProgramState) :=
  match commitS (μ - len - next.fold + next.logInvRate) (3 * 2 ^ next.fold) s with
  | none => none
  | some s1 =>
    match sampleNS (μ - len) s1 with
    | (z, s2) =>
      match readS s2 with
      | none => none
      | some (y, s3) =>
        match roundPlainS 3 y s3 with
        | none => none
        | some (hy, s4) =>
          match grindS Whir.queryGrindingBits s4 with
          | none => none
          | some s5 =>
            match sampleQueriesS (μ - len + level.logInvRate) level.queries level.queries s5 with
            | (qs, s6) =>
              match sampleS s6 with
              | (lam, s7) =>
                match queryS H i qs s7 with
                | none => none
                | some (rows, s8) =>
                  (roundPlainS 3 (enfOf i lf qs lam rows) s8).map fun r ↦
                    (⟨z, y, hy, qs, lam, rows, r.1⟩, r.2)

/-- **The last level after its fold rounds, up to its query group** (`finStep`), `len` fold
challenges so far: the residual, the proof of work, the positions, `λ` and the rows. -/
def finStepS (H : Bytes → Option Digest) (μ i : ℕ) (level : Whir.Level) (len : ℕ)
    (s : VerifierProgramState) : Option (FinValues × VerifierProgramState) :=
  match readNS (2 ^ (μ - len)) s with
  | none => none
  | some (residual, s1) =>
    match grindS Whir.queryGrindingBits s1 with
    | none => none
    | some s2 =>
      match sampleQueriesS (μ - len + level.logInvRate) level.queries level.queries s2 with
      | (qs, s3) =>
        match sampleS s3 with
        | (lam, s4) => (queryS H i qs s4).map fun r ↦ (⟨residual, qs, lam, r.1⟩, r.2)

/-- **The state glued at the end of a level with a next commitment** (`glueMid`). -/
def glueMidD (μ i : ℕ) (d : WhirD) (lf : List E) (m : MidValues) : WhirD :=
  glueTD m.lam d [(m.y, m.hy, .ood m.z), (enfOf i lf m.qs m.lam m.rows, m.hq,
    .induced (μ - d.folds.length) m.qs (powers m.lam m.qs.length))]

/-- **The state glued at the last level** (`glueFin`). -/
def glueFinD (μ i : ℕ) (d : WhirD) (lf : List E) (qs : List ℕ) (lam : E) (rows : List (List K))
    (hq : List E) : WhirD :=
  glueTD lam d [(enfOf i lf qs lam rows, hq,
    .induced (μ - d.folds.length) qs (powers lam qs.length))]

/-- The point rotated by `j` (`rotL`). -/
def rotD (j : ℕ) (l : List E) : List E := l.drop j ++ l.take j

/-- **The running weight at the terminal point** (`runW`): the stacked claims' batched weight at
the rotated point, plus each glued claim's scalar times its weight. -/
def runWD (cs : List StackD) (ρ : E) (ℓ₀ : ℕ) (d : WhirD) (x : List E) : E :=
  d.glued.foldl (fun weight c ↦
      let w := c.weight.eval (d.folds.drop c.foldStart ++ x)
      weight + c.scalar * w)
    (batchedWD cs ρ (rotD ℓ₀ (d.folds ++ x)))

/-- **The last level's finish** (`finFinish`): the query intro polynomial, the tail rounds, and the
terminal check. -/
def finFinishS (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) (i : ℕ) (d : WhirD) (lf : List E)
    (f : FinValues) (s : VerifierProgramState) : Option VerifierProgramState :=
  match roundPlainS 3 (enfOf i lf f.qs f.lam f.rows) s with
  | none => none
  | some (hq, s1) =>
    match tailRoundsS (μ - d.folds.length) (glueFinD μ i d lf f.qs f.lam f.rows hq).target
        (glueFinD μ i d lf f.qs f.lam f.rows hq).quad s1 with
    | none => none
    | some ((tail, target), s2) =>
      let weight := runWD cs ρ ℓ₀ (glueFinD μ i d lf f.qs f.lam f.rows hq) tail
      let residual := multilinearEval f.residual tail
      if weight * residual = target then some s2 else none

/-! ## The levels -/

/-- **What the opening gives the backward pass**: every level's fold challenges and the
residual. -/
structure WhirOut where
  /-- The fold challenges of every level. -/
  folds : List (List E)
  /-- The residual. -/
  residual : List E

/-- **The last level** from the state `d`: its fold rounds, its moves up to the query group and
its finish; its fold challenges and the residual. -/
def levelFinS (H : Bytes → Option Digest) (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) (i : ℕ)
    (level : Whir.Level) (d : WhirD) (s : VerifierProgramState) :
    Option (WhirOut × VerifierProgramState) :=
  match foldRoundsS level.fold d [] s with
  | none => none
  | some ((d1, lf), s1) =>
    match finStepS H μ i level d1.folds.length s1 with
    | none => none
    | some (f, s2) =>
      (finFinishS μ ℓ₀ cs ρ i d1 lf f s2).map fun s3 ↦ (⟨[lf], f.residual⟩, s3)

/-- **A level with a next commitment** from the state `d`: its fold rounds and its moves; its fold
challenges and the state glued for the next level. -/
def levelMidS (H : Bytes → Option Digest) (μ i : ℕ) (level next : Whir.Level) (d : WhirD)
    (s : VerifierProgramState) : Option ((List E × WhirD) × VerifierProgramState) :=
  match foldRoundsS level.fold d [] s with
  | none => none
  | some ((d1, lf), s1) =>
    (midStepS H μ i level next d1.folds.length lf s1).map fun r ↦ ((lf, glueMidD μ i d1 lf r.1), r.2)

/-- **The levels of the opening from level `i`** (`whirLevelsT`). -/
def levelsS (H : Bytes → Option Digest) (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) :
    ℕ → List Whir.Level → WhirD → VerifierProgramState → Option (WhirOut × VerifierProgramState)
  | _, [], _, _ => none
  | i, [level], d, s => levelFinS H μ ℓ₀ cs ρ i level d s
  | i, level :: next :: rest, d, s =>
    match levelMidS H μ i level next d s with
    | none => none
    | some ((lf, d2), s2) =>
      (levelsS H μ ℓ₀ cs ρ (i + 1) (next :: rest) d2 s2).map fun r ↦
        (⟨lf :: r.1.folds, r.1.residual⟩, r.2)

/-- **The WHIR opening** of a stack of `2^μ` rows at the rate exponent `R`, for the stacked claims
`cs` batched at `ρ` (`verifyWhirT`): the ladder, the first round polynomial, the levels. -/
def whirS (H : Bytes → Option Digest) (μ R : ℕ) (cs : List StackD) (ρ : E)
    (s : VerifierProgramState) : Option (WhirOut × VerifierProgramState) :=
  match Whir.ladder μ R with
  | none => none
  | some levels =>
    match roundPlainS 3 (batchedTD cs ρ) s with
    | none => none
    | some (quad, s1) =>
      levelsS H μ ((levels.head?.map (·.fold)).getD 0) cs ρ 0 levels
        ⟨batchedTD cs ρ, quad, [], []⟩ s1

/-! ## The equalities -/

section Eq

variable (H : Bytes → Option Digest)

theorem vrun_foldRoundsT : ∀ (n : ℕ) (d : WhirD) (lf : List E) (s : VerifierProgramState),
    vrun H keccakPermAnswers (foldRoundsT n d.toT lf) s =
      (foldRoundsS n d lf s).map fun r ↦ ((r.1.1.toT, r.1.2), r.2)
  | 0, _, _, _ => rfl
  | n + 1, d, lf, s => by
    simp only [foldRoundsT, foldRoundsS, vrun_bind', vrun_sampleChallenge, Option.bind_some,
      vrun_sumcheckRoundPoly, roundPolyS, WhirD.toT_quad, WhirD.toT_folds, WhirD.toT_glued]
    cases roundPlainS 3 (polyEval d.quad (sampleS s).1) (sampleS s).2 with
    | none => rfl
    | some r =>
      exact vrun_foldRoundsT n ⟨polyEval d.quad (sampleS s).1, r.1, d.folds ++ [(sampleS s).1],
        d.glued⟩ _ r.2

theorem vrun_tailRoundsT : ∀ (n : ℕ) (target : E) (quad : List E) (s : VerifierProgramState),
    vrun H keccakPermAnswers (tailRoundsT n target quad) s = tailRoundsS n target quad s
  | 0, _, _, _ => rfl
  | n + 1, target, quad, s => by
    simp only [tailRoundsT, tailRoundsS, vrun_bind', vrun_sampleChallenge, Option.bind_some]
    split
    · rfl
    · simp only [vrun_bind', vrun_sumcheckRoundPoly, roundPolyS]
      cases roundPlainS 3 (polyEval quad (sampleS s).1) (sampleS s).2 with
      | none => rfl
      | some r =>
        simp only [Option.bind_some, vrun_tailRoundsT n]
        cases tailRoundsS n (polyEval quad (sampleS s).1) r.1 r.2 <;> rfl

theorem glueT_toT (lam : E) (d : WhirD) (pending : List (E × List E × WeightD)) :
    glueT lam d.toT (pending.map fun c ↦ (c.1, c.2.1, c.2.2.eval)) = (glueTD lam d pending).toT := by
  unfold glueT glueTD
  suffices h : ∀ (acc : WhirD × E),
      (List.foldl (fun (acc : WhirStateT × E) (x : E × List E × (List E → E)) ↦
          ({ acc.1 with quad := List.zipWith (fun q i ↦ q + acc.2 * lam * i) acc.1.quad x.2.1,
                         target := acc.1.target + acc.2 * lam * x.1,
                         glued := acc.1.glued ++ [⟨acc.2 * lam, acc.1.folds.length, x.2.2⟩] },
            acc.2 * lam))
        (acc.1.toT, acc.2) (pending.map fun c ↦ (c.1, c.2.1, c.2.2.eval))) =
        ((List.foldl (fun (acc : WhirD × E) (c : E × List E × WeightD) ↦
          match acc, c with
          | (d, scalar), (value, intro, weight) =>
            ({ d with quad := List.zipWith (fun q i ↦ q + scalar * lam * i) d.quad intro,
                      target := d.target + scalar * lam * value,
                      glued := d.glued ++ [⟨scalar * lam, d.folds.length, weight⟩] },
              scalar * lam)) acc pending).1.toT,
          (List.foldl (fun (acc : WhirD × E) (c : E × List E × WeightD) ↦
          match acc, c with
          | (d, scalar), (value, intro, weight) =>
            ({ d with quad := List.zipWith (fun q i ↦ q + scalar * lam * i) d.quad intro,
                      target := d.target + scalar * lam * value,
                      glued := d.glued ++ [⟨scalar * lam, d.folds.length, weight⟩] },
              scalar * lam)) acc pending).2) by
    exact congrArg Prod.fst (h (d, 1))
  induction pending with
  | nil => intro acc; rfl
  | cons c pending ih =>
    intro acc
    obtain ⟨d, scalar⟩ := acc
    obtain ⟨value, intro, weight⟩ := c
    simp only [List.map_cons, List.foldl_cons]
    rw [← ih]
    congr 2
    simp only [WhirD.toT, List.map_append, List.map_cons, List.map_nil]
    rfl

theorem glueMidD_eq (μ i : ℕ) (d : WhirD) (lf : List E) (m : MidValues) :
    glueMid μ i (d.toT, lf) m.z m.y m.hy m.qs m.lam m.rows m.hq = (glueMidD μ i d lf m).toT := by
  have hw : (fun x ↦ inducedWeightD (μ - d.folds.length) m.qs (powers m.lam m.qs.length) x) =
      fun x ↦ inducedWeight (μ - d.folds.length) m.qs (powers m.lam m.qs.length) x :=
    funext fun x ↦ inducedWeightD_eq _ _ _ x
  rw [glueMidD, ← glueT_toT]
  show _ = glueT m.lam d.toT [(m.y, m.hy, fun x ↦ eqEval m.z x), (enfOf i lf m.qs m.lam m.rows, m.hq,
    fun x ↦ inducedWeightD (μ - d.folds.length) m.qs (powers m.lam m.qs.length) x)]
  rw [hw]
  rfl

theorem glueFinD_eq (μ i : ℕ) (d : WhirD) (lf : List E) (qs : List ℕ) (lam : E)
    (rows : List (List K)) (hq : List E) :
    glueFin μ i (d.toT, lf) qs lam rows hq = (glueFinD μ i d lf qs lam rows hq).toT := by
  have hw : (fun x ↦ inducedWeightD (μ - d.folds.length) qs (powers lam qs.length) x) =
      fun x ↦ inducedWeight (μ - d.folds.length) qs (powers lam qs.length) x :=
    funext fun x ↦ inducedWeightD_eq _ _ _ x
  rw [glueFinD, ← glueT_toT]
  show _ = glueT lam d.toT [(enfOf i lf qs lam rows, hq,
    fun x ↦ inducedWeightD (μ - d.folds.length) qs (powers lam qs.length) x)]
  rw [hw]
  rfl

theorem runWD_eq (cs : List StackD) (ρ : E) (ℓ₀ : ℕ) (d : WhirD) (x : List E) :
    runW (Doom.batchedW (cs.map StackD.toT) ρ) ℓ₀ d.toT x = runWD cs ρ ℓ₀ d x := by
  rw [runW, runWD, ← batchedWD_eq]
  simp only [WhirD.toT, List.foldl_map]
  rfl

theorem vrun_midStep (μ i : ℕ) (level next : Whir.Level) (d : WhirD) (lf : List E)
    (s : VerifierProgramState) :
    vrun H keccakPermAnswers (midStep μ i level next (d.toT, lf)) s =
      midStepS H μ i level next d.folds.length lf s := by
  simp only [midStep, vrun_bind', vrun_readCommitment, vrun_sampleChallenges, vrun_readScalar,
    vrun_sumcheckRoundPoly, roundPolyS, vrun_grindProofOfWork, vrun_sampleQueries,
    vrun_sampleChallenge, vrun_queryOpenings, vrun_pure, midStepS, WhirD.toT_folds]
  repeat' split
  all_goals simp_all

theorem vrun_finStep (μ i : ℕ) (level : Whir.Level) (d : WhirD) (lf : List E)
    (s : VerifierProgramState) :
    vrun H keccakPermAnswers (finStep μ i level (d.toT, lf)) s =
      finStepS H μ i level d.folds.length s := by
  simp only [finStep, vrun_bind', vrun_readScalars, vrun_grindProofOfWork, vrun_sampleQueries,
    vrun_sampleChallenge, vrun_queryOpenings, vrun_pure, finStepS, WhirD.toT_folds]
  repeat' split
  all_goals simp_all

theorem vrun_finFinish (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) (i : ℕ) (d : WhirD) (lf : List E)
    (f : FinValues) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (finFinish μ ℓ₀ (Doom.batchedW (cs.map StackD.toT) ρ) i (d.toT, lf)
        f.residual f.qs f.lam f.rows) s =
      (finFinishS μ ℓ₀ cs ρ i d lf f s).map fun s' ↦ ((), s') := by
  simp only [finFinish, vrun_bind, vrun_sumcheckRoundPoly, roundPolyS, finFinishS,
    WhirD.toT_folds, glueFinD_eq, WhirD.toT_target, WhirD.toT_quad, vrun_tailRoundsT, runWD_eq,
    vrun_require]
  repeat' split
  all_goals simp_all

theorem vrun_whirLevelsT (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) :
    ∀ (i : ℕ) (levels : List Whir.Level) (d : WhirD) (s : VerifierProgramState),
      vrun H keccakPermAnswers
          (whirLevelsT μ ℓ₀ (Doom.batchedW (cs.map StackD.toT) ρ) i levels d.toT) s =
        (levelsS H μ ℓ₀ cs ρ i levels d s).map fun r ↦ ((), r.2)
  | _, [], _, _ => rfl
  | i, [level], d, s => by
    rw [whirLevels_fin, finProg]
    simp only [vrun_bind, vrun_foldRoundsT, levelsS, levelFinS]
    cases foldRoundsS level.fold d [] s with
    | none => rfl
    | some r1 =>
      obtain ⟨⟨d1, lf⟩, s1⟩ := r1
      simp only [Option.map_some, Option.bind_some]
      rw [finTail, ← vrun_finStep H μ i level d1 lf]
      have hf := Recursion.finTail_eq μ ℓ₀ (Doom.batchedW (cs.map StackD.toT) ρ) i level (d1.toT, lf)
      rw [finTail] at hf
      rw [hf, vrun_bind, vrun_finStep]
      cases finStepS H μ i level d1.folds.length s1 with
      | none => rfl
      | some r2 =>
        obtain ⟨f, s2⟩ := r2
        simp only [Option.bind_some]
        rw [vrun_finFinish]
        cases finFinishS μ ℓ₀ cs ρ i d1 lf f s2 <;> rfl
  | i, level :: next :: rest, d, s => by
    rw [whirLevels_mid, midProg]
    simp only [vrun_bind, vrun_foldRoundsT, levelsS, levelMidS]
    cases foldRoundsS level.fold d [] s with
    | none => rfl
    | some r1 =>
      obtain ⟨⟨d1, lf⟩, s1⟩ := r1
      simp only [Option.map_some, Option.bind_some]
      rw [Recursion.midTail_eq, vrun_bind, vrun_midStep]
      cases midStepS H μ i level next d1.folds.length lf s1 with
      | none => rfl
      | some r2 =>
        obtain ⟨m, s2⟩ := r2
        simp only [Option.bind_some]
        rw [glueMidD_eq, vrun_whirLevelsT μ ℓ₀ cs ρ (i + 1) (next :: rest)]
        simp only [Option.map_some]
        cases levelsS H μ ℓ₀ cs ρ (i + 1) (next :: rest) (glueMidD μ i d1 lf m) s2 <;> rfl

theorem vrun_verifyWhirT (μ R : ℕ) (cs : List StackD) (ρ : E) (s : VerifierProgramState) :
    vrun H keccakPermAnswers
        (verifyWhirT μ R (Doom.batchedT (cs.map StackD.toT) ρ) (Doom.batchedW (cs.map StackD.toT) ρ))
        s =
      (whirS H μ R cs ρ s).map fun r ↦ ((), r.2) := by
  rw [← batchedTD_eq]
  unfold verifyWhirT whirS
  rw [vrun_bind']
  rcases h : Whir.ladder μ R with _ | levels
  · rfl
  · simp only [Verifier.liftOption, vrun_ret, Option.bind_some, vrun_bind', vrun_sumcheckRoundPoly,
      roundPolyS]
    cases roundPlainS 3 (batchedTD cs ρ) s with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      exact vrun_whirLevelsT H μ _ cs ρ 0 levels ⟨batchedTD cs ρ, r.1, [], []⟩ r.2

end Eq

end
end Recursion.NodeExtractor

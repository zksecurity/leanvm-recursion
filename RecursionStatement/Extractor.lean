/-
  RecursionStatement.Extractor

  The extractor that follows the proof's later rounds and decodes from erasures: a computable
  function of the hash's answers, the list's index, the permutation's answers and the proof.
-/

module

public import RecursionStatement.Events
public import RecursionStatement.Doom.Whir
public import LeanVM.Protocol.Extraction.Defs

/-!
# The erasure-decoding extractor

The extractor for one proof (`extractE`) reads the list of hash inputs only through its index
`pre`: `pre d len` is the one listed input of `len` bytes with the digest `d`, and nothing when no
listed input of that length has the digest or more than one distinct listed input has it. For the
list `L` the index is leanVM's `preimage` of the pairs `(x, hash x)` of the listed `x`
(`listIndex`).

1. **The replay** (`replayHistory`). The seeded verifier runs on the proof with the hash answered
   through the index (`indexAnswers`: the hash's answer at the IV input, and at another input `x`
   the digest `d` of `x` when `pre d |x|` is `x`) and the permutation's answers. Every commitment
   records the word its root commits to through the index (`markedWord`): from the root downwards,
   a node's two children are the halves of its 64-byte preimage, a leaf is the words of its
   preimage of the leaf's width, and a column below a digest that the index does not answer holds
   the empty leaf. If the run does not accept there is no output.
2. **The opening's values** (`openingRun`). The history splits where the verifier has batched its
   claims on the stack (`openingFront`); from there the WHIR opening is followed level by level
   (`walkOpening`): the state and the fold challenges at the end of a level's fold rounds, and the
   values the level reads after them (`MidValues`, and `FinValues` at the last level).
3. **The backward pass** (`backward`). From the residual, at every level `i` from the last to the
   first: the encoding `enc` of the message held, the fold of the committed word with the level's
   fold challenges on its listed columns (`foldsN` of the lanes `laneO`), the listed columns where
   the two agree (`agreeingColumns`), and, if there are at least `2^κ_i` of them, every lane of the
   word interpolated on the `2^κ_i` first of them (`interpolate`: Lagrange interpolation on the
   columns' points, then leanVM's inverse transform `novelInv` on the first `2^κ_i` points, limb by
   limb). The lanes of level `i ≥ 1` joined, lane bits low, are the message of level `i - 1`
   (`joinLanes`); the lanes of level `0` are the stack, lane bits high (`stackOfLanes`).
4. **The run** of the stack: leanVM's `candidateExecutionIn` at the announced layout.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open VerifierProgram

@[expose] public section

/-! ## The list's index and the answers through it -/

/-- **The index of the list `L`**: at a digest and a length, the one listed input of that length
with that digest, if exactly one distinct listed input has them. -/
def listIndex (hash : Bytes → Option Digest) (L : List Bytes) : Digest → ℕ → Option Bytes :=
  Extraction.preimage (Extraction.answerPairs hash L)

/-- **The hash answered through the index `pre`**: the hash's answer at the IV input, and at
another input `x` the digest `d` of `x` when `pre d |x|` is `x`. -/
def indexAnswers (prog : LeanIsaProgram) (hash : Bytes → Option Digest)
    (pre : Digest → ℕ → Option Bytes) : Bytes → Option Digest := fun x ↦
  if x = ivInput prog then hash x
  else (hash x).bind fun d ↦ if pre d x.length = some x then some d else none

/-! ## The words through the index -/

/-- **The leaves under a digest**, inverted through the index `pre`: at height `0` the `w` words
of the digest's preimage of `8w` bytes; above, the leaves under the two halves of the digest's
preimage of `64` bytes. A digest the index does not answer has empty leaves below it. -/
def markedLeaves (pre : Digest → ℕ → Option Bytes) (w : ℕ) : ℕ → Digest → Array (List K)
  | 0, d => #[((pre d (8 * w)).map (Extraction.bytesWords w)).getD []]
  | h + 1, d =>
    match pre d 64 with
    | some x => markedLeaves pre w h (Extraction.splitNode x).1 ++
        markedLeaves pre w h (Extraction.splitNode x).2
    | none => Array.replicate (2 ^ (h + 1)) []

/-- **The word a root commits to through the index**: position `v` is leaf `v mod 2^height` of the
inverted tree, the empty leaf where the index answers no digest on the way down. -/
def markedWord (pre : Digest → ℕ → Option Bytes) (root : Digest) (height width : ℕ) : Word :=
  let leaves := markedLeaves pre width height root
  fun v ↦ leaves.getD (v % 2 ^ height) []

/-! ## The replay -/

section Replay

variable (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)
  (word : Digest → ℕ → ℕ → Word)

/-- **The compiled run with its history**, under the answers `H` and `F`, every commitment holding
the word `word root height width` of its root and every opening the rows it returned. `none` on
rejection or on a missing answer. -/
def xrunWith {α : Type} : VerifierProgram α → VerifierProgramState → List Ev →
    Option (α × VerifierProgramState × List Ev)
  | .ret a, s, h => some (a, s, h)
  | .fail, _, _ => none
  | .read k, s, h => match s.stream with
    | [] => none
    | x :: xs => (absorb (m := Option) F s.sponge x dsObserve).bind fun sp ↦
      xrunWith (k x) { s with sponge := sp, stream := xs } (h ++ [Ev.read x])
  | .sample k, s, h => (squeeze (m := Option) F s.sponge).bind fun r ↦
      xrunWith (k r.1) { s with sponge := r.2 } (h ++ [Ev.sample r.1])
  | .grind bits k, s, h => match s.stream with
    | [] => none
    | n :: xs => (absorb (m := Option) F s.sponge n dsPowNonce).bind fun sp ↦
      (squeeze (m := Option) F sp).bind fun r ↦
      if powOk bits r.1 then
        xrunWith k { s with sponge := r.2, stream := xs } (h ++ [Ev.grind bits])
      else none
  | .commit height width k, s, h => match s.stream with
    | x0 :: x1 :: xs => (absorb (m := Option) F s.sponge x0 dsObserve).bind fun sp0 ↦
      (absorb (m := Option) F sp0 x1 dsObserve).bind fun sp1 ↦
      match digestFromHalves (x0, x1) with
      | some root =>
        xrunWith k { s with sponge := sp1, stream := xs, roots := s.roots ++ [(root, height, width)] }
          (h ++ [Ev.commit height width (word root height width)])
      | none => none
    | _ => none
  | .query i ps k, s, h => match s.roots[i]?, s.openings with
    | some (root, height, width), phase :: rest =>
      match openPhaseWithHash H root height width ps phase with
      | some (some rows) => xrunWith (k rows) { s with openings := rest } (h ++ [Ev.query rows])
      | _ => none
    | _, _ => none

end Replay

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **The replay**: the history of the seeded verifier's run on the proof, with the hash answered
through the index `pre` and the permutation's answers `perm`, every committed word inverted through
the index; `none` unless the run accepts. -/
def replayHistory (hash : Bytes → Option Digest) (pre : Digest → ℕ → Option Bytes)
    (perm : KeccakState → Option KeccakState) (π : Proof) : Option (List Ev) :=
  match (seedOf prog input).run (m := Option) (indexAnswers prog hash pre) perm with
  | some seed =>
    match xrunWith (indexAnswers prog hash pre) perm (markedWord pre) (programOf prog input)
        ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] with
    | some (true, s, hist) => if s.stream.isEmpty && s.openings.isEmpty then some hist else none
    | _ => none
  | none => none

/-! ## The opening's values -/

/-- **The verifier up to the stacked opening's batching challenge**: the announced layout and rate,
the claims the opening batches, and the batching challenge. -/
def openingFront (bytecode : List K) (publicInput : Digest) :
    VerifierProgram ((Layout × ℕ) × List StackClaim × E) := do
  let (layout, logInverseRate) ← readAnnouncedSizes bytecode
  commitStack layout.stackLog logInverseRate
  let bus ← verifyBusBalance computedBytecodeValue layout
  let claims ← tablePhaseClaims layout bus
  let publicClaims ← publicInputPhase layout publicInput
  let claims := claims ++ publicClaims
  let (claims, keccakPoint, keccakSlices) ← keccakPhaseClaims layout claims
  let (ringTarget, ringWeight) ← ringSwitch keccakPoint keccakSlices
  let ρ ← VerifierProgram.sampleChallenge
  return ((layout, logInverseRate),
    ringSwitchClaim layout ringTarget ringWeight :: claims.map (·.stackClaim layout), ρ)

/-- **What a level with a next commitment reads after its fold rounds**: the out-of-domain point,
the answer and its intro polynomial, the positions, the challenge `λ`, the opened rows and the
query intro polynomial. -/
structure MidValues where
  /-- The out-of-domain point. -/
  z : List E
  /-- The out-of-domain answer. -/
  y : E
  /-- The answer's intro polynomial. -/
  hy : List E
  /-- The query positions. -/
  qs : List ℕ
  /-- The query combination challenge `λ`. -/
  lam : E
  /-- The opened rows. -/
  rows : List (List K)
  /-- The query intro polynomial. -/
  hq : List E

/-- **What the last level reads after its fold rounds**, up to its query group: the residual, the
positions, the challenge `λ` and the opened rows. -/
structure FinValues where
  /-- The residual message. -/
  residual : List E
  /-- The query positions. -/
  qs : List ℕ
  /-- The query combination challenge `λ`. -/
  lam : E
  /-- The opened rows. -/
  rows : List (List K)

/-- The moves of a level with a next commitment after its fold rounds, up to the next level. -/
def midStep (μ i : ℕ) (level next : Whir.Level) (r : WhirStateT × List E) :
    VerifierProgram MidValues := do
  readCommitment (μ - r.1.folds.length - next.fold + next.logInvRate) (3 * 2 ^ next.fold)
  let z ← sampleChallenges (μ - r.1.folds.length)
  let y ← readScalar
  let hy ← sumcheckRoundPoly 3 y none
  grindProofOfWork Whir.queryGrindingBits
  let qs ← sampleQueries (μ - r.1.folds.length + level.logInvRate) level.queries
  let lam ← VerifierProgram.sampleChallenge
  let rows ← queryOpenings i qs
  let hq ← sumcheckRoundPoly 3 (enfOf i r.2 qs lam rows) none
  return ⟨z, y, hy, qs, lam, rows, hq⟩

/-- The moves of the last level after its fold rounds, up to its query group. -/
def finStep (μ i : ℕ) (level : Whir.Level) (r : WhirStateT × List E) :
    VerifierProgram FinValues := do
  let residual ← readScalars (2 ^ (μ - r.1.folds.length))
  grindProofOfWork Whir.queryGrindingBits
  let qs ← sampleQueries (μ - r.1.folds.length + level.logInvRate) level.queries
  let lam ← VerifierProgram.sampleChallenge
  let rows ← queryOpenings i qs
  return ⟨residual, qs, lam, rows⟩

/-- **The levels of the WHIR opening along a history**, from level `i` at the state `s`: for every
level with a next commitment, the state and fold challenges after its fold rounds and the values it
reads after them; for the last level, the same with its values up to the query group. -/
def walkOpening (μ : ℕ) : ℕ → List Whir.Level → WhirStateT → List Ev →
    Option (List ((WhirStateT × List E) × MidValues) × ((WhirStateT × List E) × FinValues))
  | _, [], _, _ => none
  | i, [level], s, l =>
    match (foldRoundsT level.fold s []).retSplit l with
    | some (r, _, l₂) =>
      match (finStep μ i level r).retSplit l₂ with
      | some (f, _, _) => some ([], (r, f))
      | none => none
    | none => none
  | i, level :: next :: rest, s, l =>
    match (foldRoundsT level.fold s []).retSplit l with
    | some (r, _, l₂) =>
      match (midStep μ i level next r).retSplit l₂ with
      | some (m, _, l₃) =>
        (walkOpening μ (i + 1) (next :: rest)
            (glueMid μ i r m.z m.y m.hy m.qs m.lam m.rows m.hq) l₃).map
          fun x ↦ ((r, m) :: x.1, x.2)
      | none => none
    | none => none

/-- **The values of a run's WHIR opening.** -/
structure OpeningRun where
  /-- The announced layout. -/
  layout : Layout
  /-- The announced rate exponent. -/
  rate : ℕ
  /-- The claims the stacked opening batches. -/
  claims : List StackClaim
  /-- The batching challenge. -/
  batching : E
  /-- The opening's first round polynomial. -/
  quad : List E
  /-- The levels of the announced shape. -/
  levels : List Whir.Level
  /-- The levels with a next commitment: the state and fold challenges after the fold rounds, and
  the values read after them. -/
  mids : List ((WhirStateT × List E) × MidValues)
  /-- The last level: the state and fold challenges after the fold rounds, and the values read
  after them. -/
  last : (WhirStateT × List E) × FinValues

/-- **The values of the WHIR opening along the history `h`**: where the verifier's run on `h` has
batched its claims, the announced shape's levels walked from the opening's first round
polynomial. -/
def openingRun (h : List Ev) : Option OpeningRun :=
  match (openingFront (bytecodeWords prog) (publicInputDigest input)).retSplit h with
  | some (((layout, R), claims, ρ), _, l) =>
    match Whir.ladder layout.stackLog R with
    | some levels =>
      match (sumcheckRoundPoly 3 (Doom.batchedT claims ρ) none).retSplit l with
      | some (quad, _, l') =>
        (walkOpening layout.stackLog 0 levels ⟨Doom.batchedT claims ρ, quad, [], []⟩ l').map
          fun x ↦ ⟨layout, R, claims, ρ, quad, levels, x.1, x.2⟩
      | none => none
    | none => none
  | none => none

/-! ## The backward pass -/

/-- **Lagrange interpolation** of the values `y v` at the points `x_v`, `v ∈ T`, evaluated at
`x`. -/
def lagrangeAt (T : List ℕ) (y : ℕ → E) (x : K) : E :=
  (T.map fun v ↦ y v * ofK ((T.filter (· ≠ v)).foldr
    (fun w acc ↦ (x - K.ofBits w) * (K.ofBits v - K.ofBits w)⁻¹ * acc) 1)).sum

/-- **The interpolating message**: the novel-basis coefficients, `2^κ` of them, of the polynomial of
degree below `|T|` with the values `y v` at the points `x_v`, `v ∈ T`: its values on the first `2^κ`
points through leanVM's inverse transform `novelInv`, limb by limb. -/
def interpolate (κ : ℕ) (T : List ℕ) (y : ℕ → E) : ℕ → E :=
  let limbs : Fin 3 → Array K := fun l ↦
    Extraction.novelInv κ (Array.ofFn fun j : Fin (2 ^ κ) ↦ (lagrangeAt T y (K.ofBits j)).limb l)
  fun j ↦ E.ofLimbs ((limbs 0).getD j 0) ((limbs 1).getD j 0) ((limbs 2).getD j 0)

/-- **The agreeing columns** of level `i` with `κ` message variables and the rate exponent `R`: the
listed columns of the committed word at which its fold with the fold challenges `lf` is the
encoding of the message `G`, in increasing order. -/
def agreeingColumns (i κ R : ℕ) (cs : List (ℕ × ℕ × Word)) (lf : List E) (G : ℕ → E) :
    List ℕ :=
  (List.finRange (2 ^ (κ + R))).filterMap fun v ↦
    if v ∈ listedO i cs (2 ^ (κ + R)) ∧
        foldsN lf (laneO i cs (2 ^ (κ + R))) 0 v = enc κ R (fun u ↦ G (bitsToNat u)) v then
      some v.val
    else none

/-- **The lanes of a level**, decoded from erasures: if the message `G` agrees with the fold of the
committed word on at least `2^κ` listed columns, every lane of the word interpolated on the `2^κ`
first of them; nothing otherwise. Lane `u`, coefficient `j`. -/
def levelLanes (i κ R : ℕ) (cs : List (ℕ × ℕ × Word)) (lf : List E) (G : ℕ → E) :
    Option (ℕ → ℕ → E) :=
  let S := agreeingColumns i κ R cs lf G
  if 2 ^ κ ≤ S.length then
    some fun u ↦ interpolate κ (S.take (2 ^ κ)) fun v ↦ (lanesOf i (wordOf cs i v)).getD u 0
  else none

/-- **The lanes joined into one message**, the `ℓ` lane bits low: entry `u + 2^ℓ·j` is coefficient
`j` of lane `u`. -/
def joinLanes (ℓ : ℕ) (g : ℕ → ℕ → E) : ℕ → E := fun p ↦ g (p % 2 ^ ℓ) (p / 2 ^ ℓ)

/-- **The backward pass** from level `i`, after `pre` fold variables: the lanes of level `i`,
decoded from the message the later levels give, the last level's from the residual `res`. -/
def backward (μ : ℕ) (cs : List (ℕ × ℕ × Word)) :
    ℕ → ℕ → List Whir.Level → List (List E) → List E → Option (ℕ → ℕ → E)
  | i, pre, [level], [lf], res =>
    levelLanes i (μ - (pre + level.fold)) level.logInvRate cs lf fun j ↦ res.getD j 0
  | i, pre, level :: next :: rest, lf :: lfs, res =>
    (backward μ cs (i + 1) (pre + level.fold) (next :: rest) lfs res).bind fun g ↦
      levelLanes i (μ - (pre + level.fold)) level.logInvRate cs lf (joinLanes next.fold g)
  | _, _, _, _, _ => none

/-- **The stack of the lanes of level `0`**, the lane bits high: cell `j + 2^κ·u` is coefficient
`j` of lane `u`, read in `K`. -/
def stackOfLanes (μ κ : ℕ) (g : ℕ → ℕ → E) : Vector K (2 ^ μ) :=
  Vector.ofFn fun p ↦ (g (p / 2 ^ κ) (p % 2 ^ κ)).limb 0

/-! ## The extractor -/

/-- **The erasure-decoding extractor.** From the hash's answers, the list's index `pre`, the
permutation's answers and the proof: the replay's history, the values of its WHIR opening, the lanes
of level `0` from the backward pass, and the execution of their stack at the announced layout. -/
def extractE (hash : Bytes → Option Digest) (pre : Digest → ℕ → Option Bytes)
    (perm : KeccakState → Option KeccakState) (π : Proof) : Option (Execution prog) := do
  let h ← replayHistory prog input hash pre perm π
  let o ← openingRun prog input h
  let level₀ ← o.levels.head?
  let g ← backward o.layout.stackLog (commits h) 0 0 o.levels
    (o.mids.map (·.1.2) ++ [o.last.1.2]) o.last.2.residual
  Extraction.candidateExecutionIn (Extraction.powIndex o.layout.logMemory)
    (Extraction.powIndex prog.logSize) prog input
    o.layout (stackOfLanes o.layout.stackLog (o.layout.stackLog - level₀.fold) g)

end
end Recursion

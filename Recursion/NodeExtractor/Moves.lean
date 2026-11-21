/-
  Recursion.NodeExtractor.Moves

  The verifier's moves as functions of the state, over Keccak-f[1600], each the run of its
  program.
-/

module

public import Recursion.NodeExtractor.Run
public import Recursion.TreeProgram.Keccak

/-!
# The verifier's moves, state-passing

The verifier's moves as plain functions of the verifier's state, the sponge over Keccak-f[1600]
(`keccakPermAnswers`) and the hash `H` a parameter, each proved equal to the run without history
of its program (`vrun`, `Recursion/NodeExtractor/Run.lean`):

* the sponge: `permK`, `absorbK`, `squeezeK` (`absorb_eq`, `squeeze_eq`);
* `readS`, `readNS`, `sampleS`, `sampleNS`: one or `n` scalars read, one or `n` challenges sampled
  (`vrun_readScalar`, `vrun_readScalars`, `vrun_sampleChallenge`, `vrun_sampleChallenges`);
* `roundPolyS`: a round polynomial (`vrun_sumcheckRoundPoly`); `grindS`: a proof of work
  (`vrun_grindProofOfWork`); `commitS`: a root (`vrun_readCommitment`);
* `sampleQueriesS`: the query positions (`vrun_sampleQueries`);
* `openPhaseS`: one phase of openings, the positions tested before the shapes, the shapes before
  the hashes (`openPhaseS_eq`); `queryS`: the opening of a commitment (`vrun_queryOpenings`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open VerifierProgram

@[expose] public section

/-! ## The sponge over Keccak-f -/

/-- **The sponge's permutation**: Keccak-f[1600] of the duplex input, the queue emptied. -/
def permK (sp : Sponge) : Sponge := ⟨keccakF1600 (duplexInput sp), []⟩

/-- **A scalar absorbed with a tag**: a full queue is permuted first. -/
def absorbK (sp : Sponge) (x : E) (tag : ℕ) : Sponge :=
  let sp := if sp.pending.length = rateScalars then permK sp else sp
  { sp with pending := sp.pending ++ [(x, tag)] }

/-- **A challenge squeezed**: a permutation, then the new state's first three lanes. -/
def squeezeK (sp : Sponge) : E × Sponge :=
  let sp := permK sp
  (challengeOf sp.state, sp)

theorem absorb_eq (sp : Sponge) (x : E) (tag : ℕ) :
    Compile.absorb (m := Option) keccakPermAnswers sp x tag = some (absorbK sp x tag) := by
  unfold Compile.absorb absorbK
  split <;> rfl

theorem squeeze_eq (sp : Sponge) :
    Compile.squeeze (m := Option) keccakPermAnswers sp = some (squeezeK sp) := rfl

/-! ## Reads and samples -/

/-- **One scalar read**, absorbed with `dsObserve`. -/
def readS (s : VerifierProgramState) : Option (E × VerifierProgramState) :=
  match s.stream with
  | [] => none
  | x :: xs => some (x, { s with sponge := absorbK s.sponge x dsObserve, stream := xs })

/-- **`n` scalars read.** -/
def readNS : ℕ → VerifierProgramState → Option (List E × VerifierProgramState)
  | 0, s => some ([], s)
  | n + 1, s => (readS s).bind fun r ↦ (readNS n r.2).map fun t ↦ (r.1 :: t.1, t.2)

/-- **One challenge sampled.** -/
def sampleS (s : VerifierProgramState) : E × VerifierProgramState :=
  let r := squeezeK s.sponge
  (r.1, { s with sponge := r.2 })

/-- **`n` challenges sampled.** -/
def sampleNS : ℕ → VerifierProgramState → List E × VerifierProgramState
  | 0, s => ([], s)
  | n + 1, s =>
    let r := sampleS s
    let t := sampleNS n r.2
    (r.1 :: t.1, t.2)

section Moves

variable (H : Bytes → Option Digest)

theorem vrun_ret {α : Type} (a : α) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (.ret a) s = some (a, s) := rfl

theorem vrun_pure {α : Type} (a : α) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (pure a : VerifierProgram α) s = some (a, s) := rfl

theorem vrun_require (c : Prop) [Decidable c] (s : VerifierProgramState) :
    vrun H keccakPermAnswers (VerifierProgram.require c) s = if c then some ((), s) else none := by
  unfold VerifierProgram.require
  split <;> rfl

theorem vrun_readScalar (s : VerifierProgramState) :
    vrun H keccakPermAnswers readScalar s = readS s := by
  rcases s with ⟨sp, _ | ⟨x, xs⟩, os, rs⟩
  · rfl
  · simp only [readScalar, vrun, absorb_eq, Option.bind_some, readS]

theorem vrun_readScalars : ∀ (n : ℕ) (s : VerifierProgramState),
    vrun H keccakPermAnswers (readScalars n) s = readNS n s
  | 0, _ => rfl
  | n + 1, s => by
    simp only [readScalars, vrun_bind', vrun_readScalar, readNS]
    cases readS s with
    | none => rfl
    | some r =>
      simp only [Option.bind_some, vrun_readScalars n]
      cases readNS n r.2 <;> rfl

theorem vrun_sampleChallenge (s : VerifierProgramState) :
    vrun H keccakPermAnswers sampleChallenge s = some (sampleS s) := rfl

theorem vrun_sampleChallenges : ∀ (n : ℕ) (s : VerifierProgramState),
    vrun H keccakPermAnswers (sampleChallenges n) s = some (sampleNS n s)
  | 0, _ => rfl
  | n + 1, s => by
    simp only [sampleChallenges, vrun_bind', vrun_sampleChallenge, Option.bind_some,
      vrun_sampleChallenges n, sampleNS]
    rfl

/-! ## Round polynomials, proofs of work and roots -/

/-- **A round polynomial of `count` coefficients in plain mode**: the constant read, then the
others but the one the claim fixes. -/
def roundPlainS (count : ℕ) (claim : E) (s : VerifierProgramState) :
    Option (List E × VerifierProgramState) :=
  (readS s).bind fun r ↦ (readNS (count - 2) r.2).map fun t ↦
    (r.1 :: (claim + sumE t.1) :: t.1, t.2)

/-- **A round polynomial of `count` coefficients in equality mode**: all but the constant read. -/
def roundEqS (count : ℕ) (claim eqFactor : E) (s : VerifierProgramState) :
    Option (List E × VerifierProgramState) :=
  (readNS (count - 1) s).map fun t ↦ ((claim + eqFactor * sumE t.1) :: t.1, t.2)

/-- **A round polynomial of `count` coefficients** (`sumcheckRoundPoly`). -/
def roundPolyS (count : ℕ) (claim : E) (eq : Option E) (s : VerifierProgramState) :
    Option (List E × VerifierProgramState) :=
  match eq with
  | none => roundPlainS count claim s
  | some eqFactor => roundEqS count claim eqFactor s

theorem vrun_sumcheckRoundPoly (count : ℕ) (claim : E) (eq : Option E)
    (s : VerifierProgramState) :
    vrun H keccakPermAnswers (sumcheckRoundPoly count claim eq) s = roundPolyS count claim eq s := by
  cases eq with
  | none =>
    simp only [sumcheckRoundPoly, vrun_bind', vrun_readScalar, roundPolyS, roundPlainS]
    cases readS s with
    | none => rfl
    | some r =>
      simp only [Option.bind_some, vrun_readScalars]
      cases readNS (count - 2) r.2 <;> rfl
  | some e =>
    simp only [sumcheckRoundPoly, vrun_bind', vrun_readScalars, roundPolyS, roundEqS]
    cases readNS (count - 1) s <;> rfl

/-- **A proof of work of `bits` bits**: none of no bits; otherwise the nonce read and absorbed with
`dsPowNonce`, a challenge squeezed, and its low `bits` bits zero. -/
def grindS (bits : ℕ) (s : VerifierProgramState) : Option VerifierProgramState :=
  if bits = 0 then some s
  else match s.stream with
    | [] => none
    | n :: xs =>
      match squeezeK (absorbK s.sponge n dsPowNonce) with
      | (c, sp) => if powOk bits c then some { s with sponge := sp, stream := xs } else none

theorem vrun_grindProofOfWork (bits : ℕ) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (grindProofOfWork bits) s = (grindS bits s).map fun s' ↦ ((), s') := by
  unfold grindProofOfWork grindS
  split
  · rfl
  · rcases s with ⟨sp, _ | ⟨x, xs⟩, os, rs⟩
    · rfl
    · simp only [vrun, absorb_eq, squeeze_eq, Option.bind_some]
      split <;> rfl

/-- **A root read**: two scalars, absorbed, that encode a digest; the root recorded with its
shape. -/
def commitS (height width : ℕ) (s : VerifierProgramState) : Option VerifierProgramState :=
  match s.stream with
  | x0 :: x1 :: xs =>
    match digestFromHalves (x0, x1) with
    | some root => some { s with
        sponge := absorbK (absorbK s.sponge x0 dsObserve) x1 dsObserve
        stream := xs
        roots := s.roots ++ [(root, height, width)] }
    | none => none
  | _ => none

theorem vrun_readCommitment (height width : ℕ) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (readCommitment height width) s =
      (commitS height width s).map fun s' ↦ ((), s') := by
  rcases s with ⟨sp, _ | ⟨x0, _ | ⟨x1, xs⟩⟩, os, rs⟩
  · rfl
  · rfl
  · simp only [readCommitment, vrun, absorb_eq, Option.bind_some, commitS]
    cases digestFromHalves (x0, x1) <;> rfl

/-! ## The query positions -/

/-- **The query positions** (`sampleQueriesAux`): each challenge gives up to `192 / depth`
positions of `depth` bits, low bits first. -/
def sampleQueriesS (depth : ℕ) : ℕ → ℕ → VerifierProgramState → List ℕ × VerifierProgramState
  | 0, _, s => ([], s)
  | fuel + 1, remaining, s =>
    if remaining = 0 then ([], s)
    else
      let r := sampleS s
      let bits := eToNat r.1
      let n := min (192 / depth) remaining
      let chunk := (List.range n).map fun c ↦ (bits >>> (c * depth)) % 2 ^ depth
      let t := sampleQueriesS depth fuel (remaining - n) r.2
      (chunk ++ t.1, t.2)

theorem vrun_sampleQueriesAux (depth : ℕ) : ∀ (fuel remaining : ℕ) (s : VerifierProgramState),
    vrun H keccakPermAnswers (sampleQueriesAux depth fuel remaining) s =
      some (sampleQueriesS depth fuel remaining s)
  | 0, _, _ => rfl
  | fuel + 1, remaining, s => by
    unfold sampleQueriesAux sampleQueriesS
    split
    · rfl
    · simp only [vrun_bind', vrun_sampleChallenge, Option.bind_some, vrun_sampleQueriesAux depth fuel]
      rfl

theorem vrun_sampleQueries (depth count : ℕ) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (sampleQueries depth count) s =
      some (sampleQueriesS depth count count s) :=
  vrun_sampleQueriesAux H depth count count s

/-! ## The openings -/

/-- **Whether a list has exactly `n` elements**, reading at most `n + 1` of them. -/
def lengthIs {α : Type} : ℕ → List α → Bool
  | 0, [] => true
  | n + 1, _ :: l => lengthIs n l
  | _, _ => false

theorem lengthIs_eq {α : Type} : ∀ (n : ℕ) (l : List α), lengthIs n l = decide (l.length = n)
  | 0, [] => rfl
  | 0, _ :: _ => by simp [lengthIs]
  | n + 1, [] => by simp [lengthIs]
  | n + 1, _ :: l => by simp [lengthIs, lengthIs_eq n l]

/-- **An opening of the shape**: its leaf of `width` words and its path of `height` siblings. -/
def shapeOk (height width : ℕ) (o : Opening) : Bool :=
  lengthIs width o.leaf && lengthIs height o.path

/-- **The openings are at the positions**, in order: `phase.map leafIndex = positions`, reading at
most one opening past the positions. -/
def indicesAre : List Opening → List ℕ → Bool
  | [], [] => true
  | o :: os, p :: ps => o.leafIndex == p && indicesAre os ps
  | _, _ => false

theorem indicesAre_eq : ∀ (os : List Opening) (ps : List ℕ),
    indicesAre os ps = decide (os.map Opening.leafIndex = ps)
  | [], [] => rfl
  | [], _ :: _ => by simp [indicesAre]
  | _ :: _, [] => by simp [indicesAre]
  | o :: os, p :: ps => by
    rw [indicesAre, indicesAre_eq os ps]
    by_cases h : o.leafIndex = p <;> simp [h]

/-- **A Merkle path climbed** (`climbWithHash`). -/
def climbS (H : Bytes → Option Digest) : Digest → ℕ → List Digest → Option Digest
  | node, _, [] => some node
  | node, q, s :: ss =>
    (if q % 2 = 0 then H (digestBytes node ++ digestBytes s) else H (digestBytes s ++ digestBytes node)).bind
      fun parent ↦ climbS H parent (q / 2) ss

theorem climbS_eq : ∀ (node : Digest) (q : ℕ) (path : List Digest),
    climbWithHash (m := Option) H node q path = climbS H node q path
  | _, _, [] => rfl
  | node, q, s :: ss => by
    simp only [climbWithHash, climbS]
    split <;>
    · cases h : H _ with
      | none => rfl
      | some parent => exact climbS_eq parent (q / 2) ss

/-- **One opening checked** against the root at position `q` (`openOneWithHash`). -/
def openOneS (root : Digest) (height width q : ℕ) (o : Opening) : Option Bool :=
  if shapeOk height width o then
    (H (o.leaf.flatMap K.toBytes)).bind fun leafDigest ↦
      (climbS H leafDigest q o.path).map fun top ↦ decide (top.toList = root.toList)
  else some false

theorem openOneS_eq (root : Digest) (height width q : ℕ) (o : Opening) :
    openOneWithHash (m := Option) H root height width q o = openOneS H root height width q o := by
  unfold openOneWithHash openOneS
  simp only [shapeOk, lengthIs_eq, Bool.and_eq_true, decide_eq_true_eq]
  split
  · cases H (o.leaf.flatMap K.toBytes) with
    | none => rfl
    | some ld =>
      show (climbWithHash (m := Option) H ld q o.path).bind
          (fun top ↦ some (decide (top.toList = root.toList))) =
        Option.map (fun top ↦ decide (top.toList = root.toList)) (climbS H ld q o.path)
      rw [climbS_eq]
      cases climbS H ld q o.path <;> rfl
  · rfl

/-- **Every position opened** in order, one opening each: the leaves; `none` on a missing answer
or a rejected opening. -/
def openAllS (root : Digest) (height width : ℕ) :
    List ℕ → List Opening → Option (List (List K))
  | [], _ => some []
  | _ :: _, [] => none
  | q :: qs, o :: os => (openOneS H root height width q o).bind fun ok ↦
      if ok then (openAllS root height width qs os).map (o.leaf :: ·) else none

theorem openAllS_eq (root : Digest) (height width : ℕ) : ∀ (ps : List ℕ) (os : List Opening),
    (openAllWithHash (m := Option) H root height width ps os).bind (fun r ↦ r.map (·.1)) =
      openAllS H root height width ps os
  | [], _ => rfl
  | _ :: _, [] => rfl
  | q :: qs, o :: os => by
    simp only [openAllWithHash, openAllS, Bind.bind, Pure.pure, openOneS_eq]
    cases openOneS H root height width q o with
    | none => rfl
    | some ok =>
      cases ok with
      | false => rfl
      | true =>
        simp only [Option.bind_some, ↓reduceIte, ← openAllS_eq root height width qs os]
        cases openAllWithHash (m := Option) H root height width qs os with
        | none => rfl
        | some r => cases r <;> rfl

/-- **One phase of openings** at the positions: the openings at the positions, in order, then of
the shape, then every position opened. -/
def openPhaseS (root : Digest) (height width : ℕ) (positions : List ℕ) (phase : List Opening) :
    Option (List (List K)) :=
  if indicesAre phase positions && phase.all (shapeOk height width) then
    openAllS H root height width positions phase
  else none

theorem openPhaseS_eq (root : Digest) (height width : ℕ) (positions : List ℕ)
    (phase : List Opening) :
    (openPhaseWithHash (m := Option) H root height width positions phase).join =
      openPhaseS H root height width positions phase := by
  unfold openPhaseWithHash openPhaseS
  have hc : ((∀ o ∈ phase, o.leaf.length = width ∧ o.path.length = height) ∧
      phase.map Opening.leafIndex = positions) ↔
      (indicesAre phase positions && phase.all (shapeOk height width)) = true := by
    simp only [indicesAre_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, shapeOk,
      lengthIs_eq]
    tauto
  split
  · rename_i h
    split
    · rw [← openAllS_eq]
      cases openAllWithHash (m := Option) H root height width positions phase with
      | none => rfl
      | some r => rcases r with _ | ⟨rows, rest⟩ <;> rfl
    · rename_i h'
      exact absurd (hc.1 h) h'
  · rename_i h
    split
    · rename_i h'
      exact absurd (hc.2 h') h
    · rfl

/-- **The opening of commitment `i`** at the positions: the next phase of openings against the
root, the rows. -/
def queryS (i : ℕ) (positions : List ℕ) (s : VerifierProgramState) :
    Option (List (List K) × VerifierProgramState) :=
  match s.roots[i]?, s.openings with
  | some (root, height, width), phase :: rest =>
    (openPhaseS H root height width positions phase).map fun rows ↦ (rows, { s with openings := rest })
  | _, _ => none

theorem vrun_queryOpenings (i : ℕ) (positions : List ℕ) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (queryOpenings i positions) s = queryS H i positions s := by
  rcases s with ⟨sp, st, os, rs⟩
  simp only [queryOpenings, vrun, queryS]
  rcases h1 : rs[i]? with _ | ⟨root, height, width⟩ <;> rcases os with _ | ⟨phase, rest⟩
  all_goals try rfl
  dsimp only
  rw [← openPhaseS_eq]
  rcases openPhaseWithHash (m := Option) H root height width positions phase with _ | _ | rows <;>
    rfl

end Moves

end
end Recursion.NodeExtractor

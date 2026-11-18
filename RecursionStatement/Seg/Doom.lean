/-
  RecursionStatement.Seg.Doom

  The executable doom of leanVM's certificate at two segment functions: the doom of
  `RecursionStatement/Doom/` with the relations of `Seg.Relations`.
-/

module

public import RecursionStatement.Seg.Relations

/-!
# leanVM's doom at two segment functions

`doomAt σ prog input h` is `leanVmDoom prog input h` (`RecursionStatement/Doom.lean`) with every
read of a segment's endpoint on a candidate's row taken from `σ` (`RecursionStatement/Seg/Relations`):

* the stack's root: the relation of the leanISA instance on the candidate's columns at `σ`, whose
  derived output lanes are `σ 1` of the committed middle states, and whose Keccak predicate
  compares `σ 0` of the input states with them (`commitDoomB`, `commitPostB`, `commitB`);
* the bus phase and the table sumcheck, with the leaves, riders and relations read off the
  candidates' columns at `σ` and the Keccak predicate at `σ` (`abB`, `abB4`, `gkrB`, `busAtB`,
  `busTailB4`, `busThenB4`, `tableRelB`, `tableSumcheckB`, `tablePhaseB`, `busTableB`);
* the public input, with the program's claims on the output lanes read on the derived columns at
  `σ` and the Keccak predicate at `σ` (`claimsHoldB`, `auxB`, `pubPreB`, `pubPostB`, `pubPhaseB`,
  `pubPartB`); `pubGuardB` is what `restPubB` checks at the history where the public input starts;
* the Keccak reduction up to the read of `committed`: the mismatch table of the two segments'
  outputs and the states twelve rounds into each segment (`gkrKB`, `keccakPhaseKB`,
  `keccakPartB`).

From the read of `committed` on, the reduction's doom is leanVM's (`Doom.midKB`): its tests read
the states at depths `1` to `12`, a public prefix of rounds of each segment, the committed column
and the stack's claims. Ring switching and the WHIR levels read no segment and are leanVM's.
`restB`, `realB`, `leanVmB`, `doomFrom` and `leanVmWith` assemble them as their namesakes in
`RecursionStatement/Doom/`. At `deployedSegments` the doom is `leanVmDoom`
(`Recursion.Seg.doomAt_deployed`).
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.TableSumcheck (tableSummand)
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom hiding abB abB4 gkrB busAtB busTailB4 busThenB4 tableRelB tableSumcheckB
  tablePhaseB busTableB commitDoomB commitPostB commitB claimsHoldB auxB pubPreB pubPostB pubPhaseB
  pubPartB restPubB gkrKB keccakPhaseKB keccakPartB restB realB leanVmB doomFrom leanVmWith

@[expose] public section

variable (σ : Segments)

/-! ## The bus phase -/

section Bus

variable (prog : LeanIsaProgram) (s : Sizes) (cl : Word → List (∀ i, TheOracle (inst prog s) i))
  (input : PublicInput)

/-- **`abSpec`'s doom** at `σ`. -/
def abB : List Ev → List Ev → Bool :=
  noMoveB abProg fun ab h ↦
    hdoomB cl (memB (Seg.afterChallenge σ prog s)) (input, (toAlpha ab.1, ab.2)) h

/-- **`abSpec4`'s doom** at `σ`. -/
def abB4 : List Ev → List Ev → Bool :=
  bindB abProg (abB σ prog s cl input) fun _ ↦ noneB

/-- **`gkrSpec`'s doom** at `σ`. -/
def gkrB (data : Bus.Data (inst prog s)) : List Ev → List Ev → Bool :=
  bindB VerifierProgram.readScalar
    (readB fun _ h ↦ hdoomB cl (memB (Seg.afterChallenge σ prog s)) data h) fun shared ↦
  bindB VerifierProgram.readScalar
    (readB fun count h ↦ decide (count = 0) ||
      hdoomB cl (memB (Gkr.relIn 3 (inst prog s).μBus (Seg.leaves σ prog s) (Seg.riders σ prog s)))
        (data, ![shared, shared, count]) h) fun count ↦
  if count = 0 then
    bindB (gkrLayers (inst prog s).μBus ⟨[shared, shared, count], []⟩) (fun _ _ ↦ true) fun _ ↦
      noneB
  else
    bindB (gkrLayers (inst prog s).μBus ⟨[shared, shared, count], []⟩)
      (gkrLayersB cl (Seg.leaves σ prog s) (Seg.riders σ prog s) data (inst prog s).μBus 0
        (by simp) ⟨[shared, shared, count], []⟩) fun _ ↦ noneB

/-- `BusAt` at `σ`, computed. -/
def busAtB (w : BusWit) (h : List Ev) : Bool :=
  decide (w.point.length = (inst prog s).μBus) && decide (w.values.length = 3) &&
    decide (w.memory.length = 3) &&
    hdoomB cl (memB (Seg.busSeam σ prog s))
      (input, Bus.busOut (leanIsaWith_conditions prog s (some (keccakRegion prog s)))
        (w.layer (inst prog s) input) (w.vals (inst prog s))) h

/-- **`busTailSpec4`'s doom** at `σ`, for a continuation of doom `dK`. -/
def busTailB4 (dK : BusWit → List Ev → List Ev → Bool) (alphas : List E) (beta : E) :
    E × List E × List E → List Ev → List Ev → Bool
  | (countRoot, point, values) =>
    let P : List Ev → Bool := fun h ↦ decide (point.length = (inst prog s).μBus) &&
      decide (values.length = 3) &&
      hdoomB cl (memB (Gkr.relOut 3 (inst prog s).μBus (Seg.leaves σ prog s) (Seg.riders σ prog s)))
        (layerStmtOf (input, (toAlpha alphas, beta)) (inst prog s).μBus ⟨values, point⟩) h
    bindB (VerifierProgram.require (countRoot ≠ 0)) noneB fun _ ↦
    bindB (VerifierProgram.readScalars (2 + 1)) (readNB P (2 + 1)) fun memory ↦
    bindB VerifierProgram.readScalar
      (readB fun _ h ↦ decide (memory.length = 3) && P h) fun mf ↦
    bindB VerifierProgram.readScalar
      (readB fun bf h ↦ busAtB σ prog s cl input ⟨alphas, beta, point, values, memory, mf, bf⟩ h)
      fun bf ↦
    dK ⟨alphas, beta, point, values, memory, mf, bf⟩

/-- **`busThenSpec4`'s doom** at `σ`, for a continuation of doom `dK`. -/
def busThenB4 (layout : Verifier.Layout) (dK : BusWit → List Ev → List Ev → Bool) :
    List Ev → List Ev → Bool :=
  bindB abProg (abB4 σ prog s cl input) fun ab ↦
    if ab.1.length = 4 then
      bindB (verifyGkrGrandProducts
          (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth)
        (gkrB σ prog s cl (input, (toAlpha ab.1, ab.2))) (busTailB4 σ prog s cl input dK ab.1 ab.2)
    else fun _ _ ↦ false

/-! ## The table sumcheck -/

/-- **The table sumcheck's stage relation at `σ`, computed**: the invariant, and the running claim
of the virtual polynomial. -/
def tableRelB (j : ℕ) (x : SumcheckRound.Stmt (TableSumcheck.Data (inst prog s)) E j)
    (o : ∀ i, TheOracle (inst prog s) i) : Bool :=
  decide (Seg.tableInv σ prog s ((x.1, o), ()) j x.2.1) &&
    decide (x.2.2 = Sumcheck.claim (Seg.tableSummand σ prog s) Sumcheck.unitWeights ((x.1, o), ()) j
      x.2.1)

/-- **`tableSumcheckSpec`'s doom** at `σ`. -/
def tableSumcheckB (layout : Verifier.Layout) (w : BusWit) (ξ : E) : List Ev → List Ev → Bool :=
  let hI := leanIsaWith_conditions prog s (some (keccakRegion prog s))
  let st := busStmt (inst prog s) hI input w
  let bus := w.result layout
  let n := layout.tableLogHeights.foldl max 0
  bindB (sumcheck (dot (fpsOf ξ) bus.totals) (3 + 1) (List.replicate n none))
    (wireSumcheckB cl 3 (tableRelB σ prog s) (st, ξ) (inst prog s).τmax (List.replicate n none) 0
      #v[] (dot (fpsOf ξ) bus.totals)) fun r ↦
    bindB (tableTermsClaims (cpsOf ξ) (fpsOf ξ) r.1.reverse (rowsOf layout bus r.1.reverse) 0 0 [])
      (tableTermsB (sumcheckPostB cl (tableRelB σ prog s) (st, ξ) (inst prog s).τmax #v[] r)
        (rowsOf layout bus r.1.reverse)) fun _ ↦ noneB

/-- **`tablePhaseSpec`'s doom** at `σ`. -/
def tablePhaseB (layout : Verifier.Layout) (w : BusWit) : List Ev → List Ev → Bool :=
  let hI := leanIsaWith_conditions prog s (some (keccakRegion prog s))
  bindB VerifierProgram.sampleChallenge
    (sampleB fun ξ h ↦ hdoomB cl (tableRelB σ prog s 0)
      ((busStmt (inst prog s) hI input w, ξ), (#v[], dot (fpsOf ξ) (w.result layout).totals)) h)
    fun ξ ↦
  bindB (tableSumcheckClaims layout.tableLogHeights (w.result layout).forms (cpsOf ξ) (fpsOf ξ)
      (w.result layout).point (dot (fpsOf ξ) (w.result layout).totals))
    (tableSumcheckB σ prog s cl input layout w ξ) fun _ ↦ noneB

/-- **`busTableSpec_leanIsa`'s doom** at `σ`: the bus phase, then the table sumcheck. -/
def busTableB : List Ev → List Ev → Bool :=
  busThenB4 σ prog s cl input (verifierLayout prog s) fun w ↦
    if w.Shaped (inst prog s) then tablePhaseB σ prog s cl input (verifierLayout prog s) w
    else fun _ _ ↦ false

end Bus

/-! ## The stack's root -/

section Commit

variable (prog : LeanIsaProgram) (input : PublicInput) (cands : CandSource prog)

/-- **`CommitDoom` at `σ`, computed** from the source `cands`: the history has a first
commitment, and none of its candidates satisfies the relation of the stack's root at `σ`. -/
def commitDoomB (a : Verifier.Layout × ℕ) (h : List Ev) : Bool :=
  match sizesOf a.1 with
  | some s => (firstWord h).isSome &&
      (firstCandsWith (cands s a.2) h).all fun q ↦
        !decide (Seg.M3Holds σ prog s input (toI prog s q))
  | none => false

/-- **`CommitPost` at `σ`, computed.** -/
def commitPostB (a : Verifier.Layout × ℕ) (h : List Ev) : Bool :=
  commitDoomB σ prog input cands a h && stackShapeB a.1.stackLog a.2 h

/-- The doom of the stack's root at `σ`, computed. -/
def commitB (a : Verifier.Layout × ℕ) : List Ev → List Ev → Bool :=
  bindB (liftOption (Whir.ladder a.1.stackLog a.2)) noneB fun config ↦
    match config with
    | [] => noneB
    | _ :: _ => oneB (commitPostB σ prog input cands a)

end Commit

/-! ## The public input -/

section Pub

variable (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
  (cs : List Ev → List (Column (verifierLayout prog s).stackLog))

/-- The program's claims hold of a candidate at `σ`, computed. -/
def claimsHoldB (cl : List Verifier.ColumnClaim) (q : Column (verifierLayout prog s).stackLog) :
    Bool :=
  cl.all fun c ↦ decide (Seg.WireHolds σ prog s c q)

/-- The Keccak predicate at `σ` at a point with low coordinates `p`, computed. -/
def auxB (p : List E) (q : Column (verifierLayout prog s).stackLog) : Bool :=
  decide (Seg.auxAt σ (inst prog s) p (toI prog s q))

/-- `PubPre` at `σ` at a point with low coordinates `p`, computed. -/
def pubPreB (cl : List Verifier.ColumnClaim) (input : PublicInput) (p : List E) (h : List Ev) :
    Bool :=
  (cs h).all fun q ↦
    !(claimsHoldB σ prog s cl q &&
      decide ((leanIsaInstance prog s).PublicLinesHold input (toI prog s q)) && auxB σ prog s p q)

/-- `PubPost` at `σ` at a point with low coordinates `p`, computed. -/
def pubPostB (cl pc : List Verifier.ColumnClaim) (p : List E) (h : List Ev) : Bool :=
  (cs h).all fun q ↦ !(claimsHoldB σ prog s (cl ++ pc) q && auxB σ prog s p q)

/-- **`pubPhaseSpec`'s doom** at `σ`, at a point with low coordinates `p`. -/
def pubPhaseB (input : PublicInput) (cl : List Verifier.ColumnClaim) (p : List E) :
    List Ev → List Ev → Bool :=
  bindB VerifierProgram.sampleChallenge
    (sampleB fun r h ↦ pubPostB σ prog s cs cl
      (pubClaims (verifierLayout prog s) (publicInputDigest input) r) p h) fun _ ↦ noneB

/-- **`pubPartAt`'s doom** at `σ`, at a point with low coordinates `p`, followed by the doom
`dK` of the Keccak reduction from the claims. -/
def pubPartB (input : PublicInput) (cl : List Verifier.ColumnClaim) (p : List E)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  if outLanesB s cl p then
    bindB (Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input))
      (frameB (stackShapeB (verifierLayout prog s).stackLog ρ) (pubPhaseB σ prog s cs input cl p))
      fun pc ↦ if pc.length ≤ 3 then dK (cl ++ pc) else fun _ _ ↦ false
  else fun _ _ ↦ false

/-- **The public-input guard** at `σ`: what the doom after the table sumcheck checks at the
history `h₀` where the public input starts, at the point with low coordinates `p`: the output
lanes are claimed at `p`, no candidate satisfies the program's claims, the public lines and the
Keccak predicate at `p`, and the stack has its shape. -/
def pubGuardB (input : PublicInput) (cl : List Verifier.ColumnClaim) (p : List E) (h₀ : List Ev) :
    Bool :=
  outLanesB s cl p && pubPreB σ prog s cs cl input p h₀ &&
    stackShapeB (verifierLayout prog s).stackLog ρ h₀

/-- **The doom after the table sumcheck** at `σ` (`Spec.exPre` over `pubPartAt`), at the point
read off the claims: the public-input guard at its start, and the doom of the public input and
what follows it. -/
def restPubB (input : PublicInput) (cl : List Verifier.ColumnClaim)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  match pubPointOf cl with
  | some p₀ =>
    let p := (vecOf (leanIsaInstance prog s).τmax p₀).toList.take (s.τ 5)
    fun h₀ l ↦ pubGuardB σ prog s ρ cs input cl p h₀ && pubPartB σ prog s ρ cs input cl p dK h₀ l
  | none => fun _ _ ↦ false

end Pub

/-! ## The Keccak reduction -/

section Reduction

variable {β : Type} (cl : List Ev → List β) (r : β → Bool) (qk : β → ℕ → K) (P : ℕ)

/-- **`gkrSpec`'s doom** at `σ`, the reduction from the output lanes: the segment and lane
challenges test the mismatch table of the two segments' outputs (`Seg.startDelta`), the read of
`committed` the first claim on the states twelve rounds into each segment (`Seg.endStates`);
after it, leanVM's `midKB`. -/
def gkrKB (inst output : List E) : List Ev → List Ev → Bool :=
  let δ := fun q ↦ Seg.startDelta σ (P + 4) (qk q) inst output
  bindB (VerifierProgram.sampleChallenges 1)
    (doomSampleNB cl (fun acc q ↦ decide (ZeroOn (δ q) ([] ++ acc) 6) && r q) 1 []) fun segment ↦
  if segment.length = 1 then
    bindB (VerifierProgram.sampleChallenges keccakLaneBits)
      (doomSampleNB cl (fun acc q ↦ decide (ZeroOn (δ q) (segment ++ acc) 6) && r q) 5 [])
      fun lanesPt ↦
    if lanesPt.length = 5 then
      bindB VerifierProgram.readScalar
        (readB fun c h ↦ doomedB cl (fun q ↦
          claimTrueB (Seg.endStates σ (P + 4) (qk q)) P
              (firstClaim inst segment lanesPt output c) &&
            (decide (OpenTrue (P + 4) (qk q) inst segment lanesPt c) && r q)) h) fun committed ↦
      midKB cl r qk P inst segment lanesPt output committed
    else fun _ _ ↦ false
  else fun _ _ ↦ false

end Reduction

/-- **`keccakPhaseSpec`'s doom** at `σ`, at sizes `s`, over the list source `cs`, from the
claims. -/
def keccakPhaseKB (prog : LeanIsaProgram) (s : Sizes)
    (cs : List Ev → List (Column (verifierLayout prog s).stackLog)) (claims : List ColumnClaim) :
    List Ev → List Ev → Bool :=
  let inst := ((lanesOf claims).headD default).point
  let output := (lanesOf claims).map (·.value)
  let claims' := claims.filter fun c ↦ c.column ∉ keccakOutputColumns
  bindB (VerifierProgram.require (LanesOk claims)) noneB fun _ ↦
  if inst.length = s.τ 5 - 4 + 4 then
    if output.length = 25 then
      bindB (verifyKeccak (s.τ 5 - 4 + 4) inst output)
        (gkrKB σ cs
          (fun q ↦ decide (ColumnClaimsHold (verifierLayout prog s) claims' q))
          (qkOf (verifierLayout prog s)) (s.τ 5 - 4) inst output) fun _ ↦ noneB
    else fun _ _ ↦ false
  else fun _ _ ↦ false

/-- **`keccakPart`'s doom** at `σ`: the Keccak phase with the stack's shape, then leanVM's
`ringPartB dS`. -/
def keccakPartB (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
    (cs : List Ev → List (Column (verifierLayout prog s).stackLog))
    (dS : List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool)
    (cl : List ColumnClaim) : List Ev → List Ev → Bool :=
  bindB (keccakPhaseClaims (verifierLayout prog s) cl)
    (frameB (stackShapeB (verifierLayout prog s).stackLog ρ) (keccakPhaseKB σ prog s cs cl))
    fun r ↦ if r.1.length ≤ 550 then ringPartB prog s ρ cs dS r.1 r.2.1 r.2.2 else fun _ _ ↦ false

/-! ## The certificate's doom -/

section Cert

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **`restSpec`'s doom** at `σ`. -/
def restB (cands : CandSource prog) (s : Sizes) (ρ : ℕ)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  bindB ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind
      (tablePhaseClaims (verifierLayout prog s)))
    (frameB (stackShapeB (verifierLayout prog s).stackLog ρ)
      (busTableB σ prog s (fun W ↦ (cands s ρ W).map fun q _ ↦ toI prog s q) input)) fun cl ↦
    if cl.length ≤ 545 then restPubB σ prog s ρ (firstCandsWith (cands s ρ)) input cl dK
    else fun _ _ ↦ false

/-- **`realSpec`'s doom** at `σ`. -/
def realB (cands : CandSource prog) (s : Sizes) (ρ : ℕ)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  bindB (commitStack (verifierLayout prog s).stackLog ρ)
    (commitB σ prog input cands (verifierLayout prog s, ρ)) fun _ ↦ restB σ prog input cands s ρ dK

/-- **`leanVmSpec`'s doom** at `σ`. -/
def leanVmB (cands : CandSource prog)
    (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool) :
    List Ev → List Ev → Bool :=
  bindB (verifyExecutionClaims computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
    (bindB (readAnnouncedSizes (bytecodeWords prog)) (fun _ _ ↦ false) fun a ↦
      match sizesOf a.1 with
      | some s => realB σ prog input cands s a.2 (dK s a.2)
      | none => fun _ _ ↦ false)
    fun _ ↦ noneB

/-- **The certificate's doom at `σ`** at a history, for the doom `dK` of what follows the public
input. -/
def doomFrom (cands : CandSource prog)
    (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool) (h : List Ev) : Bool :=
  leanVmB σ prog input cands dK [] h

/-- **The doom at `σ` with a source of candidates and a tail.** -/
def leanVmWith (cands : CandSource prog) (tail : DoomTail prog) (h : List Ev) : Bool :=
  doomFrom σ prog input cands (fun s ρ ↦ keccakPartB σ prog s ρ (firstCandsWith (cands s ρ))
    fun cl y ↦ stackedWithB (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y) (cands s ρ)
      (tail s ρ cl y)) h

/-- **leanVM's doom at two segment functions**: `leanVmDoom` with every read of a segment's
endpoint on a candidate's row taken from `σ`. -/
def doomAt (h : List Ev) : Bool :=
  leanVmWith σ prog input (stackCands prog) (whirTail prog) h

end Cert

end
end Recursion.Seg

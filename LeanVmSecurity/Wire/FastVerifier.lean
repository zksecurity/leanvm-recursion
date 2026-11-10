/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Verifier
public import LeanVmSecurity.Wire.PreparedPath
public import LeanVmSecurity.Wire.CheckedReplay
public import LeanVmSecurity.Pcs.WordEncoding
public import LeanVmSecurity.Wire.WordOuter
public import LeanVmSecurity.Protocol.RingTargetWord
meta import Mathlib.Tactic.DSimpPercent

/-! Byte verification with certified, factored opening-weight evaluators. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security

/-- Runtime setup retaining the multilinear evaluators used by WHIR's terminal check. -/
structure FastSetup (prog : Semantics.Program) (vars packs : Nat) where
  /-- Reusable canonical encoding of the fixed public program. -/
  programImage : ByteArray
  /-- The cached image is the exact bytecode required by the specification. -/
  programImage_eq : programImage = Commit.programBytes prog
  /-- The announced physical layout. -/
  layout : Layout
  /-- Physical opening claims and their certified weight evaluators. -/
  columnClaim : ColumnClaim → Pcs.EvaluatedClaim vars
  /-- Packed-region selectors in committed coordinate order. -/
  packedLift : (Fin (packs + 10) → E) → Vector E vars
  /-- Production WHIR ladder with certified query evaluators. -/
  schedule : Pcs.EvaluatedSchedule vars
  /-- Live base-field words in each initial authenticated leaf. -/
  initialRowWords : Nat

/-- Materialize public row counts once before repeated layout and source-height reads. -/
def FastSetup.cacheLayout {prog : Semantics.Program} {M p : Nat} (fast : FastSetup prog M p) : FastSetup prog M p :=
  let rows := Vector.ofFn fast.layout.executed
  { fast with layout := { fast.layout with executed := fun t => rows[t] } }

/-- Cached public counts retain the exact verifier setup. -/
theorem FastSetup.cacheLayout_eq {prog : Semantics.Program} {M p : Nat} (fast : FastSetup prog M p) :
    fast.cacheLayout = fast := by
  simp only [FastSetup.cacheLayout, Fin.getElem_fin, Vector.getElem_ofFn]

/-- Erase computational certificates to obtain the original verifier's exact setup. -/
def FastSetup.setup {prog : Semantics.Program} {M p : Nat} (fast : FastSetup prog M p) :
    SetupData prog M p :=
  ⟨fast.layout, fun claim => (fast.columnClaim claim).claim, (fun point i => (fast.packedLift point)[i]),
    fast.schedule.schedule, fast.initialRowWords⟩

/-- All Frobenius powers through a given exponent, sharing each three-word square. -/
def frobeniusTower (value : E) : (count : Nat) → Vector E (count + 1)
  | 0 => #v[value]
  | count + 1 =>
    let previous := frobeniusTower value count
    previous.push (BF64.WordExt3.toField
      (BF64.WordExt3.square (BF64.WordExt3.ofField previous[count])))
termination_by structural count => count

/-- Every shared square is the exact Frobenius power at its numeric index. -/
theorem frobeniusTower_get (value : E) (count : Nat) (i : Fin (count + 1)) :
    (frobeniusTower value count)[i.val] = value ^ 2 ^ i.val := by
  induction count with
  | zero =>
    have hi : i.val = 0 := by omega
    simp only [hi, frobeniusTower.eq_1, Nat.pow_zero, pow_one]
    rfl
  | succ count ih =>
    by_cases low : i.val < count + 1
    · rw [frobeniusTower.eq_2, Vector.getElem_push_lt low]
      exact ih ⟨i.val, low⟩
    · have last : i.val = count + 1 := by omega
      simp only [last, frobeniusTower.eq_2, Vector.getElem_push_eq,
        BF64.WordExt3.toField_square, BF64.WordExt3.toField_ofField]
      rw [show (frobeniusTower value count)[count] = value ^ 2 ^ count from ih ⟨count, by omega⟩]
      rw [← sq, ← pow_mul, pow_succ]

/-- Numeric lookup of a shared Frobenius power. -/
theorem frobeniusTower_get_nat (value : E) (count i : Nat) (hi : i < count + 1) :
    (frobeniusTower value count)[i] = value ^ 2 ^ i :=
  frobeniusTower_get value count ⟨i, hi⟩

/-- Every term's Frobenius exponent is bounded by the sum of its stages' shifts. -/
theorem frobTerms_exponent_le (stages : List (Nat × E)) (term : E × Nat)
    (member : term ∈ RingSwitch.frobTerms stages) : term.2 ≤ (stages.map Prod.fst).sum := by
  induction stages generalizing term with
  | nil =>
    simp only [RingSwitch.frobTerms, List.mem_singleton] at member
    subst term
    exact Nat.le_refl _
  | cons stage stages ih =>
    simp only [RingSwitch.frobTerms, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨previous, previous_mem, equal | equal⟩ := member
    · subst term
      have bound := ih previous previous_mem
      simp only [List.map_cons, List.sum_cons]
      omega
    · subst term
      have bound := ih previous previous_mem
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Ring-switch weights share Frobenius towers and materialize only each lifted point. -/
def ringWeightEvaluated {n m : Nat} (lift : (Fin n → E) → Vector E m)
    (statement : RingSwitch.Statement n) (fs : Vector E 6) : Pcs.EvaluatedWeight m :=
  let stages := RingSwitch.ringStages fs
  let count := (stages.map Prod.fst).sum
  let powers := Vector.ofFn fun i : Fin n => frobeniusTower (statement.point i) count
  .combine ((RingSwitch.frobTerms stages).attach.map fun term =>
    let point := lift (fun i => (powers[i])[term.val.2]'(by
      exact Nat.lt_succ_of_le (frobTerms_exponent_le stages term.val term.property)))
    (term.val.1, Pcs.EvaluatedWeight.eq (fun i => point[i])))

/-- The ring-switch evaluator erases to the shared-table specification. -/
theorem ringEvaluated_table {n m : Nat} (lift : (Fin n → E) → Vector E m)
    (statement : RingSwitch.Statement n) (fs : Vector E 6) :
    (ringWeightEvaluated lift statement fs).table = RingSwitch.ringWeightWith (fun point i => (lift point)[i]) statement fs := by
  funext u
  rw [RingSwitch.ringWeightWith_eq]
  simp only [ringWeightEvaluated, Pcs.EvaluatedWeight.combine, List.map_map, Function.comp_def,
    Pcs.EvaluatedWeight.eq_table, Fin.getElem_fin, Vector.getElem_ofFn]
  simp only [frobeniusTower_get_nat, Fin.eta]
  rw [List.attach_map_val (f := fun term : E × Nat =>
    term.1 * Whir.eqWeight (fun j : Fin m => (lift (fun i => statement.point i ^ 2 ^ term.2))[j.val]) u)]

/-- Retain the ring-switch, physical and packed-word claims as factored evaluators. -/
def openingClaimsEvaluated {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) (input : Semantics.PublicInput) (out : Compose.OuterOutput p) :
    List (Pcs.EvaluatedClaim M) :=
  let transcript := out.1.2
  let statement := dsimp% only [Compose.sliceStatement, Keccak.Gkr.nextClaim]
    (Compose.sliceStatement transcript)
  let ring : Pcs.EvaluatedClaim M :=
    ⟨ringWeightEvaluated fast.packedLift statement out.2,
      RingSwitch.ringTarget statement out.2⟩
  let physical := ((Compose.columnPool prog fast.layout input out.1.1.1.2 (some out.1.1.2)).filter
    (fun claim => decide (¬ Compose.virtualOutput claim))).map fast.columnClaim
  let wordPoint := fast.packedLift
    (Keccak.Gkr.appendSlot transcript.instancePoint transcript.openings.outputPoint)
  let word : Pcs.EvaluatedClaim M := ⟨.eq (fun i => wordPoint[i]),
      transcript.openings.outputValue⟩
  ring :: (physical ++ [word])

/-- Erasing evaluators gives the original ordered physical opening pool exactly. -/
theorem openingClaimsEvaluated_eq {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) (input : Semantics.PublicInput) (out : Compose.OuterOutput p) :
    (openingClaimsEvaluated fast input out).map Pcs.EvaluatedClaim.claim =
      openingClaims fast.setup input out := by
  unfold openingClaimsEvaluated openingClaims
  rw [List.map_cons, List.map_append, List.map_map, List.map_singleton]
  congr 1
  · exact congrArg (fun weight => (⟨weight, _⟩ : Whir.Claim E M)) (ringEvaluated_table _ _ _)
  · congr 1
    apply congrArg List.singleton
    exact congrArg (fun weight => (⟨weight, out.1.2.openings.outputValue⟩ : Whir.Claim E M))
      (Pcs.cachedEqWeight_eq _).symm

/-- Check the public equations, factored WHIR identities and exact authenticated query batches. -/
def openingCheckFast {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) (input : Semantics.PublicInput)
    (proof : StandardBcs.FSProof PUnit Commit.Digest Openings (fun _ => fast.setup.presentation.coin)) : Bool :=
  let setup := fast.setup
  let prepared := preparePath setup.presentation proof.2.1 proof.2.2 0
  let path := prepared.path
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p)
    (Whir.opening E setup.schedule) path.2
  let out := outerOutput prog setup.layout p parts.1
  @decide (publicAccepted prog setup.layout out.1.1.1.2 out.1.2)
      (publicDecidable prog setup.layout out.1.1.1.2 out.1.2) &&
    Pcs.acceptsBaseEvaluated fast.schedule path.1
      (openingClaimsEvaluated fast input out) parts.2 &&
    decide (proof.2.2.map OpeningBatch.queries = whirQueries setup.schedule parts.2) &&
    decide (proof.2.2.length = prepared.treeCount) && prepared.authenticated.get

/-- Factored opening checks make exactly the original verifier's acceptance decision. -/
theorem openingCheckFast_eq {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) (input : Semantics.PublicInput)
    (proof : StandardBcs.FSProof PUnit Commit.Digest Openings (fun _ => fast.setup.presentation.coin)) :
    openingCheckFast fast input proof =
      @decide (openingAccepted fast.setup input proof) (openingDecidable fast.setup input proof) := by
  apply Bool.eq_iff_iff.mpr
  simp only [openingCheckFast, openingAccepted, Bool.and_eq_true, decide_eq_true_eq,
    Pcs.acceptsBaseEvaluated_eq, Pcs.acceptsEvaluated_eq, openingClaimsEvaluated_eq, Pcs.acceptsCached_eq,
    preparePath_opened, preparePath_count, preparePath_authenticated]
  tauto

/-- Replay the original transcript and perform the certified factored opening checks. -/
def checkFast {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) (bytecode : ByteArray) (input : Semantics.PublicInput)
    (body : ProofBody fast.setup) : Bool :=
  let checked := deployedChecked fast.setup bytecode input body
  decide (bytecode = fast.programImage) && checked.2 && openingCheckFast fast input checked.1

/-- Native checking preserves the exact predicate used by compiled byte acceptance. -/
theorem checkFast_eq {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) (bytecode : ByteArray) (input : Semantics.PublicInput)
    (body : ProofBody fast.setup) : checkFast fast bytecode input body = check fast.setup bytecode input body := by
  simp only [checkFast, check, deployedChecked_proof, deployedChecked_valid, openingCheckFast_eq, fast.programImage_eq]

/-- Verify exact production proof bytes without materializing WHIR opening-weight tables. -/
def verifyBytesFast {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) (setup statement bytecode : ByteArray) (bytes : ProofBytes) : Bool :=
  setup == setupBytes fast.setup &&
    match parsePublicInput statement with
    | none => false
    | some publicInput =>
      match parse fast.setup bytes with
      | none => false
      | some proof => checkFast fast bytecode publicInput proof

/-- Every byte string receives exactly the specification verifier's decision. -/
theorem verifyBytesFast_eq {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) (setup statement bytecode : ByteArray) (bytes : ProofBytes) :
    verifyBytesFast fast setup statement bytecode bytes = verifyBytes fast.setup setup statement bytecode bytes := by
  simp only [verifyBytesFast, verifyBytes, checkFast_eq]
  rfl

/-- Verify production bytes with public row counts materialized before parsing and replay. -/
def verifyBytesFastCached {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) (setup statement bytecode : ByteArray) (bytes : ProofBytes) : Bool :=
  let cached := fast.cacheLayout
  dsimp% only [verifyBytesFast] (verifyBytesFast cached setup statement bytecode bytes)

/-- Public count materialization preserves the decision on every supplied byte string. -/
@[csimp] theorem verifyBytesFast_cached : @verifyBytesFast = @verifyBytesFastCached := by
  funext prog M p fast setup statement bytecode bytes
  change verifyBytesFast fast setup statement bytecode bytes =
    verifyBytesFast fast.cacheLayout setup statement bytecode bytes
  rw [FastSetup.cacheLayout_eq]

/-- Exact byte acceptance transfers through the same compiled-protocol theorem. -/
theorem verifyBytesFast_acceptance {prog : Semantics.Program} {input : Semantics.PublicInput}
    {M p : Nat} (params : Compose.Parameters prog input M p) (fast : FastSetup prog M p)
    (setup_eq : fast.setup = setupData params) (setup statement bytecode : ByteArray)
    (bytes : ProofBytes)
    (accepted : verifyBytesFast fast setup statement bytecode bytes = true) :
    ∃ proof, parse (setupData params) bytes = some proof ∧
      Compiled.verify (paramsFor params (statementInput statement)) bytecode
        (compiled (setupData params) bytecode (statementInput statement) proof) := by
  rw [verifyBytesFast_eq, setup_eq] at accepted
  exact verifyBytes_acceptance params setup statement bytecode bytes accepted

end LeanVmSecurity.Wire

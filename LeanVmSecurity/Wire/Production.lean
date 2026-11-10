/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Announcement
public import LeanVmSecurity.Wire.FastVerifier
public import LeanVmSecurity.Instance.EvaluatedClaims

/-! Certified factored verification at the production parameters discovered in a proof. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Semantics

/-- Factored query evaluators for the production six-then-four folding ladder. -/
def evaluatedLadder (queries : ℕ → ℕ) (vars fold rate : ℕ)
    (hvars : fold + 2 ≤ vars) (_hfold : 0 < fold) (hrate : 0 < rate)
    (hdim : vars - fold + rate ≤ 63) : Pcs.EvaluatedSchedule vars := by
  let tail := vars - fold
  have heq : fold + tail = vars := by dsimp only [tail]; omega
  have hd : tail + rate ≤ 64 := by dsimp only [tail]; omega
  let enc := Pcs.evaluatedEncoding tail rate hd
  by_cases last : tail ≤ 5
  · exact heq ▸ .last fold tail enc (queries rate)
  · let next := evaluatedLadder queries tail 4 (rate + 3) (by dsimp only [tail] at *; omega)
      (by decide) (by omega) (by dsimp only [tail] at *; omega)
    exact heq ▸ .more fold enc (queries rate) next
termination_by vars
decreasing_by omega

/-- Dimension transport commutes with erasing query evaluators. -/
private theorem evaluatedSchedule_cast {a b : ℕ} (equal : a = b) (schedule : Pcs.EvaluatedSchedule a) :
    ((equal ▸ schedule) : Pcs.EvaluatedSchedule b).schedule = equal ▸ schedule.schedule := by
  subst b
  rfl

/-- Dimension transport commutes with projecting a certified schedule. -/
private theorem certifiedSchedule_cast {a b rate : ℕ} (equal : a = b)
    (schedule : Instance.CertifiedSchedule a rate) :
    ((equal ▸ schedule) : Instance.CertifiedSchedule b rate).schedule = equal ▸ schedule.schedule := by
  subst b
  rfl

/-- Erasing the factored evaluators gives the certified production ladder for every Johnson profile. -/
theorem evaluatedLadder_schedule (choices : Instance.JohnsonChoices) (queries : ℕ → ℕ)
    (vars fold rate : ℕ) (hvars : fold + 2 ≤ vars) (hfold : 0 < fold) (hrate : 0 < rate)
    (hdim : vars - fold + rate ≤ 63) :
    (evaluatedLadder queries vars fold rate hvars hfold hrate hdim).schedule =
      (Instance.ladder choices queries vars fold rate hvars hfold hrate hdim).schedule := by
  rw [evaluatedLadder, Instance.ladder]
  split
  · rw [evaluatedSchedule_cast, certifiedSchedule_cast]
    rfl
  · rw [evaluatedSchedule_cast, certifiedSchedule_cast]
    have same := evaluatedLadder_schedule choices queries (vars - fold) 4 (rate + 3)
      (by omega) (by decide) (by omega) (by omega)
    exact congrArg (fun rest : Whir.Schedule K (vars - fold) =>
      (show fold + (vars - fold) = vars by omega) ▸
        Whir.Schedule.more fold (Pcs.encoding (vars - fold) rate (by omega)) (queries rate) rest) same

termination_by vars
decreasing_by omega

/-- The production query table with factored evaluators, selected by checked dimensions and rate. -/
def evaluatedProduction (vars rate : ℕ) (hvars : 15 ≤ vars ∧ vars ≤ 28)
    (hrate : 1 ≤ rate ∧ rate ≤ 4) : Pcs.EvaluatedSchedule vars :=
  evaluatedLadder (fun currentRate => Instance.productionQuery
    ⟨rate - 1, by omega⟩ ⟨vars - 15, by omega⟩ ((currentRate - rate) / 3)) vars 6 rate
    (by omega) (by decide) (by omega)
    ((Instance.productionDomain_bounds vars rate hvars hrate).2.trans (by decide))

/-- The evaluated production schedule is the exact schedule used by `Instance.parameters`. -/
theorem evaluatedProduction_schedule (choices : Instance.JohnsonChoices) (vars rate : ℕ)
    (hvars : 15 ≤ vars ∧ vars ≤ 28) (hrate : 1 ≤ rate ∧ rate ≤ 4) :
    (evaluatedProduction vars rate hvars hrate).schedule =
      (Instance.productionSchedule choices vars rate hvars hrate).schedule :=
  evaluatedLadder_schedule choices _ _ _ _ _ _ _ _

/-- Factored physical and query evaluators at one proof's checked production announcement. -/
def productionFastSetupFromImage (prog : Program) (image : ByteArray)
    (image_eq : image = Commit.programBytes prog) (announcement : Compiled.CheckedAnnouncement prog) :
    FastSetup prog (Instance.stackVars prog announcement.val.layout) (Instance.packs announcement.val.layout) :=
  let layout := announcement.val.layout
  let schedule := evaluatedProduction (Instance.stackVars prog layout) announcement.val.rate
    announcement.property.2.2 announcement.property.2.1
  let columns := Instance.columnEvaluatedShared prog layout
  let lift := Instance.pieceLiftEvaluator prog layout .keccak
  let permutation := Compose.initialPermutation schedule.schedule
  { programImage := image
    programImage_eq := image_eq
    layout := layout
    columnClaim := fun claim => Instance.permuteEvaluated permutation (columns claim)
    packedLift := fun point =>
      let lifted := lift (Vector.cast (Instance.packed_height prog layout).symm (Vector.ofFn point))
      Vector.ofFn fun i => lifted[permutation i]
    schedule := schedule
    initialRowWords := ((Instance.blocks prog layout).total + 2 ^ (Instance.stackVars prog layout - schedule.schedule.lanes) - 1) /
      2 ^ (Instance.stackVars prog layout - schedule.schedule.lanes) }

/-- Factored physical and query evaluators with the program's canonical public image. -/
def productionFastSetup (prog : Program) (announcement : Compiled.CheckedAnnouncement prog) :
    FastSetup prog (Instance.stackVars prog announcement.val.layout) (Instance.packs announcement.val.layout) :=
  productionFastSetupFromImage prog (Commit.programBytes prog) rfl announcement

/-- Reusing a certified program image preserves the complete fast setup. -/
theorem productionFastSetupFromImage_eq (prog : Program) (image : ByteArray)
    (image_eq : image = Commit.programBytes prog) (announcement : Compiled.CheckedAnnouncement prog) :
    productionFastSetupFromImage prog image image_eq announcement = productionFastSetup prog announcement := by
  subst image
  rfl

/-- Fast verification uses precisely the runtime projection of the announcement's certified parameters. -/
theorem productionFastSetup_setup (prog : Program) (announcement : Compiled.CheckedAnnouncement prog)
    (choices : Instance.JohnsonChoices) (input : PublicInput) :
    (productionFastSetup prog announcement).setup = setupData (announcement.params choices input) := by
  unfold productionFastSetup productionFastSetupFromImage FastSetup.setup
  dsimp only
  simp only [evaluatedProduction_schedule choices]
  change SetupData.mk _ _ _ _ _ = SetupData.mk _ _ _ _ _
  congr 1
  · funext claim
    rw [Instance.permuteEvaluated_claim, Instance.columnEvaluatedShared_eq, Instance.columnEvaluated_claim]
    rfl
  · funext point i
    simp only [Vector.getElem_ofFn, Fin.getElem_fin]
    rfl

/-- Discover the announcement, reject failed caps and verify at its exact production parameters. -/
def verifyProductionBytes (prog : Program) (statement bytecode : ByteArray) (bytes : ProofBytes) : Bool :=
  match parseAnnouncement bytes with
  | none => false
  | some announcement =>
    if valid : announcement.Valid prog then
      let fast := productionFastSetup prog ⟨announcement, valid⟩
      verifyBytesFast fast (setupBytes fast.setup) statement bytecode bytes
    else false

/-- Prepare a program's canonical image once before verifying any of its statements. -/
@[macro_inline] def productionVerifier (loaded : Commit.LoadedProgram) : ByteArray → ByteArray → ProofBytes → Bool :=
  let prog := loaded.program
  let image := loaded.bytes
  fun statement bytecode bytes =>
    match parseAnnouncement bytes with
    | none => false
    | some announcement =>
      if valid : announcement.Valid prog then
        let fast := productionFastSetupFromImage prog image loaded.bytes_eq ⟨announcement, valid⟩
        verifyBytesFast fast (setupBytes fast.setup) statement bytecode bytes
      else false

/-- The reusable program verifier makes the original decision on every supplied byte string. -/
theorem productionVerifier_eq (loaded : Commit.LoadedProgram) :
    productionVerifier loaded = verifyProductionBytes loaded.program := by
  funext statement bytecode bytes
  simp only [productionVerifier, loaded.bytes_eq, verifyProductionBytes, productionFastSetup]

/-- Factored verification accepts only proofs verified under their own successful `paramsOf`. -/
theorem verifyProductionBytes_acceptance (prog : Program) (choices : Instance.JohnsonChoices)
    (statement bytecode : ByteArray) (bytes : ProofBytes)
    (accepted : verifyProductionBytes prog statement bytecode bytes = true) :
    ∃ (announcement : Compiled.Announcement) (vars packs : ℕ) (params : Compose.Parameters prog (statementInput statement) vars packs),
      parseAnnouncement bytes = some announcement ∧
      Compiled.paramsOf prog choices (statementInput statement) announcement = some ⟨vars, packs, params⟩ ∧
      ∃ proof, parse (setupData params) bytes = some proof ∧
        Compiled.verify params bytecode (compiled (setupData params) bytecode (statementInput statement) proof) := by
  cases parsed : parseAnnouncement bytes with
  | none => simp only [verifyProductionBytes, parsed, Bool.false_eq_true] at accepted
  | some announcement =>
    by_cases valid : announcement.Valid prog
    · let checked : Compiled.CheckedAnnouncement prog := ⟨announcement, valid⟩
      have verified := verifyBytesFast_acceptance (checked.params choices (statementInput statement))
        (productionFastSetup prog checked) (productionFastSetup_setup prog checked choices _) _ _ _ bytes
        (by simpa only [verifyProductionBytes, parsed, valid, ↓reduceDIte] using accepted)
      refine ⟨announcement, _, _, checked.params choices (statementInput statement), rfl, ?_, ?_⟩
      · simp only [Compiled.paramsOf, valid, ↓reduceDIte, checked]
      · exact verified
    · simp only [verifyProductionBytes, parsed, valid, ↓reduceDIte, Bool.false_eq_true] at accepted

end LeanVmSecurity.Wire

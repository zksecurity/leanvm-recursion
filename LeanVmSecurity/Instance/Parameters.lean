/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Bounds
public import LeanVmSecurity.Instance.Ring
public import LeanVmSecurity.Instance.Cached
public import LeanVmSecurity.Instance.Schedule
public import LeanVmSecurity.Compose.Certificate
public import LeanVmSecurity.Compose.Coordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

/-! Concrete physical leanVM parameters for the ideal-oracle composed certificate. -/

@[expose] public section

namespace LeanVmSecurity.Instance

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp


/-- The concrete aligned physical stack discharges every logical, packing and semantic obligation. -/
def stackLayout (prog : Program) (layout : Layout) (valid : layout.Valid) :
    Compose.StackLayout prog layout (stackVars prog layout) (packs layout) where
  interpret := interpretShared prog layout
  ring := ring prog layout
  bits := bits prog layout
  columnClaim := columnClaimFast prog layout
  keccakHeight := keccak_height layout
  fits := by simpa only [interpretShared_eq] using interpret_fits prog layout valid
  column_correct := by
    simpa only [interpretShared_eq, ← columnClaim_code] using column_correct prog layout valid
  virtual_correct := by simpa only [interpretShared_eq] using virtual_correct prog layout
  slices_correct := slices_correct prog layout
  packed_correct := packed_correct prog layout
  keccak_semantics := by simpa only [interpretShared_eq] using keccak_semantics prog layout

/-- Both schedule interfaces read the same initial inverse-rate exponent. -/
theorem initialRate_scheduleRate : {vars : ℕ} → (schedule : Whir.Schedule K vars) →
    Compose.initialRate schedule = scheduleRate schedule
  | _, .last _ _ _ _ => rfl
  | _, .more _ _ _ _ => rfl

/-- Concrete production parameters, for every announced layout satisfying the verifier's public caps. -/
def parameters (layout : Layout) (prog : Program) (input : PublicInput)
    (valid : layout.Valid) (rate : ℕ) (hrate : 1 ≤ rate ∧ rate ≤ 4)
    (hstack : 15 ≤ stackVars prog layout ∧ stackVars prog layout ≤ 28) (choices : JohnsonChoices) :
    Compose.Parameters prog input (stackVars prog layout) (packs layout) := by
  let certified := productionSchedule choices (stackVars prog layout) rate hstack hrate
  refine
    { layout := layout
      stack := (stackLayout prog layout valid).permute (Compose.initialPermutation certified.schedule)
      placed := (blocks prog layout).total
      placed_le := blocks_fit prog layout
      schedule := certified.schedule
      johnson := certified.johnson
      valid := certified.valid
      initialRate_le := ?_
      decoder := certified.decoder
      correct := certified.correct
      decoders := certified.decoders
      familyCorrect := certified.familyCorrect }
  rw [initialRate_scheduleRate, certified.headRate]
  exact hrate.2

/-- The composed parameters preserve the announced initial inverse-rate exponent. -/
theorem parameters_initialRate (layout : Layout) (prog : Program) (input : PublicInput)
    (valid : layout.Valid) (rate : ℕ) (hrate : 1 ≤ rate ∧ rate ≤ 4)
    (hstack : 15 ≤ stackVars prog layout ∧ stackVars prog layout ≤ 28) (choices : JohnsonChoices) :
    Compose.initialRate (parameters layout prog input valid rate hrate hstack choices).schedule = rate := by
  change Compose.initialRate (productionSchedule choices (stackVars prog layout) rate hstack hrate).schedule = rate
  rw [initialRate_scheduleRate, productionSchedule_headRate]

/-- The composed parameters preserve the exact production query ladder. -/
theorem parameters_queries (layout : Layout) (prog : Program) (input : PublicInput)
    (valid : layout.Valid) (rate : ℕ) (hrate : 1 ≤ rate ∧ rate ≤ 4)
    (hstack : 15 ≤ stackVars prog layout ∧ stackVars prog layout ≤ 28) (choices : JohnsonChoices) :
    scheduleQueries (parameters layout prog input valid rate hrate hstack choices).schedule =
      productionQueries ⟨rate - 1, by omega⟩ ⟨stackVars prog layout - 15, by omega⟩ :=
  productionSchedule_queries choices (stackVars prog layout) rate hstack hrate

/-- Knowledge soundness for leanVM's concrete stack, ladder and certified GS decoders under the checked production setup caps. -/
theorem knowledgeSoundness (layout : Layout) (prog : Program) (input : PublicInput)
    (valid : layout.Valid) (rate : ℕ) (hrate : 1 ≤ rate ∧ rate ≤ 4)
    (hstack : 15 ≤ stackVars prog layout ∧ stackVars prog layout ≤ 28)
    (prover : Retained.Strategy (Compose.protocol (parameters layout prog input valid rate hrate hstack standardChoices)).tree
      (Compose.protocol (parameters layout prog input valid rate hrate hstack standardChoices)).roles) :
    Pr{let path ← Retained.play (Compose.protocol (parameters layout prog input valid rate hrate hstack standardChoices)).roles (Compose.certificate (parameters layout prog input valid rate hrate hstack standardChoices)).challenges prover}[
      Retained.Failure (Compose.certificate (parameters layout prog input valid rate hrate hstack standardChoices)).extractor path] ≤
      Compose.totalError prog layout (packs layout) (parameters layout prog input valid rate hrate hstack standardChoices).schedule
        (parameters layout prog input valid rate hrate hstack standardChoices).security Compose.openingClaimBound :=
  Compose.knowledgeSoundness (parameters layout prog input valid rate hrate hstack standardChoices) prover

/-- A good extraction path yields a valid execution represented by the same extracted physical stack. -/
theorem extracted_execution (layout : Layout) (prog : Program) (input : PublicInput)
    (valid : layout.Valid) (rate : ℕ) (hrate : 1 ≤ rate ∧ rate ≤ 4)
    (hstack : 15 ≤ stackVars prog layout ∧ stackVars prog layout ≤ 28) (choices : JohnsonChoices) (bytecode : WellFormedBytecode prog)
    (path : (Compose.protocol (parameters layout prog input valid rate hrate hstack choices)).tree.ExecutionPath)
    (witness : ((Compose.certificate (parameters layout prog input valid rate hrate hstack choices)).extractor.terminalState path).Witness)
    (terminal : ((Compose.certificate (parameters layout prog input valid rate hrate hstack choices)).extractor.terminalState path).holds witness)
    (good : ¬ (Compose.certificate (parameters layout prog input valid rate hrate hstack choices)).extractor.BadChallengeOnPath
      (Compose.protocol (parameters layout prog input valid rate hrate hstack choices)).roles path witness) :
    let assignment := ((parameters layout prog input valid rate hrate hstack choices).stack.interpret
      ((Compose.certificate (parameters layout prog input valid rate hrate hstack choices)).extractor.extractWitness
        path witness)).execution
    ∃ result : Arithmetization.RecoveredExecution assignment,
      Arithmetization.recoverExecution assignment = some result ∧ result.Correct input :=
  Compose.extracted_execution (parameters layout prog input valid rate hrate hstack choices) bytecode path witness terminal good

end LeanVmSecurity.Instance

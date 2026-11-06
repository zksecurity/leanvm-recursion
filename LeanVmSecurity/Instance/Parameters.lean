/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Bounds
public import LeanVmSecurity.Instance.Ring
public import LeanVmSecurity.Instance.Semantics
public import LeanVmSecurity.Instance.Schedule
public import LeanVmSecurity.Compose.Certificate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

/-! Concrete physical leanVM parameters for the ideal-oracle composed certificate. -/

@[expose] public section

namespace LeanVmSecurity.Instance

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp

noncomputable section

/-- The concrete aligned physical stack discharges every logical, packing and semantic obligation. -/
def stackLayout (prog : Program) (layout : Layout) (valid : layout.Valid) :
    Compose.StackLayout prog layout (stackVars prog layout) (packs layout) where
  interpret := interpret prog layout
  ring := ring prog layout
  bits := bits prog layout
  columnClaim := columnClaim prog layout
  keccakHeight := keccak_height layout
  fits := interpret_fits prog layout valid
  column_correct := column_correct prog layout valid
  virtual_correct := virtual_correct prog layout
  slices_correct := slices_correct prog layout
  packed_correct := packed_correct prog layout
  keccak_semantics := keccak_semantics prog layout

/-- Both schedule interfaces read the same initial inverse-rate exponent. -/
theorem initialRate_scheduleRate : {vars : ℕ} → (schedule : Whir.Schedule K vars) →
    Compose.initialRate schedule = scheduleRate schedule
  | _, .last _ _ _ _ => rfl
  | _, .more _ _ _ _ => rfl

/-- Concrete production parameters, for every announced layout satisfying the verifier's public caps. -/
def parameters (layout : Layout) (prog : Program) (input : PublicInput)
    (valid : layout.Valid) (choices : JohnsonChoices) :
    Compose.Parameters prog input (stackVars prog layout) (packs layout) := by
  let certified := productionSchedule choices (stackVars prog layout) (stackVars_min prog layout valid)
    (by have := stackVars_max prog layout valid; omega)
  refine
    { layout := layout
      stack := stackLayout prog layout valid
      schedule := certified.schedule
      security := certified.security
      valid := certified.valid
      initialRate_le := ?_
      decoder := certified.decoder
      correct := certified.correct }
  rw [initialRate_scheduleRate, certified.headRate]
  decide

/-- Knowledge soundness for leanVM's concrete stack, ladder and classical decoder under only public setup caps. -/
theorem knowledgeSoundness (layout : Layout) (prog : Program) (input : PublicInput)
    (valid : layout.Valid) (queries : ℕ → ℕ → ℕ)
    (prover : Retained.Strategy (Compose.protocol (parameters layout prog input valid (standardChoices queries))).tree
      (Compose.protocol (parameters layout prog input valid (standardChoices queries))).roles) :
    Pr{let path ← Retained.play (Compose.protocol (parameters layout prog input valid (standardChoices queries))).roles (Compose.certificate (parameters layout prog input valid (standardChoices queries))).challenges prover}[
      Retained.Failure (Compose.certificate (parameters layout prog input valid (standardChoices queries))).extractor path] ≤
      Compose.totalError prog layout (packs layout) (parameters layout prog input valid (standardChoices queries)).schedule
        (parameters layout prog input valid (standardChoices queries)).security Compose.openingClaimBound :=
  Compose.knowledgeSoundness (parameters layout prog input valid (standardChoices queries)) prover

/-- A good extraction path yields a valid execution represented by the same extracted physical stack. -/
theorem extracted_execution (layout : Layout) (prog : Program) (input : PublicInput)
    (valid : layout.Valid) (choices : JohnsonChoices) (bytecode : WellFormedBytecode prog)
    (path : (Compose.protocol (parameters layout prog input valid choices)).tree.ExecutionPath)
    (witness : ((Compose.certificate (parameters layout prog input valid choices)).extractor.terminalState path).Witness)
    (terminal : ((Compose.certificate (parameters layout prog input valid choices)).extractor.terminalState path).holds witness)
    (good : ¬ (Compose.certificate (parameters layout prog input valid choices)).extractor.BadChallengeOnPath
      (Compose.protocol (parameters layout prog input valid choices)).roles path witness) :
    ∃ trace : Trace prog, ValidExecution prog input trace ∧
      Arithmetization.AssignmentRepresents
        (interpret prog layout ((Compose.certificate (parameters layout prog input valid choices)).extractor.extractWitness
          path witness)).execution trace :=
  Compose.extracted_execution (parameters layout prog input valid choices) bytecode path witness terminal good

end
end LeanVmSecurity.Instance

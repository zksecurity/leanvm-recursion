/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Whir

/-! The executable verifier setup retains only runtime data; security radii and extraction decoders belong to the soundness parameters. -/

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security

/-- All fixed data that the byte verifier reads while checking an execution proof. -/
structure SetupData (prog : Semantics.Program) (vars packs : ℕ) where
  /-- The announced memory size and executed table prefixes. -/
  layout : Layout
  /-- Physical column openings in the committed stack. -/
  columnClaim : ColumnClaim → Whir.Claim E vars
  /-- The point selecting the packed Keccak region. -/
  packedLift : (Fin (packs + 10) → E) → Fin vars → E
  /-- The production folding ladder, encodings and query counts. -/
  schedule : Whir.Schedule K vars
  /-- Live words per initial authenticated leaf. -/
  initialRowWords : ℕ

/-- Forget analysis-only data without changing any verifier input. -/
def setupData {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) : SetupData prog M p :=
  ⟨params.layout, params.stack.columnClaim, params.stack.ring.lift, params.schedule, params.initialRowWords⟩

/-- The fixed eight announced scalars, including the inverse-rate exponent. -/
def SetupData.scalars {prog : Semantics.Program} {M p : ℕ} (setup : SetupData prog M p) : Fin 8 → E :=
  fun i => E.ofLimbs (K.ofBits
    (if i.val = 0 then setup.layout.memoryLog
     else if h : i.val < 7 then setup.layout.executed ⟨i.val - 1, by omega⟩
     else Compose.initialRate setup.schedule)) 0 0

/-- The ideal protocol has the runtime setup's exact physical and folding dimensions. -/
def SetupData.protocol {prog : Semantics.Program} {M p : ℕ} (setup : SetupData prog M p) : Protocol :=
  .oracle (Whir.oracleMessage K setup.schedule)
    (Compose.appendProtocol (Compose.outerProtocol prog setup.layout p) (Whir.opening E setup.schedule))

/-- Production reads, draws and checks for the fixed runtime setup. -/
def SetupData.presentation {prog : Semantics.Program} {M p : ℕ} (setup : SetupData prog M p) :
    Presentation setup.protocol :=
  .announce fieldEvents (fun scalars => scalars = setup.scalars ∧ setup.layout.Valid ∧
    1 ≤ Compose.initialRate setup.schedule ∧ Compose.initialRate setup.schedule ≤ 4) fun _ =>
    .merkle (baseLayout setup.schedule (2 ^ setup.schedule.lanes))
      ((outerPresentation prog setup.layout p).append (whirPresentation setup.schedule))

/-- The runtime presentation is precisely the compiled presentation of the certified setup. -/
theorem setupData_presentation {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :
    (setupData params).presentation = Compiled.presentation params := rfl

end LeanVmSecurity.Wire

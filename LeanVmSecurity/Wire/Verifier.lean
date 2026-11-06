/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Checks
public import LeanVmSecurity.Wire.PublicInput

/-! Byte verification at the fixed setup shape, seeded by the adversary's exact statement bytes. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security

section

/-- The externally indexed setup's eight announced scalar encodings. -/
def setupBytes {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) : ByteArray :=
  ⟨((List.ofFn setup.scalars).flatMap scalarBytes).toArray⟩

/-- Run production scalar reads and checks, requiring exact setup and public-input framing. -/
def verifyBytes {prog : Semantics.Program} {M p : ℕ}
    (config : SetupData prog M p) (setup statement bytecode : ByteArray)
    (bytes : ProofBytes) : Bool :=
  setup == setupBytes config &&
    match parsePublicInput statement with
    | none => false
    | some publicInput =>
      match parse config bytes with
      | none => false
      | some proof => check config bytecode publicInput proof

/-- Acceptance transfers from exact production proof bytes to the compiled typed proof. -/
theorem verifyBytes_acceptance {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (setup statement bytecode : ByteArray)
    (bytes : ProofBytes) (accepted : verifyBytes (setupData params) setup statement bytecode bytes = true) :
    ∃ proof, parse (setupData params) bytes = some proof ∧
      Compiled.verify (paramsFor params (statementInput statement)) bytecode
        (compiled (setupData params) bytecode (statementInput statement) proof) := by
  simp only [verifyBytes, Bool.and_eq_true] at accepted
  cases parsedInput : parsePublicInput statement with
  | none =>
      simp only [parsedInput, Bool.false_eq_true] at accepted
      exact accepted.2.elim
  | some publicInput =>
      have projection := statementInput_of_parse parsedInput
      rw [projection]
      cases parsed : parse (setupData params) bytes with
      | none =>
          simp only [parsedInput, parsed, Bool.false_eq_true] at accepted
          exact accepted.2.elim
      | some proof =>
          refine ⟨proof, rfl, (check_iff (paramsFor params publicInput) _ _).mp ?_⟩
          change check (setupData params) bytecode publicInput proof = true
          simpa only [parsedInput, parsed] using accepted.2

end
end LeanVmSecurity.Wire

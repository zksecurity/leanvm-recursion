/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls

/-! Complete call-site certificates check source specialization, arbitrary frame pointers, saves and return control. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestCalls
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open Dsl

/-- The source function has a Const result and a runtime scalar argument. -/
def source : Func := ⟨"f", [⟨"N", .const⟩, ⟨"x", .runtime .scalar⟩], [.scalar],
  [.return_ 1 [.var "N"]], false⟩

/-- The call advises its callee frame in cell nine and uses the compiler's two save modes. -/
def raw : Array Pinned.RawInstruction := #[
  .set 3 1 0 0, .set 4 (gpow 8).toBitVec.toNat 0 0,
  .deref 9 2 2 .cell, .deref 9 1 0 .fp, .deref 9 0 0 .pc, .jump 3 4 9,
  .deref 9 3 5 .cell, .set 0 0 0 0,
  .set 3 7 0 0, .set 4 1 0 0, .jump 4 0 1]

/-- Runtime ABI metadata fixes the compiled entry, argument cell and return cell. -/
def compiled : Compiler.Function := ⟨⟨"f__N7", [⟨"x", .runtime .scalar⟩], [.scalar], [], false⟩,
  8, 3, 5, [("x", 2, 1)], 1, 1⟩

/-- The caller's argument is located at its exact second frame cell. -/
def caller : FrameMap := [("arg", ⟨none, .scalar 2⟩)]

/-- The certificate checks the callee body computed from the source Const argument. -/
def certificate : RuntimeCallCertificate := {
  code := ((raw.extract 0 5).toList).map (·.instruction)
  condition := 3
  destination := 4
  frame := 9
  frameProof := .premise 0
  conditionProof := .premise 0
  destinationProof := .premise 1
  pcProof := .premise 4
  fpProof := .premise 3
  callee := {
    compiled := compiled
    parameters := [.const, .runtime (.scalar 2) .encoded (.scalar (.symm (.premise 2)))]
    body := ⟨.returned [.scalar (.constant (literal 7))], [.scalar (.symm (.premise 0))], 4, .premise 1⟩ } }

#guard (checkRuntimeCall ⟨[source], []⟩ raw 0 caller [] [] "f" [.lit 7, .var "arg"] certificate).isSome
#guard (checkRuntimeCall ⟨[source], []⟩ raw 0 caller [] [] "f" [.lit 8, .var "arg"] certificate).isNone
#guard (checkRuntimeCall ⟨[source], []⟩ raw 0 caller [] [] "f" [.lit 7] certificate).isNone
#guard (checkRuntimeCall ⟨[source], []⟩ raw 0 caller [] [] "f" [.lit 7, .var "arg"]
  { certificate with condition := 2 }).isNone
#guard (checkRuntimeCall ⟨[source], []⟩ raw 0 caller [] [] "f" [.lit 7, .var "arg"]
  { certificate with pcProof := .premise 1 }).isNone
#guard (checkRuntimeCall ⟨[source], []⟩ raw 0 caller [] [] "f" [.lit 7, .var "arg"]
  { certificate with fpProof := .premise 4 }).isNone
#guard (checkRuntimeCall ⟨[source], []⟩ raw 0 caller [] [] "f" [.lit 7, .var "arg"]
  { certificate with frame := 8 }).isNone
#guard (checkRuntimeCall ⟨[source], []⟩ (raw.set! 8 (.set 3 8 0 0)) 0 caller [] [] "f" [.lit 7, .var "arg"]
  certificate).isNone
#guard (checkRuntimeCall ⟨[{ source with inline := true }], []⟩ raw 0 caller [] [] "f" [.lit 7, .var "arg"]
  certificate).isNone

end LeanVmSecurityTests.GuestCalls

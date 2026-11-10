/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.GuestCalls
meta import LeanVmSecurityTests.GuestCalls
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Flow
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Flow

/-! Complete caller certificates compose source invocation, exact callee ABI values and the caller's final return. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestFlow
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open Dsl

/-- The caller resumes at instruction six and returns through its own saved registers. -/
def raw : Array Pinned.RawInstruction := #[
  .set 3 1 0 0, .set 4 (gpow 11).toBitVec.toNat 0 0,
  .deref 9 2 2 .cell, .deref 9 1 0 .fp, .deref 9 0 0 .pc, .jump 3 4 9,
  .deref 9 3 5 .cell, .set 3 1 0 0, .set 6 1 0 0, .jump 6 0 1,
  .set 0 0 0 0, .set 3 7 0 0, .set 4 1 0 0, .jump 4 0 1]

/-- The complete caller body invokes the original Const template and returns one scalar. -/
def home : Compiler.Function := ⟨⟨"caller", [⟨"arg", .runtime .scalar⟩], [.scalar],
  [.call 1 "f" [.lit 7, .var "arg"], .return_ 2 [.lit 1]], false⟩,
  0, 10, 10, [("arg", 2, 1)], 1, 1⟩

/-- The callee metadata and call destination are rebased to the complete caller fixture. -/
def call : RuntimeCallCertificate := { GuestCalls.certificate with
  code := ((raw.extract 0 5).toList).map (·.instruction)
  callee := { GuestCalls.certificate.callee with compiled := { GuestCalls.compiled with entry := 11 } } }

/-- Every source operation and the complete final ABI return are checked. -/
def certificate : Flow.Certificate := .call call (.finish 4
  ⟨.returned [.scalar (.constant 1)], [.scalar (.symm (.premise 1))], 6, .premise 2⟩)

#guard Flow.check ⟨[GuestCalls.source], []⟩ raw home home.entry GuestCalls.caller [] [] home.source.body certificate
#guard !Flow.check ⟨[GuestCalls.source], []⟩ raw home home.entry GuestCalls.caller [] [] home.source.body
  (.call { call with pcProof := .premise 1 } (.finish 4
    ⟨.returned [.scalar (.constant 1)], [.scalar (.symm (.premise 1))], 6, .premise 2⟩))
#guard !Flow.check ⟨[GuestCalls.source], []⟩ raw home home.entry GuestCalls.caller [] [] home.source.body
  (.call call (.finish 3
    ⟨.returned [.scalar (.constant 1)], [.scalar (.symm (.premise 1))], 6, .premise 2⟩))
#guard !Flow.check ⟨[GuestCalls.source], []⟩ raw home home.entry GuestCalls.caller [] []
  [.call 1 "f" [.lit 8, .var "arg"], .return_ 2 [.lit 1]] certificate

end LeanVmSecurityTests.GuestFlow

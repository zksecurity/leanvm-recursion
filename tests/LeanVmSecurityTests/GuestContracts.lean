/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.GuestCalls
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractCalls
public meta import LeanVmSecurityTests.GuestCalls
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractCalls

/-! Reusable contracts bind complete specialized syntax, Const arguments and exact advised-frame ABI results. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestContracts
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open Dsl GuestCalls

/-- The complete callee source is the exact literal specialization of its original template. -/
def contract : ContractCalls.Contract := ⟨{ compiled with source := { compiled.source with body := [.return_ 1 [.lit 7]] } },
  [("N", ⟨some 7, .constant (7, 0, 0)⟩), ("x", ⟨none, .scalar 2⟩)], [], []⟩

/-- The call references a complete contract while retaining all original argument and register-save checks. -/
def call : ContractCalls.Certificate := {
  index := 0
  code := certificate.code
  condition := 3
  destination := 4
  frame := 9
  frameProof := .premise 0
  conditionProof := .premise 0
  destinationProof := .premise 1
  pcProof := .premise 4
  fpProof := .premise 3
  parameters := certificate.callee.parameters }

#guard (ContractCalls.check ⟨[source], []⟩ raw #[contract] 0 caller [] [] "f" [.lit 7, .var "arg"] call).isSome
#guard (ContractCalls.check ⟨[source], []⟩ raw #[contract] 0 caller [] [] "f" [.lit 8, .var "arg"] call).isNone
#guard (ContractCalls.check ⟨[source], []⟩ raw #[] 0 caller [] [] "f" [.lit 7, .var "arg"] call).isNone
#guard (ContractCalls.check ⟨[source], []⟩ raw #[contract] 0 caller [] [] "f" [.lit 7, .var "arg"] { call with index := 1 }).isNone
#guard (ContractCalls.check ⟨[source], []⟩ raw #[contract] 0 caller [] [] "f" [.lit 7, .var "arg"] { call with pcProof := .premise 1 }).isNone
#guard (ContractCalls.check ⟨[source], []⟩ raw #[contract] 0 caller [] [] "f" [.lit 7, .var "arg"] { call with frame := 8 }).isNone
#guard (ContractCalls.check ⟨[source], []⟩ raw #[{ contract with home := { contract.home with source := { contract.home.source with body := [.return_ 1 [.lit 8]] } } }]
  0 caller [] [] "f" [.lit 7, .var "arg"] call).isNone
#guard (ContractCalls.check ⟨[source], []⟩ raw #[{ contract with map := [("x", ⟨none, .scalar 3⟩)] }]
  0 caller [] [] "f" [.lit 7, .var "arg"] call).isNone
#guard (ContractCalls.check ⟨[{ source with inline := true }], []⟩ raw #[contract] 0 caller [] [] "f" [.lit 7, .var "arg"] call).isNone

/-- The standalone callee is independently accepted against every instruction of its actual complete range. -/
example : Flow.check ⟨[source], []⟩ raw contract.home contract.home.entry contract.map [] [] contract.home.source.body
    (.finish contract.home.size certificate.callee.body) = true := by decide +kernel

end LeanVmSecurityTests.GuestContracts

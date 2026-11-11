/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTrace
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTrace

/-! Anticipated reads remain bound to the next fetched instruction and cannot supply unobserved advice. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestDemand
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A membership jump demands its condition and both checked operands. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction := #[.jump 0 3 4]

/-- A source return may use an operand demanded by the exact next unavoidable instruction. -/
def certificate : SourceTrace.Certificate :=
  .demand (.jump 1 (gpow 3) (gpow 4)) (.finish (.returned [.scalar (.left (.premise 1))]))

/-- The source variable retains its actual advised frame cell. -/
def map : FrameMap := [("x", ⟨none, .scalar 3⟩)]

#guard (SourceTrace.check ⟨[], []⟩ raw #[] #[] 0 map [] [] [.return_ 1 [.var "x"]] certificate).isSome
#guard (SourceTrace.check ⟨[], []⟩ raw #[] #[] 0 map [] [] [.return_ 1 [.var "x"]]
  (.finish (.returned [.scalar (.left (.premise 1))]))).isNone
#guard (SourceTrace.check ⟨[], []⟩ #[.jump 0 2 4] #[] #[] 0 map [] [] [.return_ 1 [.var "x"]] certificate).isNone
#guard (SourceTrace.check ⟨[], []⟩ raw #[] #[] 1 map [] [] [.return_ 1 [.var "x"]] certificate).isNone
#guard (SourceTrace.check ⟨[], []⟩ raw #[] #[] 0 [("x", ⟨none, .scalar 5⟩)] [] [] [.return_ 1 [.var "x"]] certificate).isNone
#guard !(Demand.check raw (2 ^ 19 - 1) (.jump 1 (gpow 3) (gpow 4)))

end LeanVmSecurityTests.GuestDemand

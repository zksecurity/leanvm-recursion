/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.GuestContracts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTraceSynthesis
public meta import LeanVmSecurityTests.GuestContracts
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTraceSynthesis

/-! Ordinary call results bind only after their exact unavoidable ABI-copy instructions. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestReturnCopies
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The source caller binds the actual callee result and returns the newly bound scalar. -/
def body : List Stmt := [.let_ 2 "result" (.call "f" [.lit 7, .var "arg"]), .return_ 3 [.var "result"]]

/-- The compiler descriptor records the physical destination of the post-call copy. -/
def hints : List FlowOccurrence := [.node 2 0 7 [⟨none, .scalar 5⟩] [], .node 3 7 7 [] []]

/-- Candidate traces must independently check the complete call, return copy and source result binding. -/
def accepts (raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction) : Bool :=
  (SourceTraceSynthesis.body ⟨[GuestCalls.source], []⟩ raw #[GuestContracts.contract] #[] 0 7 100 0
    GuestCalls.caller [] [] body hints).any fun (certificate, _) =>
      (SourceTrace.check ⟨[GuestCalls.source], []⟩ raw #[GuestContracts.contract] #[] 0 GuestCalls.caller [] [] body certificate).isSome

#guard accepts GuestCalls.raw
#guard !accepts (GuestCalls.raw.set! 6 (.deref 9 4 5 .cell))
#guard !accepts (GuestCalls.raw.set! 6 (.deref 9 3 6 .cell))
#guard !accepts (GuestCalls.raw.set! 6 (.deref 8 3 5 .cell))

/-- Store-expression calls check the advised frame and the complete physical copy prefix. -/
def acceptsStore (raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction)
    (offset : Nat) : Bool :=
  let map := ("out", ⟨none, .stack 5 1⟩) :: GuestCalls.caller
  let body := [.store 2 (.var "out") (.lit offset) (.call "f" [.lit 7, .var "arg"])]
  let hints := [FlowOccurrence.node 2 0 7 [] []]
  (SourceTraceSynthesis.body ⟨[GuestCalls.source], []⟩ raw #[GuestContracts.contract] #[] 0 7 100 0
    map [] [] body hints).any fun (certificate, _) =>
      (SourceTrace.check ⟨[GuestCalls.source], []⟩ raw #[GuestContracts.contract] #[] 0 map [] [] body certificate).isSome

#guard acceptsStore GuestCalls.raw 0
#guard !acceptsStore GuestCalls.raw 1
#guard !acceptsStore (GuestCalls.raw.set! 6 (.deref 9 4 5 .cell)) 0
#guard !acceptsStore (GuestCalls.raw.set! 6 (.deref 9 3 6 .cell)) 0
#guard !acceptsStore (GuestCalls.raw.set! 6 (.deref 8 3 5 .cell)) 0

/-- Assertion calls retain both original sides and the exact callee result and return-copy prefix. -/
def acceptsAssertion (raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction)
    (expected : Nat) : Bool :=
  let body := [Stmt.assertEq 2 (.call "f" [.lit 7, .var "arg"]) (.lit expected)]
  (SourceTraceSynthesis.body ⟨[GuestCalls.source], []⟩ raw #[GuestContracts.contract] #[] 0 8 100 0
    GuestCalls.caller [] [] body [.node 2 0 8 [] []]).any fun (certificate, _) =>
      (SourceTrace.check ⟨[GuestCalls.source], []⟩ raw #[GuestContracts.contract] #[] 0
        GuestCalls.caller [] [] body certificate).isSome

#guard acceptsAssertion (GuestCalls.raw.set! 7 (.set 5 7 0 0)) 7
#guard !acceptsAssertion (GuestCalls.raw.set! 7 (.set 5 7 0 0)) 8
#guard !acceptsAssertion (GuestCalls.raw.set! 8 (.set 3 8 0 0)) 7
#guard !acceptsAssertion (GuestCalls.raw.set! 6 (.deref 9 4 5 .cell)) 7

end LeanVmSecurityTests.GuestReturnCopies

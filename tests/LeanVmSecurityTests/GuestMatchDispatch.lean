/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MatchDispatchSynthesis
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MatchDispatchSynthesis

/-! Finite dispatch checks both Const arms, exact global targets and the common returned-value binding. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestMatchDispatch
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Both source arms invoke the same template with distinct original Const arguments. -/
def source : Func := ⟨"pick", [⟨"N", .const⟩], [.scalar], [.return_ 1 [.var "N"]], false⟩

/-- Each previously checked callee retains its complete specialized source and formal Const binding. -/
def contract (n entry : Nat) : ContractCalls.Contract :=
  ⟨⟨⟨"pick", [], [.scalar], [.return_ 1 [.lit n]], false⟩, entry, 3, 4, [], 0, 1⟩,
    [("N", ⟨some n, .constant (n, 0, 0)⟩)], [], []⟩

/-- Global literals precede the actual dispatch read and advised-frame call. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction := #[
  .set 40 (gpow 4).toBitVec.toNat 0 0, .set 41 (gpow 7).toBitVec.toNat 0 0,
  .deref 13 40 11 .cell, .jump 10 11 12,
  .set 2 0 0 0, .set 3 1 0 0, .jump 3 0 1,
  .set 2 1 0 0, .set 3 1 0 0, .jump 3 0 1]

/-- The selector retains its actual caller-frame cell. -/
def map : FrameMap := [("selector", ⟨none, .scalar 13⟩)]

/-- Demanded complement reads establish the original two-arm range and exact call-save facts. -/
def facts : List Equation := [
  ⟨.local (gpow 10), .constant 1⟩,
  ⟨.local (gpow 11), .load (.local (gpow 13)) (gpow 40)⟩,
  ⟨.load (.local (gpow 12)) 1, .constant (ofK (gpow 4))⟩,
  ⟨.load (.local (gpow 12)) g, .frame 1⟩,
  ⟨.load (.local (gpow 13)) 1, .local (gpow 14)⟩,
  ⟨.load (.local (gpow 15)) 1, .local (gpow 16)⟩,
  ⟨.mul (.mul (.local (gpow 13)) (.local (gpow 15))) (.constant (ofK g)), .constant (ofK (gpow 2))⟩]

/-- Every original arm binds the same named source result at the actual advised-frame ABI location. -/
def statement : Stmt := .match_ 2 [.var "result"] (.var "selector")
  [.call "pick" [.lit 0], .call "pick" [.lit 1]]

/-- Candidate construction must pass the complete finite dispatch checker. -/
def candidate : Option MatchDispatch.Certificate := MatchDispatchSynthesis.candidate ⟨[source], []⟩ raw
  #[contract 0 4, contract 1 7] 3 [] map facts [] statement
  [⟨none, .computed (.load (.local (gpow 12)) (gpow 2))⟩]

/-- Recheck a supplied dispatch certificate against every original source arm. -/
def accepts (code : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction)
    (certificate : MatchDispatch.Certificate) : Bool :=
  MatchDispatch.check ⟨[source], []⟩ code #[contract 0 4, contract 1 7] 3 map facts [] statement certificate

#guard candidate.isSome
#guard candidate.any (accepts raw)
#guard candidate.any fun c => !accepts raw { c with arms := c.arms.take 1 }
#guard candidate.any fun c => !accepts raw { c with tableOffset := 41 }
#guard candidate.any fun c => !accepts raw { c with destination := 10 }
#guard candidate.any fun c => !accepts raw { c with next := [] }
#guard candidate.any fun c => !accepts (raw.set! 1 (.set 41 (gpow 4).toBitVec.toNat 0 0)) c
#guard candidate.any fun c => !accepts (raw.set! 3 (.jump 10 11 13)) c
#guard candidate.any fun c => !MatchDispatch.check ⟨[source], []⟩ raw #[contract 0 4] 3 map facts [] statement c
#guard candidate.any fun c => !MatchDispatch.check ⟨[source], []⟩ raw #[contract 0 4, contract 1 7] 3 map
  (facts.take 6) [] statement c
#guard candidate.any fun c => !MatchDispatch.check ⟨[source], []⟩ raw #[contract 0 4, contract 1 7] 3 map
  facts [] (.match_ 2 [.var "result"] (.var "selector") [.call "pick" [.lit 0], .call "pick" [.lit 0]]) c
#guard (MatchDispatchSynthesis.candidate ⟨[source], []⟩ raw
  #[contract 0 4, { contract 1 7 with equations := [⟨.constant 1, .constant 0⟩] }] 3 [] map facts [] statement
  [⟨none, .computed (.load (.local (gpow 12)) (gpow 2))⟩]).isNone

end LeanVmSecurityTests.GuestMatchDispatch

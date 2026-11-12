/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTraceSynthesis
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTraceSynthesis

/-! Inline switch regressions check every original arm, exact same-frame joins and complete common result copies. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestInlineDispatch
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Every original arm invokes an inline template with its own exact Const parameter. -/
def source : Func := ⟨"pick", [⟨"N", .const⟩], [.scalar], [.return_ 1 [.var "N"]], true⟩

/-- Two in-function arm bodies copy their results and join at the same exact instruction. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction := #[
  .set 40 (gpow 4).toBitVec.toNat 0 0, .set 41 (gpow 7).toBitVec.toNat 0 0,
  .deref 13 40 11 .cell, .jump 10 11 12,
  .set 20 0 0 0, .set 30 (gpow 10).toBitVec.toNat 0 0, .jump 10 30 12,
  .set 20 1 0 0, .set 30 (gpow 10).toBitVec.toNat 0 0, .jump 10 30 12]

/-- The original selector and caller frame are established before the selected arm executes. -/
def facts : List Equation := [⟨.local (gpow 10), .constant 1⟩,
  ⟨.local (gpow 11), .load (.local (gpow 13)) (gpow 40)⟩,
  ⟨.local (gpow 12), .frame 1⟩,
  ⟨FiniteRoots.term (.local (gpow 13)) 0 2, .constant 0⟩]

/-- Every table target is proved against its original initialized cell. -/
def setup : InlineDispatch.Certificate := {
  argument := .encoded, value := .local (gpow 13), range := .roots (.local (gpow 13)) 2 (.premise 3)
  tableOffset := 40, condition := 10, destination := 11, frame := 12
  target := fun i => 4 + 3 * i
  table := fun i => .premise i
  conditionProof := .premise 0, dispatch := .premise 1, frameProof := .premise 2 }

/-- The physical result retains the same caller cell after either selected arm. -/
def target : Compiler.FrameBinding := ⟨none, .scalar 20⟩

/-- The enclosing environment retains the original selector. -/
def map : FrameMap := [("selector", ⟨none, .scalar 13⟩)]

/-- The complete source switch preserves both original inline calls and their result name. -/
def statement : Stmt := .match_ 2 [.var "result"] (.var "selector")
  [.call "pick" [.lit 0], .call "pick" [.lit 1]]

/-- Each independently checked arm retains its exact literal result and code prefix. -/
def branch (i : Nat) : SourceTrace.Certificate :=
  .consume (((raw.extract (4 + 3 * i) (6 + 3 * i)).toList).map (·.instruction))
    (.finish (.returned [.scalar (.constant (literal i))]))

/-- Construct arm evidence from the exact checked returned source body and original copy equations. -/
def arm (i : Nat) : Option InlineDispatch.ArmEvidence := do
  let ast : Ast := ⟨[source], []⟩
  let parameters ← Synthesis.inlineParameters ast facts map source.params [.lit i]
  let formal ← checkInlineParameters ast map facts source.params [.lit i] parameters
  let body ← map.specialize ast source.params [.lit i] source.body
  let actual ← SourceTrace.check ast raw #[] #[] (4 + 3 * i) formal facts [] body (branch i)
  let edge : JoinCertificate := ⟨[], 10, 30, 12,
    ← Derive.equality actual.equations (.local (gpow 10)) (.constant 1),
    ← Derive.equality actual.equations (.local (gpow 30)) (.constant (ofK (gpow 10))),
    ← Derive.equality actual.equations (.local (gpow 12)) (.frame 1)⟩
  let [value] := actual.terms | none
  pure ⟨parameters, .jump edge, [← Synthesis.binding actual.equations value target.location.term]⟩

/-- Both original arms must pass before the common successor is exposed. -/
def candidate : Option SourceTrace.Certificate := do
  let first ← arm 0
  let second ← arm 1
  pure (.inlineDispatch setup 10 [target] (("result", target) :: map)
    (fun i => if i == 0 then first else second) branch .done)

/-- Complete inline switch checking has no assumptions about which arm the source selector chooses. -/
def accepts (code : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction)
    (certificate : SourceTrace.Certificate) : Bool :=
  (SourceTrace.check ⟨[source], []⟩ code #[] #[] 3 map facts [] [statement] certificate).isSome

#guard candidate.isSome
#guard candidate.any (accepts raw)
#guard candidate.any fun c => !accepts (raw.set! 1 (.set 41 (gpow 4).toBitVec.toNat 0 0)) c
#guard candidate.any fun c => !accepts (raw.set! 9 (.jump 10 30 13)) c
#guard candidate.any fun c => !accepts (raw.set! 7 (.set 20 2 0 0)) c
#guard candidate.any fun c => !accepts (raw.set! 3 (.jump 10 11 13)) c
#guard !(InlineDispatch.check ⟨[source], []⟩ raw 3 map facts (.var "selector") 1 setup)
#guard !(InlineDispatch.check ⟨[source], []⟩ raw 3 map facts (.var "selector") 3 setup)
#guard !(InlineDispatch.check ⟨[source], []⟩ raw 3 map facts (.var "selector") 2 { setup with target := fun _ => 4 })

end LeanVmSecurityTests.GuestInlineDispatch

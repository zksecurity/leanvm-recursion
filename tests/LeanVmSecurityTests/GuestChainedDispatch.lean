/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTraceSynthesis
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTraceSynthesis

/-! Chained inline dispatch rejects changed next selectors, table targets, result copies and physical footers. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestChainedDispatch
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Each original arm returns its exact Const-specialized source value. -/
def source : Func := ⟨"pick", [⟨"N", .const⟩], [.scalar], [.return_ 1 [.var "N"]], true⟩

/-- Both first-stage footers directly dispatch to the second table without a fixed join. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction := #[
  .set 40 (gpow 6).toBitVec.toNat 0 0, .set 41 (gpow 9).toBitVec.toNat 0 0,
  .set 42 (gpow 12).toBitVec.toNat 0 0, .set 43 (gpow 15).toBitVec.toNat 0 0,
  .deref 13 40 11 .cell, .jump 10 11 12,
  .set 20 0 0 0, .deref 14 42 31 .cell, .jump 10 31 12,
  .set 20 1 0 0, .deref 14 42 31 .cell, .jump 10 31 12,
  .set 21 2 0 0, .set 30 (gpow 18).toBitVec.toNat 0 0, .jump 10 30 12,
  .set 21 3 0 0, .set 30 (gpow 18).toBitVec.toNat 0 0, .jump 10 30 12]

/-- Both original selectors are independently range checked before the chain begins. -/
def facts : List Equation := [⟨.local (gpow 10), .constant 1⟩,
  ⟨.local (gpow 11), .load (.local (gpow 13)) (gpow 40)⟩,
  ⟨.local (gpow 12), .frame 1⟩,
  ⟨FiniteRoots.term (.local (gpow 13)) 0 2, .constant 0⟩,
  ⟨FiniteRoots.term (.local (gpow 14)) 0 2, .constant 0⟩]

/-- Both source selectors retain their exact physical caller cells. -/
def map : FrameMap := [("selector", ⟨none, .scalar 13⟩), ("nextSelector", ⟨none, .scalar 14⟩)]

/-- Each source match binds its complete original return tuple. -/
def statement (stage : Nat) : Stmt := .match_ (2 + stage)
  [.var (if stage == 0 then "first" else "second")]
  (.var (if stage == 0 then "selector" else "nextSelector"))
  [.call "pick" [.lit (2 * stage)], .call "pick" [.lit (2 * stage + 1)]]

/-- Every inline result is bound to its common physical destination. -/
def binding (stage : Nat) : Compiler.FrameBinding := ⟨none, .scalar (20 + stage)⟩

/-- Common stage environments retain both original selectors and every earlier checked result. -/
def stageMap : Nat → FrameMap
  | 0 => map
  | stage + 1 => ((if stage == 0 then "first" else "second", binding stage) :: stageMap stage)

/-- Common stage facts expose only the original premises and checked result reads. -/
def stageFacts : Nat → List Equation
  | 0 => facts
  | stage + 1 => stageFacts stage ++ inlineResultFacts [binding stage]

/-- Each returned arm consumes its actual result and footer-setup instructions. -/
def branch (stage arm : Nat) : SourceTrace.Certificate :=
  .consume (((raw.extract (6 + 6 * stage + 3 * arm) (8 + 6 * stage + 3 * arm)).toList).map (·.instruction))
    (.finish (.returned [.scalar (.constant (literal (2 * stage + arm)))]))

/-- Initial and footer dispatch evidence retain independent exact source selectors and initialized targets. -/
def setup (stage : Nat) (premises : List Equation) : Option InlineDispatch.Certificate := do
  let destination := if stage == 0 then 11 else 31
  pure {
    argument := .encoded, value := .local (gpow (13 + stage))
    range := .roots (.local (gpow (13 + stage))) 2 (.premise (3 + stage))
    tableOffset := 40 + 2 * stage, condition := 10, destination, frame := 12
    target := fun i => 6 + 6 * stage + 3 * i
    table := fun i => .premise (2 * stage + i)
    conditionProof := ← Derive.equality premises (.local (gpow 10)) (.constant 1)
    dispatch := ← Derive.equality premises (.local (gpow destination)) (.load (.local (gpow (13 + stage))) (gpow (40 + 2 * stage)))
    frameProof := ← Derive.equality premises (.local (gpow 12)) (.frame 1) }

/-- Every arm independently checks parameters, its original result and the exact physical continuation. -/
def arm (stage index : Nat) : Option ChainedDispatch.Arm := do
  let ast : Ast := ⟨[source], []⟩
  let premises := stageFacts stage
  let map := stageMap stage
  let expression := Expr.lit (2 * stage + index)
  let parameters ← Synthesis.inlineParameters ast premises map source.params [expression]
  let formal ← checkInlineParameters ast map premises source.params [expression] parameters
  let specialized ← map.specialize ast source.params [expression] source.body
  let actual ← SourceTrace.check ast raw #[] #[] (6 + 6 * stage + 3 * index) formal premises [] specialized (branch stage index)
  let [value] := actual.terms | none
  let results := [← Synthesis.binding actual.equations value (binding stage).location.term]
  let footer ← if stage == 0 then do
    pure (ChainedDispatch.Footer.dispatch [] (← setup 1 actual.equations))
  else do
    let edge : JoinCertificate := ⟨[], 10, 30, 12,
      ← Derive.equality actual.equations (.local (gpow 10)) (.constant 1),
      ← Derive.equality actual.equations (.local (gpow 30)) (.constant (ofK (gpow 18))),
      ← Derive.equality actual.equations (.local (gpow 12)) (.frame 1)⟩
    pure (.join (.jump edge))
  pure ⟨parameters, results, footer⟩

/-- Both source stages retain all original arms and exact common result environments. -/
def stage (index : Nat) : Option ChainedDispatch.Stage := do
  let first ← arm index 0
  let second ← arm index 1
  pure ⟨fun i => 6 + 6 * index + 3 * i, [binding index], stageMap (index + 1),
    fun i => if i == 0 then first else second⟩

/-- Chained certificates check each original arm once before resuming the common source successor. -/
def candidate : Option SourceTrace.Certificate := do
  pure (.chainedDispatch (← setup 0 facts) [← stage 0, ← stage 1] 18 branch .done)

/-- Complete checking retains every original source match and the exact bytecode image. -/
def accepts (code : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction)
    (premises : List Equation) (certificate : SourceTrace.Certificate) : Bool :=
  (SourceTrace.check ⟨[source], []⟩ code #[] #[] 5 map premises [] [statement 0, statement 1] certificate).isSome

#guard candidate.isSome
#guard candidate.any (accepts raw facts)
#guard candidate.any fun c => !accepts (raw.set! 7 (.deref 13 42 31 .cell)) facts c
#guard candidate.any fun c => !accepts (raw.set! 8 (.jump 10 31 13)) facts c
#guard candidate.any fun c => !accepts (raw.set! 2 (.set 42 (gpow 15).toBitVec.toNat 0 0)) facts c
#guard candidate.any fun c => !accepts (raw.set! 9 (.set 20 2 0 0)) facts c
#guard candidate.any fun c => !accepts (raw.set! 16 (.set 30 (gpow 17).toBitVec.toNat 0 0)) facts c
#guard candidate.any fun c => !accepts raw (facts.take 4) c

end LeanVmSecurityTests.GuestChainedDispatch

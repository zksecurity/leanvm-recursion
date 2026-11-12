/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTraceSynthesis
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTraceSynthesis

/-! Nested inline arguments retain their original function, compile-time selection and demanded scalar read. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestInlineArguments
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A scalar helper selects its original input or literal using the exact Const parameter. -/
def source : Func := ⟨"selected", [⟨"input", .runtime .scalar⟩, ⟨"i", .const⟩], [.scalar],
  [.let_ 1 "value" (.var "input"), .if_ 2 true (.var "i") (.lit 0)
    [.let_ 3 "value" (.lit 7)] [] true, .return_ 4 [.var "value"]], true⟩

/-- The outer inline argument uses its actual caller cell. -/
def map : FrameMap := [("word", ⟨none, .scalar 2⟩)]

/-- The original read is needed in the selected runtime branch. -/
def facts : List Equation := [⟨.local (gpow 2), .constant 9⟩]

/-- Synthesis and checking retain the entire original nested call expression. -/
def accepts (ast : Ast) (equations : List Equation) (expression : Expr) : Bool :=
  ((Synthesis.inlineParameters ast equations map [⟨"bit", .runtime .scalar⟩] [expression]).bind
    (checkInlineParameters ast map equations [⟨"bit", .runtime .scalar⟩] [expression])).isSome

#guard accepts ⟨[source], []⟩ facts (.call "selected" [.var "word", .lit 0])
#guard accepts ⟨[source], []⟩ facts (.call "selected" [.var "word", .lit 1])
#guard !accepts ⟨[source], []⟩ [] (.call "selected" [.var "word", .lit 1])
#guard !accepts ⟨[source], []⟩ facts (.call "selected" [.var "missing", .lit 1])
#guard !accepts ⟨[source], []⟩ facts (.call "selected" [.var "word"])
#guard !accepts ⟨[{ source with inline := false }], []⟩ facts (.call "selected" [.var "word", .lit 1])
#guard !accepts ⟨[{ source with returns := [] }], []⟩ facts (.call "selected" [.var "word", .lit 1])
#guard (checkScalarArgument ⟨[source], []⟩ map facts (.call "selected" [.var "word", .lit 1])
  [.lexical, .const] (.returned (.premise 0))).isNone

#guard (Synthesis.clause ⟨[], []⟩ [] [] (.let_ 1 "one" (.stackBuf 1)) ⟨1, [⟨none, .scalar 2⟩]⟩).isSome
#guard (Synthesis.clause ⟨[], []⟩ [] [] (.let_ 1 "two" (.stackBuf 2)) ⟨1, [⟨none, .scalar 2⟩]⟩).isNone
#guard (Synthesis.clause ⟨[], []⟩ [] [] (.let_ 1 "two" (.stackBuf 2)) ⟨1, [⟨none, .stack 2 1⟩]⟩).isNone

/-- The enclosing inline body retains its own assertion after the nested argument's occurrences. -/
def outer : Func := ⟨"outer", [⟨"bit", .runtime .scalar⟩], [],
  [.assertEq 20 (.var "bit") (.lit 7), .return_ 21 []], true⟩

/-- Advisory argument occurrences precede the complete enclosing body locations. -/
def occurrences : List FlowOccurrence := [
  .node 1 0 0 [] [], .node 2 0 0 [] [], .node 4 0 0 [] [],
  .node 20 0 0 [] [], .node 21 0 0 [] []]

/-- Complete source checking still validates the outer body after independent nested argument checking. -/
def traceAccepts (function : Func) (hints : List FlowOccurrence) : Bool := Id.run do
  let ast : Ast := ⟨[source, function], []⟩
  let body := [Stmt.call 12 "outer" [.call "selected" [.var "word", .lit 0]]]
  let some (certificate, _) := SourceTraceSynthesis.body ast #[] #[] #[] 0 0 100 0 map facts [] body
    [.node 12 0 0 [] hints] | return false
  return (SourceTrace.check ast #[] #[] #[] 0 map facts [] body certificate).isSome

#guard traceAccepts outer occurrences
#guard !traceAccepts { outer with body := [.assertEq 20 (.var "bit") (.lit 8), .return_ 21 []] } occurrences
#guard !traceAccepts outer (occurrences.take 3)

/-- Inline assertion expressions keep their original scalar call and both equality operands. -/
def assertionAccepts (expected : Nat) (left : Bool) : Bool := Id.run do
  let ast : Ast := ⟨[source], []⟩
  let selected := Expr.call "selected" [.var "word", .lit 0]
  let body := [if left then Stmt.assertEq 10 selected (.lit expected) else .assertEq 10 (.lit expected) selected]
  let hints := [.node 10 0 0 [] [.node 1 0 0 [⟨none, .scalar 2⟩] [], .node 2 0 0 [] [],
    .node 3 0 0 [⟨some 7, .constant (7, 0, 0)⟩] [], .node 4 0 0 [] []]]
  let some (certificate, _) := SourceTraceSynthesis.body ast #[] #[] #[] 0 0 100 0 map facts [] body hints | return false
  return (SourceTrace.check ast #[] #[] #[] 0 map facts [] body certificate).isSome

#guard assertionAccepts 7 true
#guard assertionAccepts 7 false
#guard !assertionAccepts 8 true
#guard !assertionAccepts 8 false

/-- A nested call divided by a literal keeps its original strict source division. -/
def dividedCall : Expr := .fieldDiv (.call "selected" [.var "word", .lit 0]) (.lit 1)

#guard (ScalarContext.divLeft .hole).select dividedCall == some ("selected", [.var "word", .lit 0])
#guard ((ScalarContext.divLeft .hole).encode ⟨[source], []⟩ map (.local (gpow 2)) dividedCall).isSome
#guard ((ScalarContext.divLeft .hole).encode ⟨[source], []⟩ map (.local (gpow 2))
  (.fieldDiv (.call "selected" [.var "word", .lit 0]) (.lit 0))).isNone
#guard ((ScalarContext.divLeft .hole).encode ⟨[source], []⟩ map (.local (gpow 2))
  (.fieldDiv (.call "selected" [.var "word", .lit 0]) (.var "word"))).isNone

end LeanVmSecurityTests.GuestInlineArguments

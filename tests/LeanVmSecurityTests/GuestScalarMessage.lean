/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PureSynthesis
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PureSynthesis

/-! Comprehension occurrences retain exact source substitutions and complete inline evaluations. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestScalarMessage
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- One branch uses the exact runtime argument and the other the original literal. -/
def source : Func := ⟨"word", [⟨"x", .runtime .scalar⟩, ⟨"j", .const⟩], [.scalar],
  [.let_ 1 "w" (.var "x"), .if_ 2 true (.var "j") (.lit 1)
    [.let_ 3 "w" (.lit 7)] [] true, .return_ 4 [.var "w"]], true⟩

/-- The original comprehension has two ordered source calls. -/
def expression : Expr := .listComp (.call "word" [.var "input", .var "j"]) "j" (.lit 0) (.lit 2)

/-- Source evaluation uses the actual input cell established by the instruction constraints. -/
def map : FrameMap := [("input", ⟨none, .scalar 2⟩)]

/-- The observed scalar is independent of any compiler-invented source literal. -/
def facts : List Equation := [⟨.local (gpow 2), .constant 9⟩]

/-- Every occurrence is synthesized separately and checked against the exact original comprehension. -/
def accepts (ast : Ast) (message : Expr) : Bool := Id.run do
  let index := Derive.searchIndex facts (Derive.defined facts)
  let values := (List.finRange 2).mapM fun i =>
    PureSynthesis.scalar ⟨[source], []⟩ map facts index (.call "word" [.var "input", .lit i.val])
  let some values := values | return false
  let terms := fun i : Fin 2 => (values[i.val]?.map (·.1)).getD (.constant 0)
  let proofs := fun i : Fin 2 => (values[i.val]?.map (·.2)).getD (.encoded (.constant 0))
  return ScalarMessage.check ast map facts message 2 terms (.comprehension proofs)

#guard accepts ⟨[source], []⟩ expression
#guard !accepts ⟨[source], []⟩ (.listComp (.call "word" [.var "input", .var "j"]) "j" (.lit 1) (.lit 3))
#guard !accepts ⟨[source], []⟩ (.listComp (.call "word" [.var "input", .var "j"]) "j" (.lit 0) (.lit 3))
#guard !accepts ⟨[source], []⟩ (.listComp (.call "word" [.lit 0, .var "j"]) "j" (.lit 0) (.lit 2))
#guard !accepts ⟨[{ source with body := [.return_ 4 [.lit 0]] }], []⟩ expression
#guard !accepts ⟨[{ source with inline := false }], []⟩ expression

end LeanVmSecurityTests.GuestScalarMessage

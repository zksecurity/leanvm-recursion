/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ScalarMessage

/-! Untrusted pure inline search produces ordinary independently checked complete source certificates. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.PureSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Pure scalar definitions retain their exact computed source expression and integer metadata. -/
def destination (ast : Ast) (map : FrameMap) (expression : Expr) : Option Compiler.FrameBinding := do
  let .scalar term ← map.encode ast expression | none
  pure ⟨map.integer ast expression, .computed term⟩

/-- Symbolic pure evaluation constructs the original complete body without relying on compiler line hints. -/
def body (ast : Ast) (premises : List Equation) (index : DerivationIndex) :
    Nat → FrameMap → List Stmt → Option (StaticCertificate × List ValueTerm)
  | 0, _, _ => none
  | fuel + 1, map, statements => do
    match statements with
    | .return_ _ expressions :: _ =>
      let terms ← expressions.mapM (map.encode ast)
      pure (.returned (← terms.mapM (Synthesis.Indexed.value premises index)), terms)
    | .if_ _ eq left right yes no _ :: rest =>
      let a ← map.integer ast left
      let b ← map.integer ast right
      let (certificate, terms) ← body ast premises index fuel map ((if (a == b) == eq then yes else no) ++ rest)
      pure (.branch certificate, terms)
    | .let_ _ name (.call function args) :: rest =>
      let source ← ast.function function
      guard source.inline
      let parameters ← Synthesis.Indexed.inlineParameters ast premises index map source.params args
      let formal ← checkInlineParameters ast map premises source.params args parameters
      let specialized ← map.specialize ast source.params args source.body
      let (callee, [.scalar term]) ← body ast premises index fuel formal specialized | none
      let target : Compiler.FrameBinding := ⟨none, .computed term⟩
      let proof ← Synthesis.Indexed.binding premises index (.scalar term) target.location.term
      let next ← checkInlineResults premises map [name] [.scalar term] [target] [proof]
      let (certificate, terms) ← body ast premises index fuel next rest
      pure (.inlineBind parameters callee [target] [proof] certificate, terms)
    | stmt@(.let_ line _ expression) :: rest =>
      let target ← destination ast map expression
      let clause ← Synthesis.Indexed.clause ast premises index map stmt ⟨line, [target]⟩
      let next ← checkFrameStep ast map premises stmt clause
      let (certificate, terms) ← body ast premises index fuel next rest
      pure (.step clause certificate, terms)
    | _ => none

/-- Each selected scalar retains either its direct definedness proof or a checked complete inline body. -/
def scalar (ast : Ast) (map : FrameMap) (premises : List Equation) (index : DerivationIndex)
    (expression : Expr) : Option (Term × ScalarMessage.WordEvidence) := do
  if let some term := SourceWords.scalar ast map expression then
    return (term, .encoded (← Derive.equalityIndexed premises index term term))
  let .call name args := expression | none
  let source ← ast.function name
  guard source.inline
  let parameters ← Synthesis.Indexed.inlineParameters ast premises index map source.params args
  let formal ← checkInlineParameters ast map premises source.params args parameters
  let specialized ← map.specialize ast source.params args source.body
  let (certificate, [.scalar term]) ← body ast premises index 10000 formal specialized | none
  let evidence := ScalarMessage.WordEvidence.inlineCall parameters certificate (← Derive.equalityIndexed premises index term term)
  guard (ScalarMessage.checkWord ast map premises expression term evidence)
  pure (term, evidence)

end LeanVmSecurity.Recursion.Translation.Dsl.PureSynthesis

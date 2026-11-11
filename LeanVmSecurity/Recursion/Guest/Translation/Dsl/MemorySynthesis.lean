/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MemoryRange

/-! Untrusted complement selection feeds the independent memory-bounded source checker. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.MemorySynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics Synthesis

/-- Recover both demanded addresses and the product equation for the exact source assertion. -/
def exponentRange (ast : Ast) (premises : List Equation) (map : FrameMap)
    (statement : Stmt) : Option ExponentRange.Evidence := do
  let .assertLt _ expression bound := statement | none
  let .scalar value ← map.encode ast expression | none
  let upper ← match bound with
    | .const n => pure (Term.constant (ofK (gpow n)))
    | .runtime expression => do
      let .scalar term ← map.encode ast expression | none
      pure term
  let accessed := Term.load value 1
  let leftRead ← Derive.equality premises accessed accessed
  (Derive.defined premises).findSome? fun (term, _) => do
    let .load complement 1 := term | none
    let rightRead ← Derive.equality premises term term
    let product ← Derive.equality premises (.mul (.mul value complement) (.constant (ofK g))) upper
    let evidence : ExponentRange.Evidence := ⟨complement, leftRead, rightRead, product⟩
    guard (ExponentRange.checkStatement ast map premises statement evidence)
    pure evidence

namespace Indexed

/-- Expand static source control and construct a complete checked body certificate, retaining every hint occurrence. -/
def body (ast : Ast) (premises : List Equation) (index : DerivationIndex) :
    Nat → FrameMap → List Stmt → List Hint → Option (MemoryCertificate × List ValueTerm × List Hint)
  | 0, _, _, _ => none
  | fuel + 1, map, statements, hints => do
    match statements with
    | statement@(.assertLt ..) :: rest =>
      let hint :: hints := hints | none
      let .assertLt line _ _ := statement | none
      guard (hint.line = line)
      let evidence ← exponentRange ast premises map statement
      let (certificate, output, remaining) ← body ast premises index fuel map rest hints
      pure (.exponentRange evidence certificate, output, remaining)
    | .return_ _ es :: _ =>
      let actual ← es.mapM (map.encode ast)
      let evidence ← actual.mapM (value premises)
      pure (.returned evidence, actual, hints)
    | .if_ _ eq a b yes no _ :: rest =>
      let x ← map.integer ast a
      let y ← map.integer ast b
      let (certificate, output, remaining) ← body ast premises index fuel map
        ((if (x == y) == eq then yes else no) ++ rest) hints
      pure (.branch certificate, output, remaining)
    | .unroll _ name lo hi inner :: rest =>
      let l ← map.integer ast lo
      let h ← map.integer ast hi
      guard (l ≤ h)
      let (certificate, output, remaining) ← body ast premises index fuel map
        (unrollBody name inner l (h - l) ++ rest) hints
      pure (.unroll certificate, output, remaining)
    | stmt@(.let_ line destination (.call name args)) :: rest =>
      if name ∈ ["const", "len", "addr", "f192", "hint_log2_ceil"] then
        let hint :: hints := hints | none
        let step ← Synthesis.Indexed.clause ast premises index map stmt hint
        let next ← checkFrameStep ast map premises stmt step
        let (certificate, output, remaining) ← body ast premises index fuel next rest hints
        pure (.step step certificate, output, remaining)
      else
        let f ← ast.function name
        guard f.inline
        let parameters ← Synthesis.Indexed.inlineParameters ast premises index map f.params args
        let formal ← checkInlineParameters ast map premises f.params args parameters
        let specialized ← map.specialize ast f.params args f.body
        let (callee, actual, remaining) ← body ast premises index fuel formal specialized hints
        guard (actual.length = f.returns.length)
        let hint :: remaining := remaining | none
        guard (hint.line = line)
        let [target] := hint.bindings | none
        let [source] := actual | none
        let proof ← Synthesis.Indexed.binding premises index source target.location.term
        let next ← checkInlineResults premises map [destination] actual [target] [proof]
        let (certificate, output, remaining) ← body ast premises index fuel next rest remaining
        pure (.inlineBind parameters callee [target] [proof] certificate, output, remaining)
    | .letTuple line names name args :: rest =>
      let f ← ast.function name
      guard f.inline
      let parameters ← Synthesis.Indexed.inlineParameters ast premises index map f.params args
      let formal ← checkInlineParameters ast map premises f.params args parameters
      let specialized ← map.specialize ast f.params args f.body
      let (callee, actual, remaining) ← body ast premises index fuel formal specialized hints
      guard (actual.length = f.returns.length)
      let hint :: remaining := remaining | none
      guard (hint.line = line ∧ hint.bindings.length = actual.length)
      let proofs ← (actual.zip hint.bindings).mapM fun (source, target) =>
        Synthesis.Indexed.binding premises index source target.location.term
      let next ← checkInlineResults premises map names actual hint.bindings proofs
      let (certificate, output, remaining) ← body ast premises index fuel next rest remaining
      pure (.inlineBind parameters callee hint.bindings proofs certificate, output, remaining)
    | stmt@(.call line name args) :: rest =>
      if name ∈ "assert_gpow" :: adviceNames then
        let hint :: hints := hints | none
        let step ← Synthesis.Indexed.clause ast premises index map stmt hint
        let next ← checkFrameStep ast map premises stmt step
        let (certificate, output, remaining) ← body ast premises index fuel next rest hints
        pure (.step step certificate, output, remaining)
      else
        let f ← ast.function name
        guard f.inline
        let parameters ← Synthesis.Indexed.inlineParameters ast premises index map f.params args
        let formal ← checkInlineParameters ast map premises f.params args parameters
        let specialized ← map.specialize ast f.params args f.body
        let (callee, actual, remaining) ← body ast premises index fuel formal specialized hints
        guard (actual.length = f.returns.length)
        let hint :: remaining := remaining | none
        guard (hint.line = line)
        let (certificate, output, remaining) ← body ast premises index fuel map rest remaining
        pure (.inlineCall parameters callee certificate, output, remaining)
    | stmt :: rest =>
      let hint :: hints := hints | none
      let step ← Synthesis.Indexed.clause ast premises index map stmt hint
      let next ← checkFrameStep ast map premises stmt step
      let (certificate, output, remaining) ← body ast premises index fuel next rest hints
      pure (.step step certificate, output, remaining)
    | [] => none

end Indexed

/-- Complete bounded-memory synthesis shares its original-premise search index across all source clauses. -/
def body (ast : Ast) (premises : List Equation) :=
  Indexed.body ast premises (Derive.searchIndex premises (Derive.defined premises))

/-- Construct a complete memory-bounded range certificate with exact return copies. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function)
    (hints : List Hint) : Option MemoryRange.Certificate := do
  let map ← Range.parameters 2 f.source.params
  let code := Range.linearCode raw f
  let premises := addressClosure (code.filterMap instructionEquation)
  let (source, actual, _) ← body ast premises (hints.length + f.size + 1) map f.source.body hints
  let .jump condition 0 1 ← raw[f.entry + f.size - 1]? | none
  pure ⟨source,
    ← transfers premises f.source.returns actual (Range.results (2 + f.argumentCells) f.source.returns),
    condition, ← Derive.equality premises (.local (gpow condition)) (.constant 1)⟩

/-- Synthesis succeeds only after independent complete memory-bounded range validation. -/
def range (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function)
    (hints : List Hint) : Option MemoryRange.Certificate := do
  let certificate ← candidate ast raw f hints
  guard (MemoryRange.validate ast raw f certificate)
  pure certificate

/-- Accepted synthesis proves exact source and return-ABI simulation throughout the verifier memory domain. -/
theorem range_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function)
    (hints : List Hint) (certificate : MemoryRange.Certificate) (generated : range ast raw f hints = some certificate) :
    MemoryRange.Correct ast raw f := by
  obtain ⟨result, _, rest⟩ := Option.bind_eq_some_iff.mp generated
  obtain ⟨checked, same⟩ := guard_some rest
  cases same
  exact MemoryRange.check_sound ast raw f _ checked

end LeanVmSecurity.Recursion.Translation.Dsl.MemorySynthesis

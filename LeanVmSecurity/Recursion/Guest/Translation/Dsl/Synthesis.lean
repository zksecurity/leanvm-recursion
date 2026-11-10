/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Occurrence
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Range

/-! Untrusted source certificates are reconstructed from compiler cutpoints and checked independently. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Synthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

namespace Indexed

/-- Construct evidence that an encoded value is defined without assuming any unused cells are readable. -/
def value (premises : List Equation) (index : DerivationIndex) : ValueTerm → Option ValueEvidence
  | .scalar t | .heapRun t _ => return .scalar (← Derive.equalityIndexed premises index t t)
  | .buffer .. | .array .. => some .pure
  | .bufferAt .. => none

/-- Construct an exact binding equality rather than accepting compiler frame metadata as a proof. -/
def binding (premises : List Equation) (index : DerivationIndex) (source target : ValueTerm) : Option ValueEvidence :=
  match source, target with
  | .scalar a, .scalar b | .heapRun a _, .heapRun b _ => return .scalar (← Derive.equalityIndexed premises index a b)
  | _, _ => if source = target then some .pure else none

/-- Construct one complete ordinary source-step certificate from its actual destination descriptor. -/
def clause (ast : Ast) (premises : List Equation) (index : DerivationIndex) (map : FrameMap) (stmt : Stmt) (hint : Hint) : Option FrameClause := do
  match stmt with
  | .let_ line _ (.stackBuf _) =>
    guard (line = hint.line)
    let [⟨_, .stack offset _⟩] := hint.bindings | none
    pure (.stack offset)
  | .let_ line _ (.heapBuf _) =>
    guard (line = hint.line)
    let [⟨_, .scalar offset⟩] := hint.bindings | none
    pure (.heap offset)
  | .let_ line _ (.heapBufDyn e) =>
    guard (line = hint.line)
    let [⟨_, .scalar offset⟩] := hint.bindings | none
    let size ← map.encode ast e
    pure (.heapDynamic offset (← value premises index size))
  | .letHintWitness line _ _ =>
    guard (line = hint.line)
    let [⟨_, .scalar offset⟩] := hint.bindings | none
    pure (.hint offset)
  | .hintWitness line destination _ =>
    guard (line = hint.line)
    let source ← map.encode ast destination
    pure (.advice (← value premises index source))
  | .let_ line _ (.call "hint_log2_ceil" args) =>
    guard (line = hint.line)
    let [⟨_, .scalar offset⟩] := hint.bindings | none
    let terms ← args.mapM (map.encode ast)
    pure (.hintLog offset (← terms.mapM (value premises index)))
  | .let_ line _ (.fieldDiv a b) =>
    guard (line = hint.line)
    let [destination] := hint.bindings | none
    let .scalar quotient := destination.location.term | none
    let .scalar numerator ← map.encode ast a | none
    let .scalar denominator ← map.encode ast b | none
    let multiplication ← Derive.equalityIndexed premises index (.mul quotient denominator) numerator
    pure (.division destination multiplication (← Derive.nonzero premises denominator))
  | .let_ line _ e =>
    guard (line = hint.line)
    let [destination] := hint.bindings | none
    let source ← map.encode ast e
    pure (.binding destination (← binding premises index source destination.location.term))
  | .call line name args =>
    guard (line = hint.line ∧ name ∈ adviceNames)
    let terms ← args.mapM (map.encode ast)
    pure (.hintCall (← terms.mapM (value premises index)))
  | .assertEq line a b =>
    guard (line = hint.line)
    let .scalar left ← map.encode ast a | none
    let .scalar right ← map.encode ast b | none
    pure (.assertion (← Derive.equalityIndexed premises index left right))
  | .assertNe line a b =>
    guard (line = hint.line)
    let .scalar left ← map.encode ast a | none
    let .scalar right ← map.encode ast b | none
    pure (.inequality (← Derive.nonzero premises (.add left right)))
  | .store line base offset e =>
    guard (line = hint.line)
    let target ← encodeStore ast map base offset
    let .scalar source ← map.encode ast e | none
    pure (.store (← Derive.equalityIndexed premises index target source))
  | _ => none

/-- Reconstruct a caller-frame inline parameter descriptor without trusting an unchecked alias. -/
def location (ast : Ast) (_premises : List Equation) (_index : DerivationIndex) (map : FrameMap) (e : Expr) : Option Compiler.Location := do
  match e with
  | .var name => pure (← map.lookup name).location
  | .gen => pure (.address none 1 none)
  | .gpow exponent => pure (.address none exponent none)
  | .genPow e => pure (.address none (← map.integer ast e) none)
  | .index (.var name) index =>
    let binding ← map.lookup name
    match binding.location with
    | .stack offset size =>
      let k ← map.integer ast index
      guard (k < size)
      pure (.scalar (offset + k))
    | _ =>
      let .scalar term ← map.encode ast e | none
      pure (.computed term)
  | .slice (.var name) lo hi =>
    let binding ← map.lookup name
    let l ← map.integer ast lo
    let h ← map.integer ast hi
    match binding.location with
    | .stack offset size =>
      guard (l ≤ h ∧ h ≤ size)
      pure (.stack (offset + l) (h - l))
    | .anchoredStack path offset size =>
      guard (l ≤ h ∧ h ≤ size)
      pure (.anchoredStack path (offset + l) (h - l))
    | _ => none
  | _ =>
    let .scalar term ← map.encode ast e | none
    pure (.computed term)

/-- Construct exact inline aliases and Const instantiations with one independently checked argument equality. -/
def inlineParameters (ast : Ast) (premises : List Equation) (index : DerivationIndex) (map : FrameMap) :
    List Param → List Expr → Option (List InlineParameterEvidence)
  | [], [] => some []
  | ⟨_, .const⟩ :: ps, _ :: es => return .const :: (← inlineParameters ast premises index map ps es)
  | ⟨_, .runtime .scalar⟩ :: ps, e :: es => do
    if let .var name := e then
      let _ ← map.lookup name
      return .lexical :: (← inlineParameters ast premises index map ps es)
    let destination ← location ast premises index map e
    let actual ← map.encode ast e
    let evidence ← binding premises index actual destination.term
    pure (.runtime destination evidence :: (← inlineParameters ast premises index map ps es))
  | ⟨_, .runtime (.stackBuf _)⟩ :: ps, e :: es => do
    let destination ← location ast premises index map e
    let actual ← map.encode ast e
    let evidence ← binding premises index actual destination.term
    pure (.runtime destination evidence :: (← inlineParameters ast premises index map ps es))
  | _, _ => none

/-- Expand static source control and construct a complete checked body certificate, retaining every hint occurrence. -/
def body (ast : Ast) (premises : List Equation) (index : DerivationIndex) :
    Nat → FrameMap → List Stmt → List Hint → Option (StaticCertificate × List ValueTerm × List Hint)
  | 0, _, _, _ => none
  | fuel + 1, map, statements, hints => do
    match statements with
    | .return_ _ es :: _ =>
      let actual ← es.mapM (map.encode ast)
      let evidence ← actual.mapM (value premises index)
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
        let step ← clause ast premises index map stmt hint
        let next ← checkFrameStep ast map premises stmt step
        let (certificate, output, remaining) ← body ast premises index fuel next rest hints
        pure (.step step certificate, output, remaining)
      else
        let f ← ast.function name
        guard f.inline
        let parameters ← inlineParameters ast premises index map f.params args
        let formal ← checkInlineParameters ast map premises f.params args parameters
        let specialized ← map.specialize ast f.params args f.body
        let (callee, actual, remaining) ← body ast premises index fuel formal specialized hints
        guard (actual.length = f.returns.length)
        let hint :: remaining := remaining | none
        guard (hint.line = line)
        let [target] := hint.bindings | none
        let [source] := actual | none
        let proof ← binding premises index source target.location.term
        let next ← checkInlineResults premises map [destination] actual [target] [proof]
        let (certificate, output, remaining) ← body ast premises index fuel next rest remaining
        pure (.inlineBind parameters callee [target] [proof] certificate, output, remaining)
    | .letTuple line names name args :: rest =>
      let f ← ast.function name
      guard f.inline
      let parameters ← inlineParameters ast premises index map f.params args
      let formal ← checkInlineParameters ast map premises f.params args parameters
      let specialized ← map.specialize ast f.params args f.body
      let (callee, actual, remaining) ← body ast premises index fuel formal specialized hints
      guard (actual.length = f.returns.length)
      let hint :: remaining := remaining | none
      guard (hint.line = line ∧ hint.bindings.length = actual.length)
      let proofs ← (actual.zip hint.bindings).mapM fun (source, target) =>
        binding premises index source target.location.term
      let next ← checkInlineResults premises map names actual hint.bindings proofs
      let (certificate, output, remaining) ← body ast premises index fuel next rest remaining
      pure (.inlineBind parameters callee hint.bindings proofs certificate, output, remaining)
    | stmt@(.call line name args) :: rest =>
      if name ∈ adviceNames then
        let hint :: hints := hints | none
        let step ← clause ast premises index map stmt hint
        let next ← checkFrameStep ast map premises stmt step
        let (certificate, output, remaining) ← body ast premises index fuel next rest hints
        pure (.step step certificate, output, remaining)
      else
        let f ← ast.function name
        guard f.inline
        let parameters ← inlineParameters ast premises index map f.params args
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
      let step ← clause ast premises index map stmt hint
      let next ← checkFrameStep ast map premises stmt step
      let (certificate, output, remaining) ← body ast premises index fuel next rest hints
      pure (.step step certificate, output, remaining)
    | [] => none

/-- Construct by-value return transfers with one checked equality per actual ABI cell. -/
def transfers (premises : List Equation) (index : DerivationIndex) :
    List Shape → List ValueTerm → List ValueTerm → Option (List TransferEvidence)
  | [], [], [] => some []
  | .scalar :: shapes, .scalar a :: actual, .scalar b :: formal => do
    pure (.scalar (← Derive.equalityIndexed premises index a b) :: (← transfers premises index shapes actual formal))
  | .stackBuf n :: shapes, .buffer a _ :: actual, .buffer b _ :: formal => do
    let copies ← (List.range n).mapM fun i => Derive.equalityIndexed premises index (.local (a * gpow i)) (.local (b * gpow i))
    pure (.buffer copies :: (← transfers premises index shapes actual formal))
  | _, _, _ => none

end Indexed

/-- Construct defined-value evidence with one independently built search index. -/
def value (premises : List Equation) := Indexed.value premises (Derive.searchIndex premises (Derive.defined premises))

/-- Construct a binding certificate through the shared indexed derivation algorithm. -/
def binding (premises : List Equation) := Indexed.binding premises (Derive.searchIndex premises (Derive.defined premises))

/-- Construct one source clause through the indexed certificate search. -/
def clause (ast : Ast) (premises : List Equation) := Indexed.clause ast premises (Derive.searchIndex premises (Derive.defined premises))

/-- Preserve the exact location metadata consumed by inline parameter construction. -/
def location (ast : Ast) (premises : List Equation) := Indexed.location ast premises (Derive.searchIndex premises (Derive.defined premises))

/-- Construct complete inline parameter evidence from a single premise search index. -/
def inlineParameters (ast : Ast) (premises : List Equation) := Indexed.inlineParameters ast premises (Derive.searchIndex premises (Derive.defined premises))

/-- Reuse one premise index across every statement and nested static inline body. -/
def body (ast : Ast) (premises : List Equation) := Indexed.body ast premises (Derive.searchIndex premises (Derive.defined premises))

/-- Reuse one premise index across every exact ABI return-copy obligation. -/
def transfers (premises : List Equation) := Indexed.transfers premises (Derive.searchIndex premises (Derive.defined premises))

/-- Construct a candidate complete range certificate from untrusted occurrence hints. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function)
    (hints : List Hint) : Option Range.Certificate := do
  let map ← Range.parameters 2 f.source.params
  let code := Range.linearCode raw f
  let premises := addressClosure (code.filterMap instructionEquation)
  let (source, actual, _) ← body ast premises (hints.length + f.size + 1) map f.source.body hints
  let .jump condition 0 1 ← raw[f.entry + f.size - 1]? | none
  let certificate : Range.Certificate := ⟨source,
    ← transfers premises f.source.returns actual (Range.results (2 + f.argumentCells) f.source.returns),
    condition, ← Derive.equality premises (.local (gpow condition)) (.constant 1)⟩
  pure certificate

/-- A generated certificate is accepted only through the independently proved range validator. -/
def range (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function)
    (hints : List Hint) : Option Range.Certificate := do
  let certificate ← candidate ast raw f hints
  guard (Range.validate ast raw f certificate)
  pure certificate

/-- Successful synthesis inherits the universal exact-image range theorem from the independent checker. -/
theorem range_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function)
    (hints : List Hint) (certificate : Range.Certificate) (generated : range ast raw f hints = some certificate) :
    Range.Correct ast raw f := by
  obtain ⟨result, _, rest⟩ := Option.bind_eq_some_iff.mp generated
  obtain ⟨checked, same⟩ := guard_some rest
  cases same
  exact Range.validate_sound ast raw f _ checked

end LeanVmSecurity.Recursion.Translation.Dsl.Synthesis

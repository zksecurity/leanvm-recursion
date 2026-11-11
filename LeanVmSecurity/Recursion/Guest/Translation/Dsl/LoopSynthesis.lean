/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EquationCasesSynthesis

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopValidation
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis

/-! Untrusted finite loop certificates are checked against every recursive edge and capture copy. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LoopSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Select a scalar source call through addition, multiplication or literal-denominator division. -/
def context : Expr → Option (ScalarContext × String × List Expr)
  | .call name args => if name ∈ ["const", "len", "addr", "f192", "hint_log2_ceil"] then none else some (.hole, name, args)
  | .add left right =>
    match context left with
    | some (inner, name, args) => some (.addLeft inner, name, args)
    | none => (context right).map fun (inner, name, args) => (.addRight inner, name, args)
  | .mul left right =>
    match context left with
    | some (inner, name, args) => some (.mulLeft inner, name, args)
    | none => (context right).map fun (inner, name, args) => (.mulRight inner, name, args)
  | .fieldDiv left _ => (context left).map fun (inner, name, args) => (.divLeft inner, name, args)
  | _ => none

/-- Construct a finite fallthrough certificate while retaining all occurrence destinations. -/
def body (ast : Ast) (premises : List Equation) : Nat → FrameMap → List Stmt → List Synthesis.Hint →
    Option (Fallthrough.Certificate × FrameMap × List Synthesis.Hint)
  | 0, _, _, _ => none
  | fuel + 1, map, statements, hints => do
    match statements with
    | [] => pure (.done, map, hints)
    | .if_ _ eq a b yes no _ :: rest =>
      let x ← map.integer ast a
      let y ← map.integer ast b
      let (certificate, final, remaining) ← body ast premises fuel map
        ((if (x == y) == eq then yes else no) ++ rest) hints
      pure (.branch certificate, final, remaining)
    | .unroll _ name lo hi inner :: rest =>
      let l ← map.integer ast lo
      let h ← map.integer ast hi
      guard (l ≤ h)
      let (certificate, final, remaining) ← body ast premises fuel map
        (unrollBody name inner l (h - l) ++ rest) hints
      pure (.unroll certificate, final, remaining)
    | stmt@(.call line name args) :: rest =>
      if name ∈ "assert_gpow" :: adviceNames then
        let hint :: hints := hints | none
        let clause ← Synthesis.clause ast premises map stmt hint
        let next ← checkFrameStep ast map premises stmt clause
        let (certificate, final, remaining) ← body ast premises fuel next rest hints
        pure (.step clause certificate, final, remaining)
      else
        let f ← ast.function name
        guard f.inline
        let parameters ← Synthesis.inlineParameters ast premises map f.params args
        let formal ← checkInlineParameters ast map premises f.params args parameters
        let specialized ← map.specialize ast f.params args f.body
        let (callee, actual, remaining) ← Synthesis.body ast premises fuel formal specialized hints
        guard (actual.length = f.returns.length)
        let hint :: remaining := remaining | none
        guard (hint.line = line)
        let (certificate, final, remaining) ← body ast premises fuel map rest remaining
        pure (.inlineCall parameters callee certificate, final, remaining)
    | stmt :: rest =>
      if let .let_ line _ expression := stmt then
        if let some (selected, name, args) := context expression then
          if let .hole := selected then pure () else
            let f ← ast.function name
            guard f.inline
            let parameters ← Synthesis.inlineParameters ast premises map f.params args
            let formal ← checkInlineParameters ast map premises f.params args parameters
            let specialized ← map.specialize ast f.params args f.body
            let (callee, actual, remaining) ← Synthesis.body ast premises fuel formal specialized hints
            let [.scalar returned] := actual | none
            let hint :: remaining := remaining | none
            guard (hint.line = line)
            let [target] := hint.bindings | none
            let scalar ← selected.encode ast map returned expression
            let proof ← Synthesis.binding premises (.scalar scalar) target.location.term
            let next ← checkContextInline ast premises map selected parameters callee target proof stmt
            let (certificate, final, remaining) ← body ast premises fuel next rest remaining
            return (.inlineContext selected parameters callee target proof certificate, final, remaining)
      if let some (name, args, names) := inlineBinding stmt then
        if name ∉ ["const", "len", "addr", "f192", "hint_log2_ceil"] then
          let f ← ast.function name
          guard f.inline
          let parameters ← Synthesis.inlineParameters ast premises map f.params args
          let formal ← checkInlineParameters ast map premises f.params args parameters
          let specialized ← map.specialize ast f.params args f.body
          let (callee, actual, remaining) ← Synthesis.body ast premises fuel formal specialized hints
          guard (actual.length = f.returns.length)
          let hint :: remaining := remaining | none
          let line := match stmt with | .let_ line .. | .letTuple line .. => line | _ => 0
          guard (hint.line = line ∧ hint.bindings.length = actual.length)
          let proofs ← (actual.zip hint.bindings).mapM fun (source, target) =>
            Synthesis.binding premises source target.location.term
          let next ← checkInlineResults premises map names actual hint.bindings proofs
          let (certificate, final, remaining) ← body ast premises fuel next rest remaining
          return (.inlineBind parameters callee hint.bindings proofs certificate, final, remaining)
      let hint :: hints := hints | none
      let clause ← Synthesis.clause ast premises map stmt hint
      let next ← checkFrameStep ast map premises stmt clause
      let (certificate, final, remaining) ← body ast premises fuel next rest hints
      pure (.step clause certificate, final, remaining)

/-- Find a finite base-field derivation from actual membership facts or pure frame addresses. -/
def base (bases : List Term) (term : Term) : Option BaseProof :=
  match term with
  | .frame offset => some (.frame offset)
  | .constant value => if IsInK value then some (.constant (value.limb 0)) else none
  | _ => (bases.zipIdx.find? (fun pair => pair.1 == term)).map fun pair => .premise pair.2

/-- Construct every by-value capture equality, including all cells of a captured buffer. -/
def captures (premises : List Equation) (index : DerivationIndex) (bases : List Term) (frame : Term) :
    Nat → List Param → Option (List AbiTransferEvidence)
  | _, [] => some []
  | offset, ⟨_, .runtime shape⟩ :: rest => do
    let proof ← match shape with
      | .scalar => pure (.scalar (← Derive.equalityIndexed premises index (.local (gpow offset)) (frame.cell (gpow offset))))
      | .stackBuf size => do
        let cells ← (List.range size).mapM fun i => Derive.equality premises
          (.local (gpow offset * gpow i)) (frame.cell (gpow offset * gpow i))
        pure (.buffer (.frame 1) (← base bases frame) cells)
    pure (proof :: (← captures premises index bases frame (offset + Compiler.shapeCells shape) rest))
  | _, _ => none

/-- Construct all tail obligations from the actual bound instructions and explicit invariant premises. -/
def tail (raw : Array Translation.Pinned.RawInstruction) (helper : Compiler.Function) (stop : Term)
    (premises : List Equation) (bases : List Term) : Option LoopTail.Certificate := do
  let .jump condition destination frame ← raw[helper.entry + helper.size - 2]? | none
  let .jump returnCondition 0 1 ← raw[helper.entry + helper.size - 1]? | none
  let code := ((raw.extract helper.entry (helper.entry + helper.size - 2)).toList).map (·.instruction)
  let facts := extendFacts helper.entry code premises bases
  let jump := Instr.jump (gpow condition) (gpow destination) (gpow frame)
  let facts := (facts.1 ++ instructionReadEquations jump, facts.2 ++ instructionBaseFacts jump)
  let pointer := Term.local (gpow frame)
  let index := Derive.searchIndex facts.1 (Derive.defined facts.1)
  let eq := Derive.equalityIndexed facts.1 index
  pure {
    code := code, condition := condition, destination := destination, frame := frame,
    returnCondition := returnCondition
    comparison := ← eq (.local (gpow condition)) (.add LoopTail.advanced stop)
    destinationProof := ← eq (.local (gpow destination)) (.constant (ofK (gpow helper.entry)))
    returnProof := ← eq (.local (gpow returnCondition)) (.constant 1)
    pcProof := ← eq (.load pointer 1) (.local 1)
    fpProof := ← eq (.load pointer g) (.local g)
    counterProof := ← eq (.load pointer (gpow 2)) LoopTail.advanced
    stopProof := ← eq (stop.inFrame pointer) stop
    equations := ← premises.mapM fun invariant => EquationCasesSynthesis.candidate facts.1 index ⟨invariant.left.inFrame pointer, invariant.right.inFrame pointer⟩
    bases := ← bases.mapM fun term => base facts.2 (term.inFrame pointer)
    captures := ← captures facts.1 index facts.2 pointer 3 helper.source.params.tail }

/-- A constructed finite loop certificate is accepted only by the independent sound checker. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (helper : Compiler.Function)
    (outer : FrameMap) (counter : String) (statements : List Stmt) (stop : Term)
    (premises : List Equation) (bases : List Term) (hints : List Synthesis.Hint) : Option LoopValidation.Certificate := do
  let edge ← tail raw helper stop premises bases
  let (source, _, _) ← body ast (addressClosure (edge.facts helper.entry premises bases).1)
    (hints.length + helper.size + 1) (LoopState.sourceMap outer counter) statements hints
  let certificate := LoopValidation.Certificate.mk edge source
  let _ ← LoopValidation.check ast raw helper outer counter statements stop premises bases certificate
  pure certificate

/-- Successful synthesis provides an independently accepted certificate for the complete finite loop rule. -/
theorem candidate_checked (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (helper : Compiler.Function)
    (outer : FrameMap) (counter : String) (statements : List Stmt) (stop : Term)
    (premises : List Equation) (bases : List Term) (hints : List Synthesis.Hint) (certificate : LoopValidation.Certificate)
    (generated : candidate ast raw helper outer counter statements stop premises bases hints = some certificate) :
    ∃ result, LoopValidation.check ast raw helper outer counter statements stop premises bases certificate = some result := by
  obtain ⟨edge, _, rest⟩ := Option.bind_eq_some_iff.mp generated
  obtain ⟨source, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨result, checked, same⟩ := Option.bind_eq_some_iff.mp rest
  cases same
  exact ⟨result, checked⟩

end LeanVmSecurity.Recursion.Translation.Dsl.LoopSynthesis

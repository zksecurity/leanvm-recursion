/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ChainedDispatch
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.InlineDispatchSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowOccurrence
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis

/-! Untrusted chain construction retains each original source match and every actual table footer. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ChainedDispatchSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Consecutive matches belong to one chain only when every original arm calls an inline template. -/
def inlineMatch (ast : Ast) : Stmt → Bool
  | .match_ _ _ _ arms => !arms.isEmpty && arms.all (fun arm => match arm with
      | .call name _ => (ast.function name).any (·.inline)
      | _ => false)
  | _ => false

/-- A synthesized chain retains each checked arm body and the exact common final scope. -/
structure Result (α : Type) where
  /-- Every original source match has its complete original target family. -/
  stages : List (ChainedDispatch.Stage × (Nat → α))
  /-- The exact physical join after the final source match. -/
  join : Nat
  /-- The common symbolic caller scope after the chain. -/
  map : FrameMap
  /-- Only common established result reads survive the chain. -/
  equations : List Equation

/-- Construct every original arm once, preserving its exact specialized body and physical footer. -/
def build {α : Type}
    (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (entry : Nat)
    (body : Nat → Nat → FrameMap → List Equation → List Term → List Stmt → List FlowOccurrence →
      Option (α × ChainedDispatch.Returned)) :
    (Nat → Nat) → FrameMap → List Equation → List Term → List Stmt → List FlowOccurrence → Option (Result α)
  | target, map, premises, bases, .match_ line selected _ arms :: statements,
      .node actual _ finish bindings children :: remaining => do
    guard (actual = line)
    let names ← InlineDispatch.names selected
    let index := Derive.searchIndex premises (Derive.defined premises)
    let join := entry + finish
    let built ← arms.zipIdx.mapM fun (expression, i) => do
      let .call name args := expression | failure
      let f ← ast.function name
      guard f.inline
      let parameters ← Synthesis.Indexed.inlineParameters ast premises index map f.params args
      let formal ← checkInlineParameters ast map premises f.params args parameters
      let specialized ← map.specialize ast f.params args f.body
      let armStop := if i + 1 < arms.length then target (i + 1) else join
      let hints := children.filter (fun (.node _ begin _ _ _) => target i ≤ entry + begin && entry + begin < armStop)
      let (certificate, returned) ← body (target i) armStop formal premises bases specialized hints
      guard (returned.terms.length = f.returns.length ∧ returned.terms.length = bindings.length)
      let code := ((raw.extract returned.stop armStop).toList.takeWhile fun ins =>
        ins.instruction.opcode != .jump && ins.instruction.opcode != .keccak).map (·.instruction)
      let facts := extendFacts returned.stop code returned.equations returned.bases
      let proofs ← (returned.terms.zip bindings).mapM fun (term, binding) =>
        Synthesis.binding facts.1 term binding.location.term
      let next ← checkInlineResults facts.1 map names returned.terms bindings proofs
      let footer ← match statements with
        | .match_ _ _ expression nextArms :: _ => do
          let setup ← InlineDispatchSynthesis.candidate ast raw (returned.stop + code.length) next facts.1 expression nextArms.length
          pure (ChainedDispatch.Footer.dispatch code setup)
        | [] => do
          let edge ← if returned.stop + code.length == join then pure (InlineDispatch.Edge.fallthrough code) else do
            let .jump condition destination frame ← raw[returned.stop + code.length]? | failure
            pure (InlineDispatch.Edge.jump ⟨code, condition, destination, frame,
              ← Derive.equality facts.1 (.local (gpow condition)) (.constant 1),
              ← Derive.equality facts.1 (.local (gpow destination)) (.constant (ofK (gpow join))),
              ← Derive.equality facts.1 (.local (gpow frame)) (.frame 1)⟩)
          guard (edge.check raw returned.stop join returned.equations returned.bases)
          pure (.join edge)
        | _ => failure
      pure ((⟨parameters, proofs, footer⟩ : ChainedDispatch.Arm), certificate, next)
    let (_, _, next) :: _ := built | failure
    guard (built.all fun (_, _, found) => decide (found = next))
    let defaultArm : ChainedDispatch.Arm := ⟨[], [], .join (.fallthrough [])⟩
    let stage : ChainedDispatch.Stage := ⟨target, bindings, next, fun i => (built[i]?.map (·.1)).getD defaultArm⟩
    let branches := fun i => (built[i]?.map (·.2.1))
    let some firstBranch := branches 0 | failure
    let certificates := fun i => (branches i).getD firstBranch
    let equations := premises ++ inlineResultFacts bindings
    match statements with
    | [] => pure ⟨[(stage, certificates)], join, next, equations⟩
    | _ :: _ => do
      let .dispatch _ setup := (stage.arm 0).footer | failure
      let result ← build ast raw entry body setup.target next equations bases statements remaining
      pure { result with stages := (stage, certificates) :: result.stages }
  | _, _, _, _, _, _ => failure

end LeanVmSecurity.Recursion.Translation.Dsl.ChainedDispatchSynthesis

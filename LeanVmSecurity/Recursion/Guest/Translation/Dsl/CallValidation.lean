/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CallParameters
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Calls

/-! Static callee checking computes the source specialization and discharges the complete body contract. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A callee certificate binds its complete raw range, actual argument transfers and source-body derivation. -/
structure CalleeCertificate where
  /-- Compiler range and runtime ABI metadata; its source body is supplied by checked specialization. -/
  compiled : Compiler.Function
  /-- One Const substitution or runtime transfer for every source parameter. -/
  parameters : List CallParameterEvidence
  /-- Complete source-body and result-copy evidence. -/
  body : Range.Certificate

/-- Check the actual named source function after specialization at the caller's exact environment. -/
def checkCallee (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (caller : FrameMap)
    (frame : Term) (premises : List Equation) (bases : List Term) (name : String) (args : List Expr)
    (certificate : CalleeCertificate) : Option (Compiler.Function × FrameMap) := do
  let source ← ast.function name
  guard (source.inline = false)
  let map ← checkCallParameters ast caller frame premises bases source.params args certificate.parameters
  let specialized ← caller.specialize ast source.params args source.body
  let compiled := { certificate.compiled with source :=
    { certificate.compiled.source with body := specialized, returns := source.returns } }
  guard (Range.validateAt ast raw compiled map certificate.body)
  pure (compiled, map)

/-- Accepted callee checking proves source invocation and exact returned ABI values on the same committed image. -/
theorem checkCallee_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (caller : FrameMap)
    (frame : Term) (premises : List Equation) (bases : List Term) (name : String) (args : List Expr)
    (certificate : CalleeCertificate) (compiled : Compiler.Function) (map : FrameMap)
    (checked : checkCallee ast raw caller frame premises bases name args certificate = some (compiled, map))
    {κ : Nat} (image : MemImage κ) (fp callee : K) (env : Env)
    (represents : caller.Represents env image.read fp)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (pointer : frame.eval image.read fp = some (ofK callee)) (steps : Nat)
    (execution : run (Range.program raw) image steps ⟨gpow compiled.entry, callee⟩ =
      some (Regs.final (Range.program raw))) :
    ∃ values, Invoke ast image.read env name args values ∧
      valueTuple image.read callee (Range.results (2 + compiled.argumentCells) compiled.source.returns) = some values := by
  obtain ⟨source, found, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨notInline, rest⟩ := guard_some rest
  obtain ⟨formals, paramsChecked, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨specialized, specializedChecked, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rangeChecked, same⟩ := guard_some rest
  cases same
  obtain ⟨calleeEnv, parameters, represented⟩ := checkCallParameters_sound ast caller frame premises bases
    image.read fp callee env represents valid baseValid pointer source.params args certificate.parameters map paramsChecked
  obtain ⟨actual, output, body, tuple, transfers, widthX, widthY⟩ :=
    Range.validateAt_sound ast raw _ map certificate.body rangeChecked image steps callee execution calleeEnv represented
  refine ⟨output, Invoke.body found ?_ ?_ body ?_ widthX widthY, tuple⟩
  · simpa only [notInline] using parameters
  · exact (caller.specialize_sound ast source.params args source.body env image.read fp represents) ▸ specializedChecked
  · simp only [notInline, Bool.false_eq_true, ↓reduceIte]
    exact transfers

/-- Accepted static callee checking also fixes the exact saved-register return and its shorter continuation. -/
theorem checkCallee_exit (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (caller : FrameMap)
    (frame : Term) (premises : List Equation) (bases : List Term) (name : String) (args : List Expr)
    (certificate : CalleeCertificate) (compiled : Compiler.Function) (map : FrameMap)
    (checked : checkCallee ast raw caller frame premises bases name args certificate = some (compiled, map))
    {κ : Nat} (image : MemImage κ) (callee pc fp : K) (steps : Nat)
    (savedPc : image.read callee = some (ofK pc))
    (savedFp : image.read (callee * g) = some (ofK fp))
    (execution : run (Range.program raw) image steps ⟨gpow compiled.entry, callee⟩ =
      some (Regs.final (Range.program raw))) :
    ∃ remaining, steps = compiled.size + remaining ∧
      run (Range.program raw) image remaining ⟨pc, fp⟩ = some (Regs.final (Range.program raw)) := by
  obtain ⟨source, _, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, rest⟩ := guard_some rest
  obtain ⟨formals, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨specialized, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rangeChecked, same⟩ := guard_some rest
  cases same
  exact Range.exit_sound ast raw _ map certificate.body rangeChecked image steps callee pc fp savedPc savedFp execution

end LeanVmSecurity.Recursion.Translation.Dsl

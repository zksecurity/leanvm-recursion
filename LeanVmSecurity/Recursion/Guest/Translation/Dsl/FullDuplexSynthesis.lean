/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FullDuplexStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DuplexSynthesis

/-! Untrusted full-rate duplex search supplies independently checked source-word certificates. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.FullDuplexSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Candidate construction checks the full source call against the actual fetched precompile. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) : Option (Instr × FullDuplex.Certificate × List Equation) := do
  let .call _ "keccak" [a, b, out, .call "__kw_tail" [tailExpression], .call "__kw_cap" [capacity]] := stmt | none
  let instruction := (← raw[start]?).instruction
  let .keccak om tail b8 cap output false false := instruction | none
  let facts := premises ++ Duplex.readFacts om tail b8 cap output
  let index := Derive.searchIndex facts (Derive.defined facts)
  let inputs := Duplex.inputTerms om tail b8 cap
  let left ← DuplexSynthesis.words ast map facts index a 2 (fun i => inputs ⟨i.val, by omega⟩)
  let right ← DuplexSynthesis.words ast map facts index b 2 (fun i => inputs ⟨2 + i.val, by omega⟩)
  let caps ← DuplexSynthesis.suffix ast map facts index capacity 5 (fun i => inputs ⟨8 + i.val, by omega⟩)
  let tailProofs ← DuplexSynthesis.words ast map facts index tailExpression 4 (fun i => inputs ⟨4 + i.val, by omega⟩)
  let outputSize ← SourceWords.size ast map out
  let outputProofs ← DuplexSynthesis.suffix ast map facts index out outputSize (fun i => .local (output * gpow i.val))
  let certificate : FullDuplex.Certificate := ⟨(fun i => left i.val), (fun i => right i.val), (fun i => caps i.val),
    (fun i => tailProofs i.val), outputProofs⟩
  pure (instruction, certificate, ← FullDuplexStep.check ast raw start map premises stmt instruction certificate)

end LeanVmSecurity.Recursion.Translation.Dsl.FullDuplexSynthesis

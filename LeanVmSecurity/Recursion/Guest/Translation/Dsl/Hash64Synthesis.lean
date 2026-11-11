/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Hash64Step
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DuplexSynthesis

/-! Untrusted padded-hash search proves all source words and all fixed padding cells. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Hash64Synthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Candidate construction checks the full source call against the actual fetched precompile. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start finish : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) : Option (Instr × List Instr × Hash64.Certificate × List Equation) := do
  let .call _ "keccak" [a, b, out] := stmt | none
  let instruction := (← raw[start]?).instruction
  let .keccak om tail b8 cap output false false := instruction | none
  guard (start + 1 ≤ finish)
  let copies := ((raw.extract (start + 1) finish).toList).map (·.instruction)
  let facts := (extendFacts (start + 1) copies (premises ++ Duplex.readFacts om tail b8 cap output) []).1
  let index := Derive.searchIndex facts (Derive.defined facts)
  let inputs := Duplex.inputTerms om tail b8 cap
  let left ← DuplexSynthesis.words ast map facts index a 2 (fun i => inputs ⟨i.val, by omega⟩)
  let right ← DuplexSynthesis.words ast map facts index b 2 (fun i => inputs ⟨2 + i.val, by omega⟩)
  let padding ← DuplexSynthesis.family 9 fun i =>
    Derive.equalityIndexed facts index (inputs ⟨4 + i.val, by omega⟩) (.constant (Padded64.suffix i))
  let outputSize ← SourceWords.size ast map out
  let outputProofs ← DuplexSynthesis.suffix ast map facts index out outputSize (fun i => .local (output * gpow i.val))
  let certificate : Hash64.Certificate := ⟨(fun i => left i.val), (fun i => right i.val), (fun i => padding i.val), outputProofs⟩
  pure (instruction, copies, certificate, ← Hash64Step.check ast raw start map premises stmt instruction copies certificate)

end LeanVmSecurity.Recursion.Translation.Dsl.Hash64Synthesis

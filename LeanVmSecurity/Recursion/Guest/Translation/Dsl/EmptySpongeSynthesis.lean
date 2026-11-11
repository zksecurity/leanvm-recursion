/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EmptySpongeStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DuplexSynthesis

/-! Empty finalization search retains every original state word, padding value and result copy. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.EmptySpongeSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Construct independently checked evidence for the exact fetched empty-message finalization. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start finish : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) : Option (Instr × List Instr × EmptySponge.Certificate × List Equation) := do
  let .call _ "keccak_cells" [.listLit [.lit 0], out, .call "__kw_state" [state], .call "__kw_len" [.lit 0]] := stmt | none
  let instruction := (← raw[start]?).instruction
  let .keccak om tail b8 cap output false false := instruction | none
  guard (start + 1 ≤ finish)
  let copies := ((raw.extract (start + 1) finish).toList).map (·.instruction)
  let facts := (extendFacts (start + 1) copies (premises ++ Duplex.readFacts om tail b8 cap output) []).1
  let index := Derive.searchIndex facts (Derive.defined facts)
  let inputs := Duplex.inputTerms om tail b8 cap
  let words ← DuplexSynthesis.words ast map facts index state 13 (EmptySponge.stateTerm inputs)
  let outputSize ← SourceWords.size ast map out
  let outputs ← DuplexSynthesis.suffix ast map facts index out outputSize (fun i => .local (output * gpow i.val))
  let evidence : EmptySponge.Certificate := ⟨(fun i => words i.val), outputs⟩
  pure (instruction, copies, evidence, ← EmptySpongeStep.check ast raw start map premises stmt instruction copies evidence)

end LeanVmSecurity.Recursion.Translation.Dsl.EmptySpongeSynthesis

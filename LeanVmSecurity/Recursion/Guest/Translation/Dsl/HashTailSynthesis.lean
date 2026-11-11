/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.HashTailStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DuplexSynthesis

/-! Untrusted padded-hash search proves all source words and all fixed padding cells. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.HashTailSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Candidate construction checks the full source call against the actual fetched precompile. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start finish : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) : Option (Instr × List Instr × HashTail.Certificate × List Equation) := do
  let .call _ "keccak" [a, b, out, .call "__kw_tail" [extra], .call "__kw_len" [length]] := stmt | none
  let instruction := (← raw[start]?).instruction
  let .keccak om tail b8 cap output false false := instruction | none
  guard (start + 1 ≤ finish)
  let copies := ((raw.extract (start + 1) finish).toList).map (·.instruction)
  let facts := (extendFacts (start + 1) copies (premises ++ Duplex.readFacts om tail b8 cap output) []).1
  let index := Derive.searchIndex facts (Derive.defined facts)
  let inputs := Duplex.inputTerms om tail b8 cap
  let lengthValue ← map.integer ast length
  guard (lengthValue % 16 = 0)
  let countValue := lengthValue / 16
  if countBound : countValue < 9 then
    let count : Fin 9 := ⟨countValue, countBound⟩
    let left ← DuplexSynthesis.words ast map facts index a 2 (fun i => HashTail.sourceTerm count inputs ⟨i.val, by omega⟩)
    let right ← DuplexSynthesis.words ast map facts index b 2 (fun i => HashTail.sourceTerm count inputs ⟨2 + i.val, by omega⟩)
    let extraWords ← DuplexSynthesis.words ast map facts index extra 4 (fun i => HashTail.sourceTerm count inputs ⟨4 + i.val, by omega⟩)
    let lengthTerm ← SourceWords.scalar ast map length
    let lengthProof ← Derive.equalityIndexed facts index lengthTerm (.constant (literal (16 * count.val)))
    let padding ← DuplexSynthesis.family 13 fun i =>
      if i.val < count.val then some (.premise 0) else
        Derive.equalityIndexed facts index (inputs i) (.constant (HashWholeSpec.fixed ⟨count.val, by omega⟩ i))
    let outputSize ← SourceWords.size ast map out
    let outputProofs ← DuplexSynthesis.suffix ast map facts index out outputSize (fun i => .local (output * gpow i.val))
    let certificate : HashTail.Certificate := ⟨count, (fun i => if i.val < 2 then left i.val else if i.val < 4 then right (i.val - 2) else extraWords (i.val - 4)), lengthProof, (fun i => padding i.val), outputProofs⟩
    pure (instruction, copies, certificate, ← HashTailStep.check ast raw start map premises stmt instruction copies certificate)

  else none

end LeanVmSecurity.Recursion.Translation.Dsl.HashTailSynthesis

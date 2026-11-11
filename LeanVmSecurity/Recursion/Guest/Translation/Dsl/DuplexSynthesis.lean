/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DuplexStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

/-! Untrusted short-duplex search supplies independently checked source-word and omitted-zero certificates. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.DuplexSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Construct a finite family of equality certificates and retain its actual index order. -/
def family (n : Nat) (build : Fin n → Option EqualityProof) : Option (Nat → EqualityProof) := do
  let proofs ← (List.finRange n).mapM build
  pure fun i => proofs[i]?.getD (.constant 0)

/-- Construct all word equalities from the original source list or physical run. -/
def words (ast : Ast) (map : FrameMap) (premises : List Equation) (index : DerivationIndex) (expression : Expr)
    (n : Nat) (actual : Fin n → Term) : Option (Nat → EqualityProof) :=
  family n fun i => do
    let term ← SourceWords.word ast map expression i.val
    Derive.equalityIndexed premises index term (actual i)

/-- Construct exactly the capacity or output suffix accesses, without inspecting any unused cells. -/
def suffix (ast : Ast) (map : FrameMap) (premises : List Equation) (index : DerivationIndex) (expression : Expr)
    (count : Nat) (actual : Fin count → Term) : Option (Nat → EqualityProof) := do
  let term ← map.encode ast expression
  let n ← term.runSize
  guard (count ≤ n)
  family count fun i => do
    let word ← term.word (n - count + i.val)
    Derive.equalityIndexed premises index word (actual i)

/-- Candidate construction checks the full source call against the actual fetched precompile. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) : Option (Instr × Duplex.Certificate × List Equation) := do
  let .call _ "keccak" [a, b, out, .call "__kw_cap" [capacity]] := stmt | none
  let instruction := (← raw[start]?).instruction
  let .keccak om tail b8 cap output false false := instruction | none
  let facts := premises ++ Duplex.readFacts om tail b8 cap output
  let index := Derive.searchIndex facts (Derive.defined facts)
  let inputs := Duplex.inputTerms om tail b8 cap
  let left ← words ast map facts index a 2 (fun i => inputs ⟨i.val, by omega⟩)
  let right ← words ast map facts index b 2 (fun i => inputs ⟨2 + i.val, by omega⟩)
  let caps ← suffix ast map facts index capacity 5 (fun i => inputs ⟨8 + i.val, by omega⟩)
  let zeroTail ← family 4 fun i => Derive.equalityIndexed facts index (inputs ⟨4 + i.val, by omega⟩) (.constant 0)
  let outputSize ← SourceWords.size ast map out
  let outputProofs ← suffix ast map facts index out outputSize (fun i => .local (output * gpow i.val))
  let certificate : Duplex.Certificate := ⟨(fun i => left i.val), (fun i => right i.val), (fun i => caps i.val),
    (fun i => zeroTail i.val), outputProofs⟩
  pure (instruction, certificate, ← DuplexStep.check ast raw start map premises stmt instruction certificate)

end LeanVmSecurity.Recursion.Translation.Dsl.DuplexSynthesis

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CounterHashStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ByteBoundSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DuplexSynthesis

/-! Counter hash search proves the original words, all twelve unused counter bytes and each actual permutation lane. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.CounterHashSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Source forms retain the same complete word order used by the byte-counted intrinsic. -/
def source (ast : Ast) (map : FrameMap) : CounterHash.Input → Option (List Term)
  | .cells message => do
    let size ← SourceWords.size ast map message
    (List.range size).mapM (SourceWords.word ast map message)
  | .short a b => do
    guard (SourceWords.size ast map a == some 2 && SourceWords.size ast map b == some 2)
    pure ((← (List.range 2).mapM (SourceWords.word ast map a)) ++
      (← (List.range 2).mapM (SourceWords.word ast map b)))

/-- Complete candidate construction retains every source byte and checks the exact fetched instruction stream. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start finish : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) : Option (List Instr × CounterHash.Certificate × List Equation) := do
  let (input, out, length) ← CounterHashStep.decode stmt
  let values ← source ast map input
  guard (!values.isEmpty)
  let count := values.length - 1
  let lengthTerm ← SourceWords.scalar ast map length
  if let .constant value := lengthTerm then guard (value = literal (16 * count + 4))
  let code := ((raw.extract start finish).toList).map (·.instruction)
  let bindings := WholeSpongeStep.bindings code
  let facts := WholeSpongeStep.facts start code premises
  let index := Derive.searchIndex facts (Derive.defined facts)
  let lengthProof ← Derive.equalityIndexed facts index lengthTerm (.constant (literal (16 * count + 4)))
  let terms := fun i : Fin (count + 1) => values[i.val]?.getD (.constant 0)
  let canonical ← (List.finRange (count + 1)).mapM fun i =>
    Derive.equalityIndexed facts index (.limb (terms i) 2) (.constant 0)
  let width ← ByteBoundSynthesis.candidate facts (terms (Fin.last count))
  let provisional : CounterPermutation.Certificate := ⟨count, terms,
    (fun i => canonical[i.val]?.getD (.constant 0)), width, fun _ _ => .constant 0⟩
  let laneFacts := CounterPermutation.facts facts provisional
  let laneIndex := Derive.searchIndex laneFacts (Derive.defined laneFacts)
  guard (bindings.size = 2 * count / 17 + 1)
  let lanes ← (List.finRange bindings.size).mapM fun b => (List.finRange 25).mapM fun i =>
    let actual := bindings[b]
    let left := SpongeLanes.physical actual.inputOdd
      (Duplex.inputTerms actual.message actual.tail actual.boundary actual.capacity) i
    let right := CounterPermutation.expected bindings provisional b i
    Derive.equalityIndexed laneFacts laneIndex left right
  let permutation := { provisional with lanes := fun b i => (lanes[b]?.getD [])[i.val]?.getD (.constant 0) }
  let words ← values.mapM fun term => Derive.equalityIndexed facts index term term
  let last ← bindings[bindings.size - 1]?
  let outputSize ← SourceWords.size ast map out
  let outputs ← DuplexSynthesis.suffix ast map facts index out outputSize (fun i => .local (last.output * gpow i.val))
  let certificate : CounterHash.Certificate := ⟨permutation,
    (fun i => words[i]?.getD (.constant 0)), lengthProof, outputs⟩
  pure (code, certificate, ← CounterHashStep.check ast raw start map premises stmt code certificate)

end LeanVmSecurity.Recursion.Translation.Dsl.CounterHashSynthesis

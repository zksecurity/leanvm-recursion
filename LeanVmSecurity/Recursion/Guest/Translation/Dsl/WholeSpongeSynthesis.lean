/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.WholeSpongeStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DuplexSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PureSynthesis

/-! Untrusted whole-sponge search retains every original word, physical block and exact lane derivation. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.WholeSpongeSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Every original source word retains its exact expression and independently derived canonicality. -/
def words (ast : Ast) (map : FrameMap) (premises : List Equation) (index : DerivationIndex) (expression : Expr) : Option SpongeWords.Certificate := do
  if let .listComp body name lo hi := expression then
    let l ← map.integer ast lo
    let h ← map.integer ast hi
    guard (l ≤ h)
    let n := h - l
    let values ← (List.finRange n).mapM fun i =>
      PureSynthesis.scalar ast map premises index (body.substitute name (.lit (l + i.val)))
    let terms := fun i : Fin n => (values[i.val]?.map (·.1)).getD (.constant 0)
    let proofs := fun i : Fin n => (values[i.val]?.map (·.2)).getD (.encoded (.constant 0))
    let canonical ← (List.finRange n).mapM fun i => Derive.equalityIndexed premises index (.limb (terms i) 2) (.constant 0)
    let certificate : SpongeWords.Certificate := ⟨n, terms, .comprehension proofs,
      fun i => canonical[i.val]?.getD (.constant 0)⟩
    guard (SpongeWords.check ast map premises expression certificate)
    return certificate
  let n ← SourceWords.size ast map expression
  let terms ← (List.finRange n).mapM fun i => SourceWords.word ast map expression i.val
  let terms := fun i : Fin n => terms[i.val]?.getD (.constant 0)
  let proof ← (List.finRange n).mapM fun i => Derive.equalityIndexed premises index (terms i) (terms i)
  let canonical ← (List.finRange n).mapM fun i => Derive.equalityIndexed premises index (.limb (terms i) 2) (.constant 0)
  let certificate : SpongeWords.Certificate := ⟨n, terms,
    (.ordinary (fun i => proof[i.val]?.getD (.constant 0))), (fun i => canonical[i.val]?.getD (.constant 0))⟩
  guard (SpongeWords.check ast map premises expression certificate)
  pure certificate

/-- Every source-carried initial state requires all thirteen original reads and canonical coefficients. -/
def initial (ast : Ast) (map : FrameMap) (premises : List Equation) (index : DerivationIndex) : Option Expr → Option SpongeInitial.Certificate
  | none => some .zero
  | some source => do
    let terms ← (List.finRange 13).mapM fun i => SourceWords.word ast map source i.val
    let terms := fun i : Fin 13 => terms[i.val]?.getD (.constant 0)
    let words ← (List.finRange 13).mapM fun i => Derive.equalityIndexed premises index (terms i) (terms i)
    let canonical ← (List.finRange 13).mapM fun i => Derive.equalityIndexed premises index (.limb (terms i) 2) (.constant 0)
    let evidence := SpongeInitial.Certificate.state terms
      (fun i => words[i.val]?.getD (.constant 0)) (fun i => canonical[i.val]?.getD (.constant 0))
    guard (SpongeInitial.check ast map premises (some source) evidence)
    pure evidence

/-- Construct independently checked complete sponge evidence from the exact compiler-exported statement interval. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start finish : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) : Option (List Instr × WholeSponge.Certificate × List Equation) := do
  let .call _ "keccak_cells" args := stmt | none
  let (message, out, state, finalize) ← SpongeCall.decode args
  let code := ((raw.extract start finish).toList).map (·.instruction)
  let bindings := WholeSpongeStep.bindings code
  let facts := WholeSpongeStep.facts start code premises
  let index := Derive.searchIndex facts (Derive.defined facts)
  let source ← words ast map facts index message
  let previous ← initial ast map facts index state
  guard (bindings.size = SpongeStream.blocks finalize source.count)
  let lanes ← (List.finRange bindings.size).mapM fun b => (List.finRange 25).mapM fun i =>
    let actual := bindings[b]
    Derive.equalityIndexed facts index (SpongeLanes.physical actual.inputOdd
      (Duplex.inputTerms actual.message actual.tail actual.boundary actual.capacity) i)
      (WholeSponge.expected finalize previous bindings source b i)
  let last ← bindings[bindings.size - 1]?
  let outputSize ← SourceWords.size ast map out
  let outputs ← DuplexSynthesis.suffix ast map facts index out outputSize (fun i => .local (last.output * gpow i.val))
  let certificate : WholeSponge.Certificate := ⟨source, previous,
    (fun b i => (lanes[b]?.getD [])[i.val]?.getD (.constant 0)), outputs⟩
  pure (code, certificate, ← WholeSpongeStep.check ast raw start map premises stmt code certificate)

end LeanVmSecurity.Recursion.Translation.Dsl.WholeSpongeSynthesis

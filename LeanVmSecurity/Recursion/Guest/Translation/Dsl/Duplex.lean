/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.String.Lemmas.TakeDrop
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ShortDuplex
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceSuffix

/-! Short overwrite-duplex certificates bind source operands to actual instruction cells and prove every omitted zero. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Duplex
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Every explicit input, capacity word, omitted tail and visible output has its own equality derivation. -/
structure Certificate where
  /-- The first two source words retain their original expression. -/
  left : Fin 2 → EqualityProof
  /-- The second two source words retain their original expression. -/
  right : Fin 2 → EqualityProof
  /-- Only the five trailing capacity words are accessed. -/
  capacity : Fin 5 → EqualityProof
  /-- All four omitted source rate cells must actually be zero. -/
  zeroTail : Fin 4 → EqualityProof
  /-- Each visible output uses the actual precompile output run. -/
  output : Nat → EqualityProof

/-- Exact instruction input terms preserve independent first-word offsets and consecutive trailing runs. -/
def inputTerms (om : Fin 4 → K) (tail b8 cap : K) (i : Fin 13) : Term :=
  .local (KeccakFacts.inputOffset om tail b8 cap i)

/-- Executed precompiles establish every demanded input and output read as a defined reflexive equality. -/
def readFacts (om : Fin 4 → K) (tail b8 cap output : K) : List Equation :=
  (List.ofFn (fun i : Fin 13 => ⟨inputTerms om tail b8 cap i, inputTerms om tail b8 cap i⟩) ++
    List.ofFn (fun i : Fin 13 => ⟨.local (output * gpow i.val), .local (output * gpow i.val)⟩)) ++
    (List.ofFn (fun i : Fin 13 => ⟨.limb (inputTerms om tail b8 cap i) 2, .constant 0⟩) ++
    List.ofFn (fun i : Fin 13 => ⟨.limb (.local (output * gpow i.val)) 2, .constant 0⟩))

/-- Read facts follow from the actual precompile relation without asserting arbitrary hinted cells. -/
theorem readFacts_sound (read : K → Option E) (regs next : Regs K) (om : Fin 4 → K)
    (tail b8 cap output : K) (oddIn oddOut : Bool)
    (executed : executeWith read regs (.keccak om tail b8 cap output oddIn oddOut) = some next) :
    ∀ eq ∈ readFacts om tail b8 cap output, eq.Holds read regs.fp := by
  obtain ⟨inputs, outputs, inputReads, outputReads, relation, _⟩ :=
    KeccakFacts.instruction_sound read regs next om tail b8 cap output oddIn oddOut executed
  intro eq member
  rcases List.mem_append.mp member with reads | coefficients
  · rcases List.mem_append.mp reads with input | output
    · obtain ⟨i, same⟩ := List.mem_ofFn.mp input
      subst eq
      exact ⟨inputs i, inputReads i, inputReads i⟩
    · obtain ⟨i, same⟩ := List.mem_ofFn.mp output
      subst eq
      exact ⟨outputs i, outputReads i, outputReads i⟩
  · rcases List.mem_append.mp coefficients with input | outputMember
    · obtain ⟨i, same⟩ := List.mem_ofFn.mp input
      subst eq
      refine ⟨0, ?_, rfl⟩
      change (read (regs.fp * KeccakFacts.inputOffset om tail b8 cap i)).map (fun x => ofK (x.limb 2)) = some 0
      rw [inputReads i, Option.map_some, relation.1 i]
      rfl
    · obtain ⟨i, same⟩ := List.mem_ofFn.mp outputMember
      subst eq
      refine ⟨0, ?_, rfl⟩
      change (read (regs.fp * (output * gpow i.val))).map (fun x => ofK (x.limb 2)) = some 0
      rw [outputReads i, Option.map_some, relation.2 i, stateToCells_canonical]
      rfl

/-- Check a short source duplex against exact actual input and output locations. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (a b out capacity : Expr)
    (om : Fin 4 → K) (tail b8 cap output : K) (certificate : Certificate) : Option (Nat × Nat) := do
  let inputs := inputTerms om tail b8 cap
  guard (SourceWords.check ast map premises a 2 (fun i => inputs ⟨i.val, by omega⟩) certificate.left)
  guard (SourceWords.check ast map premises b 2 (fun i => inputs ⟨2 + i.val, by omega⟩) certificate.right)
  let capacitySize ← SourceSuffix.check ast map premises capacity 5
    (fun i => inputs ⟨8 + i.val, by omega⟩) certificate.capacity
  guard (capacitySize = 5 ∨ capacitySize = 13)
  guard ((List.finRange 4).all fun i => checkTermEq premises
    (inputs ⟨4 + i.val, by omega⟩) (.constant 0) (certificate.zeroTail i))
  let outputSize ← SourceWords.size ast map out
  guard (outputSize = 2 ∨ outputSize = 13)
  let actualOutputSize ← SourceSuffix.check ast map premises out outputSize
    (fun i => .local (output * gpow i.val)) (fun i => certificate.output i.val)
  guard (actualOutputSize = outputSize)
  pure (capacitySize, outputSize)

/-- An exact physical output run with the demanded values satisfies the complete source output relation. -/
theorem output_sound (read : K → Option E) (value : Value) (n : Nat) (cells : Fin 13 → E)
    (width : n = 2 ∨ n = 13) (size : RunSize value n)
    (reads : ∀ i : Fin n, runWord read value i.val = some (cells ⟨i.val, by omega⟩)) :
    Output read value cells := by
  refine ⟨n, width, ?_⟩
  cases value <;> try cases size
  case buffer base =>
    exact ⟨rfl, fun i bound => reads ⟨i.val, bound⟩⟩
  case heapRun base =>
    exact ⟨rfl, fun i bound => reads ⟨i.val, bound⟩⟩

/-- Accepted short-duplex checking reconstructs the original source operands from the actual full permutation. -/
theorem sound (ast : Ast) (map : FrameMap) (premises : List Equation) (a b out capacity : Expr)
    (om : Fin 4 → K) (tail b8 cap output : K) (certificate : Certificate) (capacitySize outputSize : Nat)
    (checked : check ast map premises a b out capacity om tail b8 cap output certificate = some (capacitySize, outputSize))
    (read : K → Option E) (pc fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (next : Regs K)
    (executed : executeWith read ⟨pc, fp⟩ (.keccak om tail b8 cap output false false) = some next) :
    ∃ values, Args ast read env [a, b, out, .call "__kw_cap" [capacity]] values ∧
      KeccakCall read "keccak" values := by
  unfold check at checked
  obtain ⟨leftChecked, tailCheck⟩ := guard_some checked
  obtain ⟨rightChecked, tailCheck⟩ := guard_some tailCheck
  obtain ⟨capSize, capChecked, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨capWidth, tailCheck⟩ := guard_some tailCheck
  obtain ⟨zeroChecked, tailCheck⟩ := guard_some tailCheck
  obtain ⟨n, _, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨outWidth, tailCheck⟩ := guard_some tailCheck
  obtain ⟨actualSize, outChecked, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨sameSize, same⟩ := guard_some tailCheck
  cases same
  subst actualSize
  obtain ⟨inputs, outputs, inputReads, outputReads, relation, _⟩ :=
    KeccakFacts.instruction_sound read ⟨pc, fp⟩ next om tail b8 cap output false false executed
  have inputEval : ∀ i, (inputTerms om tail b8 cap i).eval read fp = some (inputs i) := inputReads
  obtain ⟨leftValue, leftEval, leftWords⟩ := SourceWords.sound ast map premises a 2 _ certificate.left
    leftChecked read fp env represented valid (fun i => inputs ⟨i.val, by omega⟩) (fun i => inputEval ⟨i.val, by omega⟩)
  obtain ⟨rightValue, rightEval, rightWords⟩ := SourceWords.sound ast map premises b 2 _ certificate.right
    rightChecked read fp env represented valid (fun i => inputs ⟨2 + i.val, by omega⟩) (fun i => inputEval ⟨2 + i.val, by omega⟩)
  obtain ⟨capValue, capEval, capShape, capWords, _⟩ := SourceSuffix.sound ast map premises capacity 5 _ _ certificate.capacity
    capChecked read fp env represented valid (fun i => inputs ⟨8 + i.val, by omega⟩) (fun i => inputEval ⟨8 + i.val, by omega⟩)
  have zeroTail : ∀ i : Fin 4, inputs ⟨4 + i.val, by omega⟩ = 0 := by
    intro i
    have accepted := List.all_eq_true.mp zeroChecked i (List.mem_finRange i)
    obtain ⟨x, hx, hz⟩ := checkTermEq_sound premises _ _ (certificate.zeroTail i) read fp valid accepted
    have sameInput : x = inputs ⟨4 + i.val, by omega⟩ := Option.some.inj (hx.symm.trans (inputEval _))
    have zero : x = 0 := Option.some.inj hz.symm
    exact sameInput ▸ zero
  have outputBound : outputSize ≤ 13 := by omega
  obtain ⟨outValue, outEval, outShape, _, outReads⟩ := SourceSuffix.sound ast map premises out outputSize _ _ _ outChecked
    read fp env represented valid (fun i => outputs ⟨i.val, by omega⟩) (fun i => outputReads ⟨i.val, by omega⟩)
  have sourceOutput : Output read outValue outputs := output_sound read outValue outputSize outputs outWidth outShape (by
    simpa only [Nat.sub_self, Nat.zero_add] using outReads)
  have capKeyword : Eval ast read env (.call "__kw_cap" [capacity]) (.keyword "cap" capValue) :=
    by
      have keyName : ("__kw_cap".drop 5).toString = "cap" := by
        rw [String.Slice.toString_eq]
        apply String.toList_injective
        rw [String.toList_copy_drop]
        decide
      simpa only [keyName] using (Eval.keyword (name := "__kw_cap") (by decide) capEval)
  refine ⟨[leftValue, rightValue, outValue, .keyword "cap" capValue],
    .cons leftEval (.cons rightEval (.cons outEval (.cons capKeyword .nil))), ?_⟩
  exact ShortDuplex.sound read leftValue rightValue outValue capValue inputs outputs leftWords rightWords capWords
    (capWidth.elim (fun equal => Or.inl (equal ▸ capShape)) (fun equal => Or.inr (equal ▸ capShape)))
    sourceOutput relation zeroTail

end LeanVmSecurity.Recursion.Translation.Dsl.Duplex

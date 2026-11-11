/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.HashShort
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeAbsorption

/-! Empty finalization binds the entire previous state and every actual Keccak padding cell. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.EmptySponge
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The complete previous state and every visible output have exact physical bindings. -/
structure Certificate where
  /-- All thirteen source state words are independently checked. -/
  state : Fin 13 → EqualityProof
  /-- Every visible result has its original physical address. -/
  output : Nat → EqualityProof

/-- Undo the literal empty-message padding in each actual precompile operand. -/
def stateTerm (inputs : Fin 13 → Term) (i : Fin 13) : Term :=
  .add (inputs i) (.constant (HashWholeSpec.fixed 0 i))

/-- Check exact previous-state operands and the complete visible result. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (state out : Expr)
    (om : Fin 4 → K) (tail b8 cap output : K) (certificate : Certificate) : Option Nat := do
  guard (SourceWords.check ast map premises state 13 (stateTerm (Duplex.inputTerms om tail b8 cap)) certificate.state)
  let outputSize ← SourceWords.size ast map out
  guard (outputSize = 2 ∨ outputSize = 13)
  let actual ← SourceSuffix.check ast map premises out outputSize
    (fun i => .local (output * gpow i.val)) (fun i => certificate.output i.val)
  guard (actual = outputSize)
  pure outputSize

/-- Empty-message padding retains the full original state in all twenty-five lanes. -/
theorem sponge_eq (inputs : Fin 13 → E) :
    sponge [0] (some 0) (cellsToState false (fun i => inputs i + HashWholeSpec.fixed 0 i)) =
      stateToCells false (keccakState (cellsToState false inputs)) := by
  have empty := SpongePrefix.take [0] 0 (cellsToState false (fun i => inputs i + HashWholeSpec.fixed 0 i))
  simp only [Nat.mul_zero, List.take_zero] at empty
  rw [empty]
  have padded := SpongeAbsorption.padded 0 (fun i => Fin.elim0 i)
    (cellsToState false (fun i => inputs i + HashWholeSpec.fixed 0 i))
  simp only [List.ofFn_zero, Fin.val_zero, Nat.mul_zero] at padded
  rw [padded]
  change stateToCells false (keccakState (fun i =>
    cellsToState false (fun j => inputs j + HashWholeSpec.fixed 0 j) i ^^^
      cellsToState false (HashWholeSpec.fixed 0) i)) = _
  rw [← SpongeAbsorption.cellsToState_add]
  have same : (fun i => (inputs i + HashWholeSpec.fixed 0 i) + HashWholeSpec.fixed 0 i) = inputs := by
    funext i
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [same]

/-- Accepted empty finalization reconstructs the original source intrinsic on the identical memory image. -/
theorem sound (ast : Ast) (map : FrameMap) (premises : List Equation) (state out : Expr)
    (om : Fin 4 → K) (tail b8 cap output : K) (certificate : Certificate) (outputSize : Nat)
    (checked : check ast map premises state out om tail b8 cap output certificate = some outputSize)
    (read : K → Option E) (pc fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (next : Regs K)
    (executed : executeWith read ⟨pc, fp⟩ (.keccak om tail b8 cap output false false) = some next) :
    ∃ values, Args ast read env [.listLit [.lit 0], out, .call "__kw_state" [state], .call "__kw_len" [.lit 0]] values ∧
      KeccakCall read "keccak_cells" values := by
  unfold check at checked
  obtain ⟨stateChecked, tailCheck⟩ := guard_some checked
  obtain ⟨n, _, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨outWidth, tailCheck⟩ := guard_some tailCheck
  obtain ⟨actual, outChecked, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨sameSize, same⟩ := guard_some tailCheck
  cases same
  subst actual
  obtain ⟨inputs, outputs, inputReads, outputReads, relation, _⟩ :=
    KeccakFacts.instruction_sound read ⟨pc, fp⟩ next om tail b8 cap output false false executed
  let previous := fun i => inputs i + HashWholeSpec.fixed 0 i
  have previousRead : ∀ i, (stateTerm (Duplex.inputTerms om tail b8 cap) i).eval read fp = some (previous i) := by
    intro i
    have inputEval : (Duplex.inputTerms om tail b8 cap i).eval read fp = some (inputs i) := inputReads i
    change ((Duplex.inputTerms om tail b8 cap i).eval read fp >>= fun x => some (x + HashWholeSpec.fixed 0 i)) = _
    rw [inputEval]
    rfl
  obtain ⟨stateValue, stateEval, stateWords⟩ := SourceWords.sound ast map premises state 13 _ certificate.state stateChecked
    read fp env represented valid previous previousRead
  obtain ⟨outValue, outEval, outShape, _, outReads⟩ := SourceSuffix.sound ast map premises out outputSize _ _ _ outChecked
    read fp env represented valid (fun i => outputs ⟨i.val, by omega⟩) (fun i => outputReads ⟨i.val, by omega⟩)
  have sourceOutput : Output read outValue outputs := Duplex.output_sound read outValue outputSize outputs outWidth outShape (by
    simpa only [Nat.sub_self, Nat.zero_add] using outReads)
  have previousCanonical : ∀ x ∈ List.ofFn previous, IsCanonical128 x := by
    intro x member
    obtain ⟨i, bound, same⟩ := List.mem_iff_getElem.mp member
    rw [List.getElem_ofFn] at same
    subst x
    change (inputs ⟨i, by simpa only [List.length_ofFn] using bound⟩ + HashWholeSpec.fixed 0 _).limb 2 = 0
    rw [limb_add, relation.1]
    simp only [HashWholeSpec.fixed, limb_ofK, Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte, add_zero]
  have zeroEval : Eval ast read env (.lit 0) (.scalar 0) := by
    have zeroLiteral : literal 0 = (0 : E) := by decide
    simpa only [zeroLiteral] using (Eval.lit (ast := ast) (read := read) (env := env) (n := 0) (by decide))
  have stateKeyword : Eval ast read env (.call "__kw_state" [state]) (.keyword "state" stateValue) := by
    have keyName : ("__kw_state".drop 5).toString = "state" := by
      rw [String.Slice.toString_eq]
      apply String.ext
      rw [String.toList_copy_drop]
      rfl
    simpa only [keyName] using (Eval.keyword (name := "__kw_state") (by decide) stateEval)
  have lengthKeyword : Eval ast read env (.call "__kw_len" [.lit 0]) (.keyword "len" (.scalar 0)) := by
    have keyName : ("__kw_len".drop 5).toString = "len" := by
      rw [String.Slice.toString_eq]
      apply String.ext
      rw [String.toList_copy_drop]
      rfl
    simpa only [keyName] using (Eval.keyword (name := "__kw_len") (by decide) zeroEval)
  have messageEval : Eval ast read env (.listLit [.lit 0]) (.array [0]) := .list (.cons zeroEval .nil)
  refine ⟨[.array [0], outValue, .keyword "state" stateValue, .keyword "len" (.scalar 0)],
    .cons messageEval (.cons outEval (.cons stateKeyword (.cons lengthKeyword .nil))), ?_⟩
  simp only [KeccakCall, ↓reduceIte]
  refine ⟨.array [0], outValue, [.keyword "state" stateValue, .keyword "len" (.scalar 0)], [0],
    some (.scalar 0), some stateValue, none, rfl, rfl, by decide, ?_, rfl, rfl, rfl,
    cellsToState false previous, ?_, 0, ?_, ?_⟩
  · intro x member
    have same := List.mem_singleton.mp member
    subst x
    decide
  · refine ⟨List.ofFn previous, stateWords, by simp only [List.length_ofFn], previousCanonical, ?_⟩
    congr 1
    funext i
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
  · rfl
  · rw [sponge_eq, ← funext relation.2]
    exact sourceOutput

end LeanVmSecurity.Recursion.Translation.Dsl.EmptySponge

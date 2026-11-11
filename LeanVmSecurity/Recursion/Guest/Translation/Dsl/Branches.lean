/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Chunk

/-! Runtime equality tests bind the source operands to the actual XOR condition and same-frame VM successors. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A runtime comparison checks the complete XOR or one of the compiler's literal-zero specializations. -/
inductive ComparisonEvidence where
  /-- Both operands contribute to the actual field XOR. -/
  | xor (proof : EqualityProof)
  /-- The right source operand is exactly zero and the left operand is the jump condition. -/
  | rightZero (proof : EqualityProof)
  /-- The left source operand is exactly zero and the right operand is the jump condition. -/
  | leftZero (proof : EqualityProof)

/-- Check the VM comparison condition without silently assuming its source operands are base-field values. -/
def checkComparison (premises : List Equation) (condition left right : Term) : ComparisonEvidence → Bool
  | .xor proof => checkTermEq premises condition (.add left right) proof
  | .rightZero proof => decide (right = .constant 0) && checkTermEq premises condition left proof
  | .leftZero proof => decide (left = .constant 0) && checkTermEq premises condition right proof

/-- Accepted comparisons expose both defined source values and their exact field XOR in the actual jump cell. -/
theorem checkComparison_sound (premises : List Equation) (condition left right : Term) (evidence : ComparisonEvidence)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (checked : checkComparison premises condition left right evidence = true) :
    ∃ x y, left.eval read fp = some x ∧ right.eval read fp = some y ∧ condition.eval read fp = some (x + y) := by
  cases evidence with
  | xor proof =>
    obtain ⟨value, hv, sum⟩ := checkTermEq_sound premises condition (.add left right) proof read fp valid checked
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp sum
    obtain ⟨y, hy, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    exact ⟨x, y, hx, hy, hv⟩
  | rightZero proof =>
    simp only [checkComparison, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨value, hc, hl⟩ := checkTermEq_sound premises condition left proof read fp valid checked.2
    refine ⟨value, 0, hl, checked.1 ▸ rfl, ?_⟩
    simpa only [add_zero] using hc
  | leftZero proof =>
    simp only [checkComparison, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨value, hc, hr⟩ := checkTermEq_sound premises condition right proof read fp valid checked.2
    refine ⟨0, value, checked.1 ▸ rfl, hr, ?_⟩
    simpa only [zero_add] using hc

/-- A branch setup certificate fixes its complete prefix, actual test operands and nonzero destination. -/
structure BranchCertificate where
  /-- Nonjump instructions establishing the test and hoisted join facts. -/
  code : List Instr
  /-- Jump condition operand offset. -/
  condition : Nat
  /-- Jump destination operand offset. -/
  destination : Nat
  /-- Jump frame operand offset. -/
  frame : Nat
  /-- Exact destination instruction for the unequal branch. -/
  target : Nat
  /-- Defined correspondence between source equality and the actual VM condition. -/
  comparison : ComparisonEvidence
  /-- Defined equality of the actual destination and target address. -/
  destinationProof : EqualityProof
  /-- Defined equality of the actual frame operand and current frame pointer. -/
  frameProof : EqualityProof

/-- Runtime branch facts include the reads and membership checks of the jump itself, even for a zero condition. -/
def BranchCertificate.facts (certificate : BranchCertificate) (start : Nat)
    (premises : List Equation) (bases : List Term) : List Equation × List Term :=
  let beforeJump := extendFacts start certificate.code premises bases
  let jump := Instr.jump (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)
  (beforeJump.1 ++ instructionReadEquations jump, beforeJump.2 ++ instructionBaseFacts jump)

/-- Check exact source operands, runtime comparison regime and both actual same-frame VM successors. -/
def checkBranch (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (bases : List Term) (a b : Expr) (certificate : BranchCertificate) : Option (Term × Term) := do
  guard (map.integer ast a = none ∨ map.integer ast b = none)
  let .scalar left ← map.encode ast a | none
  let .scalar right ← map.encode ast b | none
  guard (checkInterval (Range.program raw) start certificate.code)
  guard (checkCallJump raw (start + certificate.code.length) certificate.condition certificate.destination certificate.frame)
  let facts := certificate.facts start premises bases
  guard (checkComparison facts.1 (.local (gpow certificate.condition)) left right certificate.comparison)
  guard (checkTermEq facts.1 (.local (gpow certificate.destination))
    (.constant (ofK (gpow certificate.target))) certificate.destinationProof)
  guard (checkTermEq facts.1 (.local (gpow certificate.frame)) (.frame 1) certificate.frameProof)
  pure (left, right)

/-- An accepted runtime branch executes the chosen source comparison and exports the actual shorter VM continuation. -/
theorem checkBranch_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (bases : List Term) (a b : Expr) (certificate : BranchCertificate) (left right : Term)
    (checked : checkBranch ast raw start map premises bases a b certificate = some (left, right))
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K) (env : Env)
    (represents : map.Represents env image.read fp)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    (∀ eq ∈ (certificate.facts start premises bases).1, eq.Holds image.read fp) ∧
    (∀ term ∈ (certificate.facts start premises bases).2, BaseFact image.read fp term) ∧
    ∃ x y remaining, (integer ast env a = none ∨ integer ast env b = none) ∧
      Eval ast image.read env a (.scalar x) ∧ Eval ast image.read env b (.scalar y) ∧
      (Term.local (gpow certificate.condition)).eval image.read fp = some (x + y) ∧
      steps = certificate.code.length + 1 + remaining ∧
      run (Range.program raw) image remaining
        ⟨gpow (if x = y then start + certificate.code.length + 1 else certificate.target), fp⟩ =
          some (Regs.final (Range.program raw)) := by
  obtain ⟨runtime, rest⟩ := guard_some checked
  obtain ⟨leftValue, hl, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases leftValue <;> try cases rest
  rename_i leftTerm
  obtain ⟨rightValue, hr, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rightValue <;> try cases rest
  rename_i rightTerm
  obtain ⟨interval, rest⟩ := guard_some rest
  obtain ⟨jumpChecked, rest⟩ := guard_some rest
  obtain ⟨comparisonChecked, rest⟩ := guard_some rest
  obtain ⟨destinationChecked, rest⟩ := guard_some rest
  obtain ⟨frameChecked, same⟩ := guard_some rest
  cases same
  have prefixValid := extendFacts_sound raw image start steps fp certificate.code premises bases valid baseValid interval execution
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start certificate.code interval
  obtain ⟨restSteps, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image certificate.code start steps fp before fetched execution
  have selected := checkCallJump_sound raw _ _ _ _ jumpChecked
  have fetch := Range.fetch_raw raw (start + certificate.code.length) _ (by change _ < 2 ^ 19 - 1 at before; omega) selected
  have notFinal := beforeSentinel (Range.program raw) (start + certificate.code.length) fp before
  cases restSteps with
  | zero => exact False.elim (notFinal (Option.some.inj suffix))
  | succ remaining =>
    rw [run_succ_of_ne notFinal] at suffix
    obtain ⟨next, head, tail⟩ := Option.bind_eq_some_iff.mp suffix
    have executed := execute_of_step fetch head
    have reads := instructionReadEquations_sound image.read ⟨gpow (start + certificate.code.length), fp⟩ next
      (.jump (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)) executed
    have baseReads := instructionBaseFacts_sound image.read ⟨gpow (start + certificate.code.length), fp⟩ next
      (.jump (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)) executed
    have established : (∀ eq ∈ (certificate.facts start premises bases).1, eq.Holds image.read fp) ∧
        (∀ term ∈ (certificate.facts start premises bases).2, BaseFact image.read fp term) := by
      constructor
      · intro eq member
        rcases List.mem_append.mp member with old | readFact
        · exact prefixValid.1 eq old
        · exact reads eq readFact
      · intro term member
        rcases List.mem_append.mp member with old | readFact
        · exact prefixValid.2 term old
        · exact baseReads term readFact
    refine ⟨established.1, established.2, ?_⟩
    obtain ⟨x, y, hx, hy, hc⟩ := checkComparison_sound _ _ _ _ certificate.comparison image.read fp established.1 comparisonChecked
    obtain ⟨destination, hd, hTarget⟩ := checkTermEq_sound _ _ _ certificate.destinationProof image.read fp established.1 destinationChecked
    cases hTarget
    obtain ⟨frame, hf, hFrame⟩ := checkTermEq_sound _ _ _ certificate.frameProof image.read fp established.1 frameChecked
    have sameFrame : frame = ofK fp := by simpa only [Term.eval, mul_one] using Option.some.inj hFrame.symm
    subst frame
    have sourceLeft := map.encode_sound ast env image.read fp represents a _ _ hl (congrArg (Option.map Value.scalar) hx)
    have sourceRight := map.encode_sound ast env image.read fp represents b _ _ hr (congrArg (Option.map Value.scalar) hy)
    have runtimeSource : integer ast env a = none ∨ integer ast env b = none := by
      simpa only [map.integer_sound ast a env image.read fp represents, map.integer_sound ast b env image.read fp represents] using runtime
    have successor := executeJump_compare image.read ⟨gpow (start + certificate.code.length), fp⟩ next _ _ _ _ x y
      hc hd hf executed
    have registers : next = ⟨gpow (if x = y then start + certificate.code.length + 1 else certificate.target), fp⟩ := by
      rw [successor]
      by_cases same : x = y
      · simp only [same, ↓reduceIte, Regs.next, gpow_succ]
      · simp only [same, ↓reduceIte]
    rw [registers] at tail
    exact ⟨x, y, remaining, runtimeSource, sourceLeft, sourceRight, hc, by omega, tail⟩

end LeanVmSecurity.Recursion.Translation.Dsl

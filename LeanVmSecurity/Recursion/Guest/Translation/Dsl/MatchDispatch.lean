/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractCalls
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.TargetBindings
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ResultFacts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RangeArgument
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ExponentBound

/-! Finite dispatch checks each original arm against initialized table cells and complete callee contracts. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.MatchDispatch
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Each dispatch arm checks its actual global target, full call and exact result bindings. -/
structure ArmEvidence where
  /-- The literal target comes from the original global initialization. -/
  table : EqualityProof
  /-- The selected ordinary call retains every source parameter and saved register. -/
  call : ContractCalls.Certificate
  /-- Every named or physical result target is checked in the original source order. -/
  bindings : List TargetBindings.Evidence

/-- A finite dispatch certificate retains the source selector, global table and common result environment. -/
structure Certificate where
  /-- The source selector is evaluated independently of the dispatch operand. -/
  argument : ArgumentEvidence
  /-- The symbolic selector has its original field value. -/
  value : Term
  /-- Actual demanded ranges or checked bit products bound the selector by the original arm count. -/
  range : ExponentBound.Evidence
  /-- The first table cell's absolute offset in the initial frame. -/
  tableOffset : Nat
  /-- The actual call-destination operand. -/
  destination : Nat
  /-- The destination is read from the table indexed by the source selector. -/
  dispatch : EqualityProof
  /-- Every original source arm has independently checked call evidence. -/
  arms : List ArmEvidence
  /-- The actual unavoidable return-copy prefix establishes each source destination. -/
  copies : List Instr
  /-- Every arm returns through the identical visible ABI terms. -/
  terms : List ValueTerm
  /-- Every arm establishes this exact successor environment. -/
  next : FrameMap

/-- Only the selected table value is appended to one arm's local call premises. -/
def destinationEquation (destination entry : Nat) : Equation :=
  ⟨.local (gpow destination), .constant (ofK (gpow entry))⟩

/-- Every arm checks the original call and the identical common ABI and successor map. -/
def checkArm (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (globals : List Equation)
    (contracts : Array ContractCalls.Contract)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (selected : List Expr) (certificate : Certificate) (index : Nat) (expression : Expr)
    (evidence : ArmEvidence) : Option Unit := do
  let .call name args := expression | none
  let home ← contracts[evidence.call.index]?
  guard (checkTermEq globals (.local (gpow (certificate.tableOffset + index)))
    (.constant (ofK (gpow home.home.entry))) evidence.table)
  guard (evidence.call.code = [] ∧ evidence.call.destination = certificate.destination)
  let localPremises := premises ++ [destinationEquation certificate.destination home.home.entry]
  let contract ← ContractCalls.check ast raw contracts start map localPremises bases name args evidence.call
  let terms := ContractCalls.results (.local (gpow evidence.call.frame)) (2 + contract.home.argumentCells) contract.home.source.returns
  guard (terms = certificate.terms)
  let facts := evidence.call.established contract start localPremises bases
  let equations := (extendFacts (start + 1) certificate.copies facts.1 facts.2).1 ++ resultFacts terms
  let next ← TargetBindings.check ast equations map selected terms evidence.bindings
  guard (next = certificate.next)
  pure ()

/-- Every source arm must be checked, including arms not selected by the actual execution. -/
def checkArms (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (selected : List Expr) (certificate : Certificate) (first : Nat)
    (expressions : List Expr) (evidences : List ArmEvidence) : Bool :=
  let globals := GlobalInitialization.equations raw
  let rec visit : Nat → List Expr → List ArmEvidence → Bool
    | _, [], [] => true
    | index, expression :: expressions, evidence :: evidences =>
      (checkArm ast raw globals contracts start map premises bases selected certificate index expression evidence).isSome &&
        visit (index + 1) expressions evidences
    | _, _, _ => false
  visit first expressions evidences

/-- The selector, exact table access and complete finite arm list are all independently checked. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (statement : Stmt) (certificate : Certificate) : Bool :=
  match statement with
  | .match_ _ targets expression arms =>
    checkInterval (Range.program raw) (start + 1) certificate.copies &&
    decide (certificate.argument.check ast map premises expression = some (.scalar certificate.value)) &&
    ExponentBound.check premises certificate.value arms.length certificate.range &&
    checkTermEq premises (.local (gpow certificate.destination))
      (.load certificate.value (gpow certificate.tableOffset)) certificate.dispatch &&
    checkArms ast raw contracts start map premises bases targets certificate 0 arms certificate.arms
  | _ => false

/-- Complete finite checking supplies the independently accepted evidence for every existing source arm. -/
theorem checkArms_selected (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract) (start : Nat) (map : FrameMap)
    (premises : List Equation) (bases : List Term) (selected : List Expr) (certificate : Certificate)
    (first : Nat) (expressions : List Expr) (evidences : List ArmEvidence)
    (accepted : checkArms ast raw contracts start map premises bases selected certificate first expressions evidences = true)
    (index : Nat) (expression : Expr) (found : expressions[index]? = some expression) :
    ∃ evidence, checkArm ast raw (GlobalInitialization.equations raw) contracts start map premises bases selected certificate (first + index)
      expression evidence = some () := by
  induction expressions generalizing first evidences index with
  | nil => simp only [List.getElem?_nil] at found; contradiction
  | cons head tail ih =>
    cases evidences with
    | nil => cases accepted
    | cons evidence evidences =>
      simp only [checkArms, checkArms.visit, Bool.and_eq_true] at accepted
      cases index with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found
        subst head
        obtain ⟨token, checked⟩ := Option.isSome_iff_exists.mp accepted.1
        cases token
        exact ⟨evidence, by simpa only [Nat.add_zero] using checked⟩
      | succ index =>
        have rest := ih (first + 1) evidences accepted.2 index found
        simpa only [Nat.add_assoc, Nat.add_comm 1 index] using rest

/-- A selected arm uses the actual initialized table cell and returns through its exact common result environment. -/
theorem checkArm_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract)
    (contractsSound : ∀ contract ∈ contracts.toList, ContractCalls.Correct ast raw contract)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (selected : List Expr) (certificate : Certificate) (index : Nat) (expression : Expr)
    (evidence : ArmEvidence)
    (accepted : checkArm ast raw (GlobalInitialization.equations raw) contracts start map premises bases selected certificate index expression evidence = some ())
    (copiesChecked : checkInterval (Range.program raw) (start + 1) certificate.copies = true)
    (dispatchChecked : checkTermEq premises (.local (gpow certificate.destination))
      (.load certificate.value (gpow certificate.tableOffset)) certificate.dispatch = true)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (initialized : GlobalInitialization.Facts raw image.read) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (selector : certificate.value.eval image.read fp = some (ofK (gpow index)))
    (steps : Nat)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ values final remaining, Arm ast image.read env expression values ∧
      Targets ast image.read env selected values final ∧ certificate.next.Represents final image.read fp ∧
      valueTuple image.read fp certificate.terms = some values ∧ remaining < steps ∧
      (∀ equation ∈ (prefixFacts (start + 1) certificate.copies).1, equation.Holds image.read fp) ∧
      run (Range.program raw) image remaining ⟨gpow (start + 1 + certificate.copies.length), fp⟩ = some (Regs.final (Range.program raw)) := by
  cases expression <;> try cases accepted
  rename_i name args
  obtain ⟨home, homeFound, tail⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨tableChecked, tail⟩ := guard_some tail
  obtain ⟨⟨empty, destinationSame⟩, tail⟩ := guard_some tail
  obtain ⟨contract, callChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨termsSame, tail⟩ := guard_some tail
  obtain ⟨next, resultsChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨nextSame, _⟩ := guard_some tail
  have tableRead := GlobalInitialization.checkCell_sound raw (certificate.tableOffset + index)
    (ofK (gpow home.home.entry)) evidence.table tableChecked image.read initialized
  have selectedCell : (Term.load certificate.value (gpow certificate.tableOffset)).eval image.read fp =
      some (ofK (gpow home.home.entry)) := by
    have address : gpow index * gpow certificate.tableOffset = gpow (certificate.tableOffset + index) := by
      change g ^ index * g ^ certificate.tableOffset = g ^ (certificate.tableOffset + index)
      rw [Nat.add_comm certificate.tableOffset index, pow_add]
    rw [Compiler.load_resolveFrame, Compiler.resolveFrame_of image.read fp certificate.value
      (ofK (gpow index)) selector ((isInK_iff _).mpr ⟨_, rfl⟩)]
    change image.read ((ofK (gpow index)).limb 0 * gpow certificate.tableOffset) = _
    have low : (ofK (gpow index)).limb 0 = gpow index := rfl
    rw [low, address]
    exact tableRead
  obtain ⟨word, destinationRead, tableValue⟩ := checkTermEq_sound premises _ _ certificate.dispatch
    image.read fp valid dispatchChecked
  have sameWord : word = ofK (gpow home.home.entry) := Option.some.inj (tableValue.symm.trans selectedCell)
  have localValid : ∀ eq ∈ premises ++ [destinationEquation certificate.destination home.home.entry],
      eq.Holds image.read fp := by
    intro equation member
    rcases List.mem_append.mp member with old | current
    · exact valid equation old
    · have same : equation = destinationEquation certificate.destination home.home.entry := List.mem_singleton.mp current
      subst equation
      exact ⟨word, destinationRead, congrArg some sameWord.symm⟩
  obtain ⟨values, remaining, invocation, tuple, equations, memberships, decrease, suffix⟩ :=
    ContractCalls.check_sound ast raw contracts contractsSound start map _ bases name args evidence.call contract callChecked
      image memoryBound initialized fp env represented localValid baseValid steps execution
  have suffixAt : run (Range.program raw) image remaining ⟨gpow (start + 1), fp⟩ =
      some (Regs.final (Range.program raw)) := by
    simpa only [empty, List.length_nil, Nat.add_zero] using suffix
  let callFacts := evidence.call.established contract start (premises ++ [destinationEquation certificate.destination home.home.entry]) bases
  have copiedFacts := extendFacts_sound raw image (start + 1) remaining fp certificate.copies callFacts.1 callFacts.2
    equations memberships copiesChecked suffixAt
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) (start + 1) certificate.copies copiesChecked
  obtain ⟨afterCopies, copyCount, _, continuation⟩ := linearPrefix_split (Range.program raw) image certificate.copies
    (start + 1) remaining fp before fetched suffixAt
  have combined : ∀ eq ∈ (extendFacts (start + 1) certificate.copies callFacts.1 callFacts.2).1 ++ resultFacts
      (ContractCalls.results (.local (gpow evidence.call.frame)) (2 + contract.home.argumentCells) contract.home.source.returns),
      eq.Holds image.read fp := by
    intro eq member
    rcases List.mem_append.mp member with old | result
    · exact copiedFacts.1 eq old
    · exact resultFacts_sound image.read fp _ values tuple eq result
  obtain ⟨final, bindings, nextRepresents⟩ := TargetBindings.check_sound ast _ image.read fp combined selected _
    evidence.bindings map next env represented values tuple resultsChecked
  exact ⟨values, final, afterCopies, .call invocation, bindings, nextSame ▸ nextRepresents,
    termsSame ▸ tuple, by omega,
    (prefixFacts_sound (Range.program raw) image certificate.copies (start + 1) remaining fp before fetched suffixAt).1, continuation⟩

/-- Accepted finite dispatch reconstructs the original selected arm and every named target in the same VM image. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (contracts : Array ContractCalls.Contract)
    (contractsSound : ∀ contract ∈ contracts.toList, ContractCalls.Correct ast raw contract)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (statement : Stmt) (certificate : Certificate)
    (accepted : check ast raw contracts start map premises bases statement certificate = true)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (initialized : GlobalInitialization.Facts raw image.read) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (steps : Nat)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ final remaining, Statement ast image.read env statement (.next final) ∧
      certificate.next.Represents final image.read fp ∧ remaining < steps ∧
      (∀ eq ∈ (premises ++ (prefixFacts (start + 1) certificate.copies).1) ++ resultFacts certificate.terms, eq.Holds image.read fp) ∧
      run (Range.program raw) image remaining ⟨gpow (start + 1 + certificate.copies.length), fp⟩ = some (Regs.final (Range.program raw)) := by
  cases statement <;> try cases accepted
  rename_i line targets expression arms
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  rcases accepted with ⟨⟨⟨⟨copiesChecked, argumentChecked⟩, rangeChecked⟩, dispatchChecked⟩, armsChecked⟩
  obtain ⟨index, inside, selectorRead⟩ :=
    ExponentBound.check_sound premises certificate.value arms.length certificate.range rangeChecked image memoryBound fp valid
  let arm := arms[index]
  have found : arms[index]? = some arm := List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
  obtain ⟨evidence, armChecked⟩ := checkArms_selected ast raw contracts start map premises bases targets certificate
    0 arms certificate.arms armsChecked index arm found
  obtain ⟨values, final, remaining, sourceArm, bindings, nextRepresents, tuple, decrease, copied, suffix⟩ :=
    checkArm_sound ast raw contracts contractsSound start map premises bases targets certificate index arm evidence
      (by simpa only [Nat.zero_add] using armChecked) copiesChecked dispatchChecked image memoryBound initialized fp env
      represented valid baseValid selectorRead steps execution
  have sourceSelector := certificate.argument.check_sound ast map premises expression (.scalar certificate.value)
    argumentChecked image.read fp env represented valid (.scalar (ofK (gpow index)))
    (congrArg (Option.map Value.scalar) selectorRead)
  refine ⟨final, remaining, .match_ sourceSelector found sourceArm
    bindings, nextRepresents, decrease, ?_, suffix⟩
  intro eq member
  rcases List.mem_append.mp member with old | result
  · rcases List.mem_append.mp old with inherited | copiedCell
    · exact valid eq inherited
    · exact copied eq copiedCell
  · exact resultFacts_sound image.read fp certificate.terms values tuple eq result

end LeanVmSecurity.Recursion.Translation.Dsl.MatchDispatch

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MatchDispatch
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Jumps

/-! Inline dispatch preserves the caller frame and checks each finite table target against initialization. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.InlineDispatch
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- An inline switch retains its source selector and exact initialized same-frame targets. -/
structure Certificate where
  /-- The original source selector expression has independently checked evaluation. -/
  argument : ArgumentEvidence
  /-- The original symbolic selector is a bounded generator power. -/
  value : Term
  /-- Its checked finite exponent selects an existing original arm. -/
  range : ExponentBound.Evidence
  /-- The initialized dispatch table begins at this exact absolute frame-one offset. -/
  tableOffset : Nat
  /-- The actual jump condition cell contains one. -/
  condition : Nat
  /-- The actual jump destination is the selected table cell. -/
  destination : Nat
  /-- The actual jump frame remains the caller's physical frame. -/
  frame : Nat
  /-- Every indexed table cell fixes its exact same-frame target. -/
  target : Nat → Nat
  /-- Every target is proved against original initialization. -/
  table : Nat → EqualityProof
  /-- The exact condition is independently proved one. -/
  conditionProof : EqualityProof
  /-- The selected destination retains its actual table lookup. -/
  dispatch : EqualityProof
  /-- The exact frame cell is independently proved unchanged. -/
  frameProof : EqualityProof

/-- An inline arm reaches its common successor by exact fallthrough or an explicit same-frame jump. -/
inductive Edge where
  /-- A complete checked nonjump prefix ends exactly at the common successor. -/
  | fallthrough (code : List Instr)
  /-- An explicit edge retains all original jump operands and derivations. -/
  | jump (certificate : JoinCertificate)

/-- Every edge exposes exactly the nonjump instructions that copy its results. -/
def Edge.code : Edge → List Instr
  | .fallthrough code => code
  | .jump certificate => certificate.code

/-- Check either exact physical fallthrough or the original independently checked jump. -/
def Edge.check (raw : Array Translation.Pinned.RawInstruction) (start target : Nat)
    (premises : List Equation) (bases : List Term) : Edge → Bool
  | .fallthrough code => checkInterval (Range.program raw) start code && decide (start + code.length = target)
  | .jump certificate => checkJoin raw start target premises bases certificate

/-- Every accepted inline edge checks its entire original nonjump prefix. -/
theorem Edge.interval (raw : Array Translation.Pinned.RawInstruction) (start target : Nat)
    (premises : List Equation) (bases : List Term) (edge : Edge)
    (checked : edge.check raw start target premises bases = true) :
    checkInterval (Range.program raw) start edge.code = true := by
  cases edge with
  | fallthrough code =>
    simp only [Edge.check, Bool.and_eq_true] at checked
    exact checked.1
  | jump certificate =>
    simp only [Edge.check, checkJoin, Bool.and_eq_true] at checked
    exact checked.1.1.1.1

/-- Accepted inline edges resume the exact successor in the identical frame after no more than the original run. -/
theorem Edge.sound (raw : Array Translation.Pinned.RawInstruction) (start target : Nat)
    (premises : List Equation) (bases : List Term) (edge : Edge)
    (checked : edge.check raw start target premises bases = true)
    {κ : Nat} (image : MemImage κ) (fp : K) (steps : Nat)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ remaining, remaining ≤ steps ∧
      run (Range.program raw) image remaining ⟨gpow target, fp⟩ = some (Regs.final (Range.program raw)) := by
  cases edge with
  | jump certificate =>
    obtain ⟨remaining, count, suffix⟩ := checkJoin_sound raw start target premises bases certificate checked
      image fp steps valid baseValid execution
    exact ⟨remaining, by omega, suffix⟩
  | fallthrough code =>
    simp only [Edge.check, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨interval, targetSame⟩ := checked
    obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start code interval
    obtain ⟨remaining, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image code start steps fp before fetched execution
    exact ⟨remaining, by omega, targetSame ▸ suffix⟩

/-- One inline arm retains its original parameters, physical join edge and result-copy derivations. -/
structure ArmEvidence where
  /-- Exact inline parameter values preserve all enclosing buffer aliases. -/
  parameters : List InlineParameterEvidence
  /-- Every original arm reaches the same exact same-frame successor. -/
  join : Edge
  /-- Every returned value agrees with its common named destination. -/
  results : List ValueEvidence

/-- One shared initializer array checks every exact table endpoint with the original equality checker. -/
def checkTables (raw : Array Translation.Pinned.RawInstruction) (count : Nat) (certificate : Certificate) : Bool :=
  let globals := (GlobalInitialization.equations raw).toArray
  (List.range count).all fun i =>
    match (certificate.table i).checkArray globals with
    | some equation => decide (equation.left = .local (gpow (certificate.tableOffset + i)) ∧
        equation.right = .constant (ofK (gpow (certificate.target i))))
    | none => false

/-- Shared array checking retains each original initialized-cell check at exactly the same endpoints. -/
theorem checkTables_eq (raw : Array Translation.Pinned.RawInstruction) (count : Nat) (certificate : Certificate) :
    checkTables raw count certificate = (List.range count).all (fun i =>
      GlobalInitialization.checkCell raw (certificate.tableOffset + i)
        (ofK (gpow (certificate.target i))) (certificate.table i)) := by
  rfl

/-- Every original source arm needs an exact initialized target and complete jump evidence. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (expression : Expr) (count : Nat) (certificate : Certificate) : Bool :=
  checkCallJump raw start certificate.condition certificate.destination certificate.frame &&
    decide (start < 2 ^ 19 - 1) &&
    decide (certificate.argument.check ast map premises expression = some (.scalar certificate.value)) &&
    ExponentBound.check premises certificate.value count certificate.range &&
    checkTermEq premises (.local (gpow certificate.condition)) (.constant 1) certificate.conditionProof &&
    checkTermEq premises (.local (gpow certificate.destination))
      (.load certificate.value (gpow certificate.tableOffset)) certificate.dispatch &&
    checkTermEq premises (.local (gpow certificate.frame)) (.frame 1) certificate.frameProof &&
    checkTables raw count certificate

/-- Accepted inline dispatch selects an existing original arm and continues at its exact initialized target in the same frame. -/
theorem sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (expression : Expr) (count : Nat) (certificate : Certificate)
    (checked : check ast raw start map premises expression count certificate = true)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (initialized : GlobalInitialization.Facts raw image.read) (steps : Nat) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp) (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ i remaining, i < count ∧ Eval ast image.read env expression (.scalar (ofK (gpow i))) ∧
      steps = 1 + remaining ∧ run (Range.program raw) image remaining ⟨gpow (certificate.target i), fp⟩ =
        some (Regs.final (Range.program raw)) := by
  simp only [check, checkTables_eq, Bool.and_eq_true, decide_eq_true_eq] at checked
  rcases checked with ⟨⟨⟨⟨⟨⟨⟨jumpChecked, before⟩, argument⟩, range⟩, condition⟩, dispatch⟩, frame⟩, tables⟩
  obtain ⟨i, inside, selector⟩ := ExponentBound.check_sound premises certificate.value count certificate.range
    range image memoryBound fp valid
  have selected := GlobalInitialization.checkCell_sound raw (certificate.tableOffset + i)
    (ofK (gpow (certificate.target i))) (certificate.table i)
    (List.all_eq_true.mp tables i (List.mem_range.mpr inside)) image.read initialized
  have tableRead : (Term.load certificate.value (gpow certificate.tableOffset)).eval image.read fp =
      some (ofK (gpow (certificate.target i))) := by
    rw [Compiler.load_resolveFrame, Compiler.resolveFrame_of image.read fp certificate.value
      (ofK (gpow i)) selector ((isInK_iff _).mpr ⟨_, rfl⟩)]
    change image.read (gpow i * gpow certificate.tableOffset) = _
    rw [show gpow i * gpow certificate.tableOffset = gpow (certificate.tableOffset + i) by
      change g ^ i * g ^ certificate.tableOffset = g ^ (certificate.tableOffset + i)
      rw [Nat.add_comm certificate.tableOffset i, pow_add]]
    exact selected
  obtain ⟨c, conditionRead, one⟩ := checkTermEq_sound premises _ _ certificate.conditionProof image.read fp valid condition
  cases one
  obtain ⟨d, destinationRead, lookup⟩ := checkTermEq_sound premises _ _ certificate.dispatch image.read fp valid dispatch
  have sameDestination : d = ofK (gpow (certificate.target i)) := Option.some.inj (lookup.symm.trans tableRead)
  subst d
  obtain ⟨f, frameRead, sameFrame⟩ := checkTermEq_sound premises _ _ certificate.frameProof image.read fp valid frame
  have actualFrame : f = ofK fp := by simpa only [Term.eval, mul_one] using Option.some.inj sameFrame.symm
  subst f
  have fetched := Range.fetch_raw raw start _ (by omega) (checkCallJump_sound raw _ _ _ _ jumpChecked)
  obtain ⟨remaining, decrease, continuation⟩ := jump_split (Range.program raw) image (gpow start) fp steps
    (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)
    (gpow (certificate.target i)) fp (beforeSentinel (Range.program raw) start fp before)
    fetched conditionRead destinationRead frameRead execution
  exact ⟨i, remaining, inside, certificate.argument.check_sound ast map premises expression (.scalar certificate.value)
    argument image.read fp env represented valid _ (congrArg (Option.map Value.scalar) selector), by omega, continuation⟩

/-- Named inline-dispatch targets retain their exact original source names. -/
def names : List Expr → Option (List String)
  | [] => some []
  | .var name :: rest => return name :: (← names rest)
  | _ => none

/-- Checked named bindings supply the original match target relation in the same order. -/
theorem targets_sound (ast : Ast) (read : K → Option E) (targets : List Expr) (selected : List String)
    (decoded : names targets = some selected) (env final : Env) (values : List Value)
    (bindings : Bindings ast read env selected values final) : Targets ast read env targets values final := by
  induction targets generalizing selected env values with
  | nil => cases decoded; cases bindings; exact .nil
  | cons target rest ih =>
    cases target <;> try cases decoded
    rename_i name
    obtain ⟨names, tail, same⟩ := Option.bind_eq_some_iff.mp decoded
    cases same
    cases bindings with
    | cons tailBindings => exact .name (ih names tail _ _ tailBindings)

end LeanVmSecurity.Recursion.Translation.Dsl.InlineDispatch

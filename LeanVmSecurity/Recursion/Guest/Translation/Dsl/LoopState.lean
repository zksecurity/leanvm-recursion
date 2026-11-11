/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Anchors
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopCutpoints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EquationCases

/-! Finite preservation certificates bind loop invariants and every capture copy to actual frame terms. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LoopState
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Re-establish every invariant equation in the actual next helper frame. -/
def checkEquations (premises : List Equation) (frame : Term) : List Equation → List EquationCases.Evidence → Bool
  | [], [] => true
  | eq :: rest, proof :: proofs =>
    (match proof.check premises with
      | some actual => actual.left == eq.left.inFrame frame && actual.right == eq.right.inFrame frame
      | none => false) && checkEquations premises frame rest proofs
  | _, _ => false

/-- Checked invariant preservation proves every next-frame equation without assuming frame placement. -/
theorem checkEquations_sound (premises facts : List Equation) (frame : Term) (proofs : List EquationCases.Evidence)
    (checked : checkEquations premises frame facts proofs = true) (read : K → Option E) (fp next : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (pointer : frame.eval read fp = some (ofK next)) :
    ∀ eq ∈ facts, eq.Holds read next := by
  induction facts generalizing proofs with
  | nil => intro eq member; cases member
  | cons eq rest ih =>
    cases proofs with
    | nil => cases checked
    | cons proof proofs =>
      simp only [checkEquations, Bool.and_eq_true] at checked
      cases found : proof.check premises with
      | none => simp only [found, Bool.false_eq_true] at checked; exact False.elim checked.1
      | some actual =>
        have endpoints : actual.left = eq.left.inFrame frame ∧ actual.right = eq.right.inFrame frame := by
          simpa only [found, Bool.and_eq_true, beq_iff_eq] using checked.1
        obtain ⟨value, left, right⟩ := proof.sound premises actual found read fp valid
        rw [endpoints.1] at left
        rw [endpoints.2] at right
        have current : eq.Holds read next := ⟨value,
          (Term.inFrame_sound frame eq.left read fp next pointer).symm.trans left,
          (Term.inFrame_sound frame eq.right read fp next pointer).symm.trans right⟩
        intro original member
        cases member with
        | head => exact current
        | tail _ member => exact ih proofs checked.2 original member

/-- Re-establish every required base-field fact in the actual next helper frame. -/
def checkBases (premises : List Term) (frame : Term) : List Term → List BaseProof → Bool
  | [], [] => true
  | term :: rest, proof :: proofs => checkBase premises (term.inFrame frame) proof && checkBases premises frame rest proofs
  | _, _ => false

/-- Checked base-field invariant preservation retains actual defined pointer values in the next frame. -/
theorem checkBases_sound (premises facts : List Term) (frame : Term) (proofs : List BaseProof)
    (checked : checkBases premises frame facts proofs = true) (read : K → Option E) (fp next : K)
    (valid : ∀ term ∈ premises, BaseFact read fp term) (pointer : frame.eval read fp = some (ofK next)) :
    ∀ term ∈ facts, BaseFact read next term := by
  induction facts generalizing proofs with
  | nil => intro term member; cases member
  | cons term rest ih =>
    cases proofs with
    | nil => cases checked
    | cons proof proofs =>
      simp only [checkBases, Bool.and_eq_true] at checked
      obtain ⟨base, accessed⟩ := checkBase_sound _ _ proof read fp valid checked.1
      intro actual member
      cases member with
      | head => exact ⟨ofK base,
          (Term.inFrame_sound frame term read fp next pointer).symm.trans accessed,
          (isInK_iff _).mpr ⟨base, rfl⟩⟩
      | tail _ member => exact ih proofs checked.2 actual member

/-- An ABI parameter retains its exact scalar cell or complete physical buffer run. -/
def parameter (frame : Term) (offset : Nat) : Shape → AbiValue
  | .scalar => .scalar (frame.cell (gpow offset))
  | .stackBuf size => .buffer frame (gpow offset) size

/-- Every loop capture, including the carried stopping bound, must be copied into its exact next ABI slot. -/
def checkCaptures (premises : List Equation) (bases : List Term) (frame : Term) :
    Nat → List Param → List AbiTransferEvidence → Bool
  | _, [], [] => true
  | offset, ⟨_, .runtime shape⟩ :: rest, proof :: proofs =>
    checkAbiTransfer premises bases shape (parameter (.frame 1) offset shape) (parameter frame offset shape) proof &&
      checkCaptures premises bases frame (offset + Compiler.shapeCells shape) rest proofs
  | _, _, _ => false

/-- Successful capture checking supplies one actual by-value transfer for every declared runtime parameter. -/
inductive Captured (read : K → Option E) (fp : K) (frame : Term) : Nat → List Param → Prop where
  /-- An empty capture list transfers no values or buffer cells. -/
  | nil {offset} : Captured read fp frame offset []
  /-- Each capture has exact source and destination ABI values and the full by-value relation. -/
  | cons {offset name shape rest a b} :
      (parameter (.frame 1) offset shape).eval read fp = some a →
      (parameter frame offset shape).eval read fp = some b → Transfer read shape a b →
      Captured read fp frame (offset + Compiler.shapeCells shape) rest →
      Captured read fp frame offset (⟨name, .runtime shape⟩ :: rest)

/-- Accepted capture certificates check every scalar and every cell of each copied buffer. -/
theorem checkCaptures_sound (premises : List Equation) (bases : List Term) (frame : Term) (offset : Nat)
    (params : List Param) (proofs : List AbiTransferEvidence)
    (checked : checkCaptures premises bases frame offset params proofs = true)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (baseValid : ∀ term ∈ bases, BaseFact read fp term) : Captured read fp frame offset params := by
  induction params generalizing offset proofs with
  | nil => exact .nil
  | cons param rest ih =>
    cases proofs with
    | nil =>
      rcases param with ⟨name, kind⟩
      cases kind <;> simp only [checkCaptures, Bool.false_eq_true] at checked
    | cons proof proofs =>
      rcases param with ⟨name, kind⟩
      cases kind with
      | const => simp only [checkCaptures, Bool.false_eq_true] at checked
      | runtime shape =>
        simp only [checkCaptures, Bool.and_eq_true] at checked
        obtain ⟨a, b, ha, hb, transferred⟩ := checkAbiTransfer_sound premises bases read fp valid baseValid shape _ _ proof checked.1
        exact .cons ha hb transferred (ih _ proofs checked.2)

/-- Every iteration names its original enclosing environment through the saved caller-frame cell. -/
def sourceMap (outer : FrameMap) (counter : String) : FrameMap :=
  (counter, ⟨none, .scalar 2⟩) :: outer.anchor [1]

/-- The actual saved frame and counter cells establish the exact iteration-local source environment. -/
theorem sourceMap_represents (outer : FrameMap) (env : Env) (read : K → Option E)
    (parent fp current : K) (counter : String) (represented : outer.Represents env read parent)
    (saved : read (fp * gpow 1) = some (ofK parent)) (counterRead : read (fp * gpow 2) = some (ofK current)) :
    (sourceMap outer counter).Represents (bind env counter (.scalar (ofK current)) none) read fp := by
  have anchored := represented.anchor [1] (Compiler.resolveFrame_saved read fp parent 1 saved)
  apply anchored.bind counter ⟨none, .scalar 2⟩ (.scalar (ofK current))
  simp only [Compiler.FrameBinding.total, Compiler.Location.eval, counterRead, Option.map_some, Option.getD_some]

end LeanVmSecurity.Recursion.Translation.Dsl.LoopState

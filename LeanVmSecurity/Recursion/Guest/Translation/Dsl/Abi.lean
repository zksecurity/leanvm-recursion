/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Expansion

/-! Exact frame rebasing and checked by-value transfers for source calls and returns. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Rebase a symbolic term onto the caller frame without changing indirect-address products. -/
def Term.shift (factor : K) : Term → Term
  | .constant value => .constant value
  | .local offset => .local (factor * offset)
  | .frame offset => .frame (factor * offset)
  | .load pointer offset => .load (pointer.shift factor) offset
  | .pow base exponent => .pow (base.shift factor) exponent
  | .limb value index => .limb (value.shift factor) index
  | .roots value start count => .roots (value.shift factor) start count
  | .add left right => .add (left.shift factor) (right.shift factor)
  | .mul left right => .mul (left.shift factor) (right.shift factor)

/-- Rebasing names exactly the same values at the multiplied callee frame pointer. -/
theorem Term.shift_sound (factor : K) (term : Term) (read : K → Option E) (fp : K) :
    (term.shift factor).eval read fp = term.eval read (fp * factor) := by
  induction term with
  | constant => rfl
  | «local» | frame => simp only [shift, eval, mul_assoc]
  | load pointer offset ih => simp only [shift, eval, ih]
  | pow base exponent ih => simp only [shift, eval, ih]
  | limb value index ih => simp only [shift, eval, ih]
  | roots value start count ih => simp only [shift, eval, ih]
  | add left right ihLeft ihRight | mul left right ihLeft ihRight =>
    simp only [shift, eval, ihLeft, ihRight]

/-- Rebase stack runs and all scalar or heap-pointer expressions onto a caller frame. -/
def ValueTerm.shift (factor : K) : ValueTerm → ValueTerm
  | .scalar term => .scalar (term.shift factor)
  | .buffer offset size => .buffer (factor * offset) size
  | .bufferAt frame offset size => .bufferAt (frame.shift factor) offset size
  | .heapRun pointer size => .heapRun (pointer.shift factor) size
  | .array values => .array values

/-- Value rebasing preserves exact buffer bases as well as runtime scalar values. -/
theorem ValueTerm.shift_sound (factor : K) (term : ValueTerm) (read : K → Option E) (fp : K) :
    (term.shift factor).eval read fp = term.eval read (fp * factor) := by
  cases term <;> simp only [shift, eval, Compiler.resolveFrame, Term.shift_sound, mul_assoc]

/-- A by-value transfer proves one scalar equality or every copied buffer cell. -/
inductive TransferEvidence where
  /-- One defined field equality transfers a scalar. -/
  | scalar (proof : EqualityProof)
  /-- Every cell of the statically shaped buffer is copied in order. -/
  | buffer (proofs : List EqualityProof)

/-- Check exactly one copy equality for every cell, requiring no cell for an empty buffer. -/
def checkCopies (premises : List Equation) (left right : K) : Nat → List EqualityProof → Bool
  | 0, [] => true
  | count + 1, proof :: rest =>
    (ValueTerm.scalar (.local left)).checkEq premises (.scalar (.local right)) (.scalar proof) &&
      checkCopies premises (left * g) (right * g) count rest
  | _, _ => false

/-- Every accepted buffer copy preserves the exact option-valued reads of all transferred cells. -/
theorem checkCopies_sound (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (count : Nat) (proofs : List EqualityProof)
    (left right : K) (checked : checkCopies premises left right count proofs = true) :
    ∀ i, i < count → read (fp * left * gpow i) = read (fp * right * gpow i) := by
  induction count generalizing proofs left right with
  | zero => intro i bound; omega
  | succ count ih =>
    cases proofs with
    | nil => cases checked
    | cons proof proofs =>
      simp only [checkCopies, Bool.and_eq_true] at checked
      obtain ⟨value, hl, hr⟩ := ValueTerm.checkEq_sound premises read fp valid (.scalar (.local left))
        (.scalar (.local right)) (.scalar proof) checked.1
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hl
      have hy : read (fp * right) = some x := by
        exact Option.map_injective (fun _ _ h => Value.scalar.inj h) hr
      intro i bound
      cases i with
      | zero => simpa only [pow_zero, mul_one, Term.eval] using hx.trans hy.symm
      | succ i =>
        have next := ih proofs (left * g) (right * g) checked.2 i (by omega)
        simpa only [gpow_succ, mul_assoc] using next

/-- Check exact ABI shape and every by-value transfer equality. -/
def checkTransfer (premises : List Equation) (shape : Shape) (actual formal : ValueTerm)
    (evidence : TransferEvidence) : Bool :=
  match shape, actual, formal, evidence with
  | .scalar, .scalar a, .scalar b, .scalar proof =>
    (ValueTerm.scalar a).checkEq premises (.scalar b) (.scalar proof)
  | .stackBuf n, .buffer a m, .buffer b k, .buffer proofs =>
    decide (m = n ∧ k = n) && checkCopies premises a b n proofs
  | _, _, _, _ => false

/-- Accepted transfers produce the actual source ABI relation on the same immutable image. -/
theorem checkTransfer_sound (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (shape : Shape) (actual formal : ValueTerm)
    (evidence : TransferEvidence) (checked : checkTransfer premises shape actual formal evidence = true) :
    ∃ a b, actual.eval read fp = some a ∧ formal.eval read fp = some b ∧ Transfer read shape a b := by
  cases shape <;> cases actual <;> cases formal <;> cases evidence <;> try cases checked
  case scalar.scalar.scalar.scalar a b proof =>
    obtain ⟨value, ha, hb⟩ := ValueTerm.checkEq_sound premises read fp valid (.scalar a) (.scalar b) (.scalar proof) checked
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨.scalar x, .scalar x, congrArg (Option.map Value.scalar) hx, hb, rfl⟩
  case stackBuf.buffer.buffer.buffer n a m b k proofs =>
    simp only [checkTransfer, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact ⟨.buffer (fp * a) m, .buffer (fp * b) k, rfl, rfl, checked.1.1, checked.1.2,
      checkCopies_sound premises read fp valid n proofs a b checked.2⟩

/-- A parameter certificate either computes a Const value or verifies its runtime transfer. -/
inductive ParameterEvidence where
  /-- Resolve the actual Const expression using the caller's static environment. -/
  | const
  /-- Transfer a runtime argument into the exact callee location. -/
  | runtime (location : Compiler.Location) (transfer : TransferEvidence)

/-- Compute exact non-inline parameter bindings, retaining arity, shape and Const substitutions. -/
def checkParameters (ast : Ast) (caller : FrameMap) (premises : List Equation) :
    List Param → List Expr → List ParameterEvidence → Option FrameMap
  | [], [], [] => some []
  | ⟨name, .const⟩ :: ps, e :: es, .const :: certificates => do
    let replacement ← constArgument ast (caller.environment (fun _ => none) 1) e
    let binding ← match replacement with
      | .lit n => some (⟨some n, .constant (n, n / 2 ^ 64, 0)⟩ : Compiler.FrameBinding)
      | .gpow n => some ⟨none, .address none n none⟩
      | _ => none
    pure ((name, binding) :: (← checkParameters ast caller premises ps es certificates))
  | ⟨name, .runtime shape⟩ :: ps, e :: es, .runtime location transfer :: certificates => do
    let actual ← caller.encode ast e
    guard (checkTransfer premises shape actual location.term transfer)
    pure ((name, ⟨none, location⟩) :: (← checkParameters ast caller premises ps es certificates))
  | _, _, _ => none

/-- Computed non-inline parameters satisfy the source calling convention at the exact exported locations. -/
theorem checkParameters_sound (ast : Ast) (caller : FrameMap) (premises : List Equation)
    (read : K → Option E) (fp : K) (env : Env) (represents : caller.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (params : List Param) (args : List Expr)
    (certificates : List ParameterEvidence) (result : FrameMap)
    (checked : checkParameters ast caller premises params args certificates = some result) :
    ∃ formal, Parameters ast read env false params args formal ∧ result.Represents formal read fp := by
  induction params generalizing args certificates result with
  | nil =>
    cases args <;> cases certificates <;> cases checked
    exact ⟨[], .nil, by intro name; rfl⟩
  | cons param params ih =>
    rcases param with ⟨name, kind⟩
    cases args with
    | nil => cases kind <;> cases certificates <;> cases checked
    | cons e es =>
      cases certificates with
      | nil => cases kind <;> cases checked
      | cons certificate certificates =>
        cases kind with
        | const =>
          cases certificate with
          | runtime => cases checked
          | const =>
            obtain ⟨replacement, hc, rest⟩ := Option.bind_eq_some_iff.mp checked
            have sourceConst : constArgument ast env e = some replacement := by
              have same : StaticAgreement (caller.environment (fun _ => none) 1) env := by
                have h := caller.staticAgreement (fun _ => none) read 1 fp
                constructor
                · intro query
                  rw [represents query, ← caller.lookup_environment]
                  exact h.1 query
                · intro query
                  rw [represents query, ← caller.lookup_environment]
                  exact h.2 query
              exact (constArgument_congr ast _ _ same e) ▸ hc
            cases replacement <;> try cases rest
            case lit n =>
              change (checkParameters ast caller premises params es certificates >>= fun tail =>
                some ((name, ⟨some n, .constant (n, n / 2 ^ 64, 0)⟩) :: tail)) = some result at rest
              obtain ⟨tail, ht, same⟩ := Option.bind_eq_some_iff.mp rest
              cases same
              obtain ⟨formal, parameters, represented⟩ := ih es certificates tail ht
              refine ⟨bind formal name (.scalar (literal n)) (some n), .const sourceConst parameters, ?_⟩
              exact represented.bind name ⟨some n, .constant (n, n / 2 ^ 64, 0)⟩ _ rfl
            case gpow n =>
              change (checkParameters ast caller premises params es certificates >>= fun tail =>
                some ((name, ⟨none, .address none n none⟩) :: tail)) = some result at rest
              obtain ⟨tail, ht, same⟩ := Option.bind_eq_some_iff.mp rest
              cases same
              obtain ⟨formal, parameters, represented⟩ := ih es certificates tail ht
              refine ⟨bind formal name (.scalar (ofK (gpow n))) none, .constGPow sourceConst parameters, ?_⟩
              exact represented.bind name ⟨none, .address none n none⟩ _ rfl
        | runtime shape =>
          cases certificate with
          | const => cases checked
          | runtime location transfer =>
            obtain ⟨actual, he, rest⟩ := Option.bind_eq_some_iff.mp checked
            obtain ⟨accepted, rest⟩ := guard_some rest
            obtain ⟨tail, ht, same⟩ := Option.bind_eq_some_iff.mp rest
            cases same
            obtain ⟨a, b, ha, hb, transferred⟩ := checkTransfer_sound premises read fp valid shape actual location.term transfer accepted
            obtain ⟨formal, parameters, represented⟩ := ih es certificates tail ht
            have sourceArg := caller.encode_sound ast env read fp represents e actual a he ha
            refine ⟨bind formal name b none, .runtime sourceArg transferred parameters, ?_⟩
            apply represented.bind name ⟨none, location⟩ b
            exact Compiler.FrameBinding.total_value ⟨none, location⟩ read fp b (location.term_sound read fp ▸ hb)

/-- Evaluate a checked symbolic tuple against one frame and memory image. -/
def valueTuple (read : K → Option E) (fp : K) (terms : List ValueTerm) : Option (List Value) :=
  terms.mapM (fun term => term.eval read fp)

/-- Every return operand requires a defined source value with its exact symbolic interpretation. -/
def checkArguments (ast : Ast) (map : FrameMap) (premises : List Equation) :
    List Expr → List ValueEvidence → Option (List ValueTerm)
  | [], [] => some []
  | e :: es, evidence :: evidences => do
    let term ← map.encode ast e
    guard (term.checkEq premises term evidence)
    pure (term :: (← checkArguments ast map premises es evidences))
  | _, _ => none

/-- Accepted arguments evaluate to the complete checked tuple, with exact source arity. -/
theorem checkArguments_sound (ast : Ast) (map : FrameMap) (premises : List Equation)
    (read : K → Option E) (fp : K) (env : Env) (represents : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (es : List Expr) (evidences : List ValueEvidence)
    (terms : List ValueTerm) (checked : checkArguments ast map premises es evidences = some terms) :
    ∃ values, Args ast read env es values ∧ valueTuple read fp terms = some values := by
  induction es generalizing evidences terms with
  | nil =>
    cases evidences <;> cases checked
    exact ⟨[], .nil, rfl⟩
  | cons e es ih =>
    cases evidences with
    | nil => cases checked
    | cons evidence evidences =>
      obtain ⟨term, he, rest⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨accepted, rest⟩ := guard_some rest
      obtain ⟨tail, ht, same⟩ := Option.bind_eq_some_iff.mp rest
      cases same
      obtain ⟨value, hv, _⟩ := term.checkEq_sound premises read fp valid term evidence accepted
      obtain ⟨values, args, tuple⟩ := ih evidences tail ht
      refine ⟨value :: values, .cons (map.encode_sound ast env read fp represents e term value he hv) args, ?_⟩
      simp only [valueTuple, List.mapM_cons, hv]
      change (valueTuple read fp tail >>= fun xs => some (value :: xs)) = some (value :: values)
      rw [tuple]
      rfl

/-- Check source statements up to their first explicit return, requiring every returned value to be defined. -/
def checkReturnedBlock (ast : Ast) (premises : List Equation) (returns : List ValueEvidence)
    (map : FrameMap) (body : List Stmt) : List FrameClause → Option (List ValueTerm)
  | [] => match body with
    | .return_ _ es :: _ => checkArguments ast map premises es returns
    | _ => none
  | clause :: clauses => match body with
    | stmt :: rest => do
      let next ← checkFrameStep ast map premises stmt clause
      checkReturnedBlock ast premises returns next rest clauses
    | _ => none

/-- Accepted explicit-return bodies execute every reachable assertion and produce the exact checked tuple. -/
theorem checkReturnedBlock_sound (ast : Ast) (premises : List Equation) (returns : List ValueEvidence)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (body : List Stmt) (clauses : List FrameClause) (map : FrameMap) (env : Env)
    (represents : map.Represents env read fp) (terms : List ValueTerm)
    (checked : checkReturnedBlock ast premises returns map body clauses = some terms) :
    ∃ values, Block ast read env body (.returned values) ∧ valueTuple read fp terms = some values := by
  induction body generalizing clauses map env with
  | nil => cases clauses <;> cases checked
  | cons stmt rest ih =>
    cases clauses with
    | nil =>
      cases stmt <;> try cases checked
      rename_i line es
      obtain ⟨values, args, tuple⟩ := checkArguments_sound ast map premises read fp env represents valid es returns terms checked
      exact ⟨values, .returned (.return_ args), tuple⟩
    | cons clause clauses =>
      obtain ⟨middle, hs, ht⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨middleEnv, step, represented⟩ := checkFrameStep_sound ast map premises read fp env represents valid stmt clause middle hs
      obtain ⟨values, tail, tuple⟩ := ih clauses middle middleEnv represented ht
      exact ⟨values, .next step tail, tuple⟩

/-- Check every returned ABI value in shape order, rejecting missing or extra transfers. -/
def checkTransfers (premises : List Equation) :
    List Shape → List ValueTerm → List ValueTerm → List TransferEvidence → Bool
  | [], [], [], [] => true
  | shape :: shapes, a :: actual, b :: formal, proof :: proofs =>
    checkTransfer premises shape a b proof && checkTransfers premises shapes actual formal proofs
  | _, _, _, _ => false

/-- Accepted return transfers preserve exact tuple arity and the source by-value ABI relation. -/
theorem checkTransfers_sound (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (shapes : List Shape)
    (actual formal : List ValueTerm) (evidence : List TransferEvidence)
    (checked : checkTransfers premises shapes actual formal evidence = true) :
    ∃ xs ys, valueTuple read fp actual = some xs ∧ valueTuple read fp formal = some ys ∧
      List.Forall₂ (fun shape pair => Transfer read shape pair.1 pair.2) shapes (xs.zip ys) ∧
      xs.length = shapes.length ∧ ys.length = shapes.length := by
  induction shapes generalizing actual formal evidence with
  | nil =>
    cases actual <;> cases formal <;> cases evidence <;> cases checked
    exact ⟨[], [], rfl, rfl, .nil, rfl, rfl⟩
  | cons shape shapes ih =>
    cases actual with
    | nil => cases formal <;> cases evidence <;> cases checked
    | cons a actual =>
      cases formal with
      | nil => cases evidence <;> cases checked
      | cons b formal =>
        cases evidence with
        | nil => cases checked
        | cons proof proofs =>
          simp only [checkTransfers, Bool.and_eq_true] at checked
          obtain ⟨x, y, hx, hy, transfer⟩ := checkTransfer_sound premises read fp valid shape a b proof checked.1
          obtain ⟨xs, ys, hxs, hys, transfers, widthX, widthY⟩ := ih actual formal proofs checked.2
          refine ⟨x :: xs, y :: ys, ?_, ?_, .cons transfer transfers, congrArg Nat.succ widthX, congrArg Nat.succ widthY⟩
          · simp only [valueTuple, List.mapM_cons, hx]
            change (valueTuple read fp actual >>= fun vs => some (x :: vs)) = some (x :: xs)
            rw [hxs]
            rfl
          · simp only [valueTuple, List.mapM_cons, hy]
            change (valueTuple read fp formal >>= fun vs => some (y :: vs)) = some (y :: ys)
            rw [hys]
            rfl

/-- A validated body contract names its complete source body and symbolic return tuple on the fixed image. -/
def BodyContract (ast : Ast) (read : K → Option E) (fp : K) (formals : FrameMap)
    (body : List Stmt) (actual : List ValueTerm) : Prop :=
  ∀ env, formals.Represents env read fp → ∃ values,
    Block ast read env body (.returned values) ∧ valueTuple read fp actual = some values

/-- Exact checked parameters, a validated body and checked returns compose into source invocation. -/
theorem checkedInvoke (ast : Ast) (caller : FrameMap) (premises : List Equation)
    (read : K → Option E) (fp : K) (env : Env) (represents : caller.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (name : String) (args : List Expr) (f : Func)
    (found : ast.function name = some f) (notInline : f.inline = false)
    (parameters : List ParameterEvidence) (formals : FrameMap)
    (paramsChecked : checkParameters ast caller premises f.params args parameters = some formals)
    (specialized : List Stmt) (specializedChecked : caller.specialize ast f.params args f.body = some specialized)
    (actual formal : List ValueTerm) (contract : BodyContract ast read fp formals specialized actual)
    (transfers : List TransferEvidence)
    (returnsChecked : checkTransfers premises f.returns actual formal transfers = true) :
    ∃ values, Invoke ast read env name args values ∧ valueTuple read fp formal = some values := by
  obtain ⟨callee, params, represented⟩ := checkParameters_sound ast caller premises read fp env represents valid
    f.params args parameters formals paramsChecked
  obtain ⟨actualValues, body, returned⟩ := contract callee represented
  obtain ⟨xs, ys, hxs, hys, relations, widthX, widthY⟩ :=
    checkTransfers_sound premises read fp valid f.returns actual formal transfers returnsChecked
  have same : xs = actualValues := Option.some.inj (hxs.symm.trans returned)
  subst xs
  refine ⟨ys, Invoke.body found ?_ ?_ body ?_ widthX widthY, hys⟩
  · simpa only [notInline] using params
  · exact (caller.specialize_sound ast f.params args f.body env read fp represents) ▸ specializedChecked
  · simp only [notInline, Bool.false_eq_true, ↓reduceIte]
    exact relations

end LeanVmSecurity.Recursion.Translation.Dsl

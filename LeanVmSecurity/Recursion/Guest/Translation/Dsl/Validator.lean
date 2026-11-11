/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Assertions
public import LeanVmSecurity.Recursion.Guest.Translation.VC

/-! A conservative source validator for scalar straight-line main bodies. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A source clause supplies a symbolic advice value or a checked equality derivation. -/
inductive Clause where
  /-- Bind arbitrary scalar advice to the value of a symbolic term when it is readable. -/
  | hint (term : Term)
  /-- Certify a scalar let's definedness or a source equality assertion. -/
  | proof (derivation : EqualityProof)

/-- A certificate identifies a linear bytecode prefix and every source clause to check. -/
structure Certificate where
  /-- Instructions that must execute before any branch or halt. -/
  code : List Instr
  /-- One clause for every supported nonreturn source statement. -/
  clauses : List Clause

/-- Readability of a checked equality supplies the defined value of its left operand. -/
def definedBy (premises : List Equation) (term : Term) (proof : EqualityProof) : Bool :=
  match proof.check premises with
  | none => false
  | some eq => decide (eq.left = term)

/-- Every accepted definedness certificate supplies a successful read or pure evaluation. -/
theorem definedBy_sound (premises : List Equation) (term : Term) (proof : EqualityProof)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (checked : definedBy premises term proof = true) : ∃ x, term.eval read fp = some x := by
  cases hp : proof.check premises with
  | none => simp only [definedBy, hp] at checked; contradiction
  | some eq =>
    simp only [definedBy, hp, decide_eq_true_eq] at checked
    obtain ⟨x, hx, _⟩ := proof.check_sound premises read fp valid eq hp
    exact ⟨x, checked ▸ hx⟩

/-- Shadowing a symbolic variable preserves its source interpretation when its value agrees. -/
theorem VariableMap.Represents.bind {vars : VariableMap} {env : Env} {read : K → Option E} {fp : K}
    (represents : vars.Represents env read fp) (name : String) (term : Term) (value : E) (int : Option Nat)
    (agrees : ∀ x, term.eval read fp = some x → value = x) :
    VariableMap.Represents ((name, term) :: vars) (bind env name (.scalar value) int) read fp := by
  intro query selected hselected x hx
  by_cases hname : name = query
  · subst query
    have ht : selected = term := by simpa [VariableMap.lookup] using hselected.symm
    subst selected
    refine ⟨⟨.scalar value, int⟩, ?_, ?_⟩
    · simp [Dsl.lookup, Dsl.bind]
    · exact congrArg Value.scalar (agrees x hx)
  · have hold : vars.lookup query = some selected := by
      simpa [VariableMap.lookup, hname] using hselected
    obtain ⟨binding, hb, hv⟩ := represents query selected hold x hx
    refine ⟨binding, ?_, hv⟩
    simpa [Dsl.lookup, Dsl.bind, hname] using hb

/-- Check every scalar source statement, requiring an explicit final bare return. -/
def checkBlock (vars : VariableMap) (premises : List Equation) : List Stmt → List Clause → Bool
  | [.return_ _ []], [] => true
  | .letHintWitness _ name _ :: rest, .hint term :: clauses =>
    checkBlock ((name, term) :: vars) premises rest clauses
  | .let_ _ name e :: rest, .proof proof :: clauses =>
    match encode vars e with
    | none => false
    | some term => definedBy premises term proof &&
        checkBlock ((name, term) :: vars) premises rest clauses
  | stmt@(.assertEq ..) :: rest, .proof proof :: clauses =>
    validateAssertion vars premises stmt proof && checkBlock vars premises rest clauses
  | _, _ => false

/-- Encodable scalar expressions cannot be initialized stack-list expressions. -/
theorem encode_ne_list {vars : VariableMap} {e : Expr} {term : Term}
    (encoded : encode vars e = some term) : ∀ es, e ≠ .listLit es := by
  intro es he
  subst e
  cases encoded

/-- Successful source-block checking constructs an execution with all source equality assertions enforced. -/
theorem checkBlock_sound (ast : Ast) (read : K → Option E) (fp : K) (premises : List Equation)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (body : List Stmt) (clauses : List Clause)
    (vars : VariableMap) (env : Env) (represents : vars.Represents env read fp)
    (checked : checkBlock vars premises body clauses = true) :
    Block ast read env body (.returned []) := by
  induction body generalizing clauses vars env with
  | nil => cases clauses <;> cases checked
  | cons stmt rest ih =>
    cases stmt with
    | return_ line values =>
      cases values <;> cases rest <;> cases clauses <;> cases checked
      exact .returned (.return_ .nil)
    | letHintWitness line name stream =>
      cases clauses with
      | nil => cases checked
      | cons clause clauses =>
        cases clause with
        | proof => cases checked
        | hint term =>
          let value := (term.eval read fp).getD 0
          have hrepr := represents.bind name term value none (by intro x hx; simp [value, hx])
          exact .next .letHint (ih clauses _ _ hrepr checked)
    | let_ line name e =>
      cases clauses with
      | nil => cases checked
      | cons clause clauses =>
        cases clause with
        | hint => cases checked
        | proof proof =>
          cases he : encode vars e with
          | none => simp only [checkBlock, he] at checked; contradiction
          | some term =>
            simp only [checkBlock, he, Bool.and_eq_true] at checked
            obtain ⟨x, hx⟩ := definedBy_sound premises term proof read fp valid checked.1
            have hv := encode_sound ast vars env read fp represents e term x he hx
            have hrepr := represents.bind name term x (bindingInteger ast env e)
              (by intro y hy; exact Option.some.inj (hx.symm.trans hy))
            exact .next (.let_ (encode_ne_list he) hv) (ih clauses _ _ hrepr checked.2)
    | assertEq line a b =>
      cases clauses with
      | nil => cases checked
      | cons clause clauses =>
        cases clause with
        | hint => cases checked
        | proof proof =>
          simp only [checkBlock, Bool.and_eq_true] at checked
          exact .next (validateAssertion_sound ast vars env read fp premises _ proof represents valid checked.1)
            (ih clauses vars env represents checked.2)
    | letTuple | assertNe | assertLt | call | hintWitness | print | if_ | match_ | store |
      for_ | unroll | callIfNe => cases clauses <;> cases checked

/-- Check a complete source main against already established fixed-image instruction equalities. -/
def checkMain (ast : Ast) (premises : List Equation) (clauses : List Clause) : Bool :=
  match ast.function "main" with
  | none => false
  | some main => main.params.isEmpty && main.returns.isEmpty && !main.inline &&
      checkBlock [] premises main.body clauses

/-- Accepted main checking supplies a successful source execution on the identical memory image. -/
theorem checkMain_sound (ast : Ast) (read : K → Option E) (fp : K) (premises : List Equation)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (clauses : List Clause)
    (checked : checkMain ast premises clauses = true) : Main ast read := by
  cases hm : ast.function "main" with
  | none => simp only [checkMain, hm] at checked; contradiction
  | some main =>
    simp only [checkMain, hm, Bool.and_eq_true] at checked
    have hp : main.params = [] := List.isEmpty_iff.mp checked.1.1.1
    have hr : main.returns = [] := List.isEmpty_iff.mp checked.1.1.2
    have hi : main.inline = false := by
      cases h : main.inline
      · rfl
      · simp only [h, Bool.not_true, Bool.false_eq_true] at checked
        exact False.elim checked.1.2
    have hb := checkBlock_sound ast read fp premises valid main.body clauses [] []
      (by intro name term h; cases h) checked.2
    apply Invoke.body hm
    · rw [hp]; exact .nil
    · rw [hp]; rfl
    · exact hb
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, hr, List.zip_nil_right]
      exact .nil
    · rw [hr]; rfl
    · rw [hr]; rfl

/-- A nonjump instruction always leaves execution at the next registers. -/
theorem executeWith_fallthrough (read : K → Option E) (r next : Regs K) (ins : Instr)
    (linear : ins.opcode ≠ .jump) (execution : executeWith read r ins = some next) : next = r.next := by
  have checked : instructionVC read r ins (fun result => result = r.next) := by
    cases ins with
    | xor => intro _ _ _ _ _ _ _; rfl
    | mulNative => intro _ _ _ _ _ _ _; rfl
    | setConstant => intro _ _ _; rfl
    | deref => intro _ _ _ _ _ _ _ _; rfl
    | jump => exact False.elim (linear rfl)
    | keccak => intro _ _ _ _ _; rfl
  exact (instructionVC_iff _ _ _ _).mp checked next execution

/-- Check that a declared prefix consists of exactly the program's nonjump instructions before its sentinel. -/
def checkPrefix (prog : Program) (code : List Instr) : Bool :=
  decide (code.length < 2 ^ prog.logSize - 1) && (code.zipIdx.all fun (ins, i) =>
    if h : i < 2 ^ prog.logSize then decide (prog.code ⟨i, h⟩ = ins ∧ ins.opcode ≠ .jump)
    else false)

/-- An accepted prefix is bound to the actual instruction fetched at every indexed position. -/
theorem checkPrefix_sound (prog : Program) (code : List Instr)
    (checked : checkPrefix prog code = true) :
    code.length < 2 ^ prog.logSize - 1 ∧
      ∀ i ins, code[i]? = some ins → prog.fetch (gpow i) = some ins ∧ ins.opcode ≠ .jump := by
  simp only [checkPrefix, Bool.and_eq_true, decide_eq_true_eq] at checked
  refine ⟨checked.1, ?_⟩
  intro i ins hget
  have hi : i < 2 ^ prog.logSize := by
    have hlen : i < code.length := (List.getElem?_eq_some_iff.mp hget).1
    omega
  have hm : (ins, i) ∈ code.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hget
  have hc := List.all_eq_true.mp checked.2 (ins, i) hm
  simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hc
  exact ⟨hc.1 ▸ prog.fetch_gpow ⟨i, hi⟩, hc.2⟩

/-- An indexed position strictly before the sentinel is not the final register pair. -/
theorem beforeSentinel (prog : Program) (index : Nat) (fp : K)
    (before : index < 2 ^ prog.logSize - 1) : (⟨gpow index, fp⟩ : Regs K) ≠ Regs.final prog := by
  intro he
  have hpc := congrArg Regs.pc he
  have cap : 2 ^ prog.logSize ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) prog.logSize_le
  have hi : index < 2 ^ 64 - 1 := by omega
  have hf : 2 ^ prog.logSize - 1 < 2 ^ 64 - 1 := by omega
  have := gpow_injOn hi hf hpc
  omega

/-- Successful runs through a checked nonjump prefix execute its exact length and leave the exact fallthrough registers. -/
theorem linearPrefix_split {κ : Nat} (prog : Program) (image : MemImage κ)
    (code : List Instr) (start steps : Nat) (fp : K)
    (before : start + code.length < 2 ^ prog.logSize - 1)
    (fetched : ∀ i ins, code[i]? = some ins →
      prog.fetch (gpow (start + i)) = some ins ∧ ins.opcode ≠ .jump)
    (execution : run prog image steps ⟨gpow start, fp⟩ = some (Regs.final prog)) :
    ∃ remaining, steps = code.length + remaining ∧
      run prog image code.length ⟨gpow start, fp⟩ = some ⟨gpow (start + code.length), fp⟩ ∧
      run prog image remaining ⟨gpow (start + code.length), fp⟩ = some (Regs.final prog) := by
  induction code generalizing start steps with
  | nil => exact ⟨steps, (Nat.zero_add steps).symm, rfl, execution⟩
  | cons ins rest ih =>
    have hs : start < 2 ^ prog.logSize - 1 := by simp only [List.length_cons] at before; omega
    have hn := beforeSentinel prog start fp hs
    cases steps with
    | zero => exact False.elim (hn (Option.some.inj execution))
    | succ steps =>
      rw [run_succ_of_ne hn] at execution
      obtain ⟨next, step, tail⟩ := Option.bind_eq_some_iff.mp execution
      have head := fetched 0 ins (by simp only [List.getElem?_cons_zero])
      simp only [Nat.add_zero] at head
      have he := execute_of_step head.1 step
      have hnext := executeWith_fallthrough image.read _ next ins head.2 he
      have hregs : next = ⟨gpow (start + 1), fp⟩ := by
        rw [hnext]; simp only [Regs.next, gpow_succ]
      rw [hregs] at tail step
      have restBefore : start + 1 + rest.length < 2 ^ prog.logSize - 1 := by
        simp only [List.length_cons] at before; omega
      have restFetched : ∀ i chosen, rest[i]? = some chosen →
          prog.fetch (gpow (start + 1 + i)) = some chosen ∧ chosen.opcode ≠ .jump := by
        intro i chosen hi
        have h := fetched (i + 1) chosen hi
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using h
      obtain ⟨remaining, width, firstRun, suffix⟩ := ih (start + 1) steps restBefore restFetched tail
      refine ⟨remaining, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [List.length_cons, run_succ_of_ne hn, step]
        change run prog image rest.length ⟨gpow (start + 1), fp⟩ = _
        simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using firstRun
      · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using suffix

/-- Every instruction in a checked linear prefix executes in any successful run to the final pair. -/
theorem prefixEquations_sound {κ : Nat} (prog : Program) (image : MemImage κ)
    (code : List Instr) (start steps : Nat) (fp : K)
    (before : start + code.length < 2 ^ prog.logSize - 1)
    (fetched : ∀ i ins, code[i]? = some ins →
      prog.fetch (gpow (start + i)) = some ins ∧ ins.opcode ≠ .jump)
    (execution : run prog image steps ⟨gpow start, fp⟩ = some (Regs.final prog)) :
    ∀ eq ∈ code.filterMap instructionEquation, eq.Holds image.read fp := by
  induction code generalizing start steps with
  | nil => intro eq he; cases he
  | cons ins rest ih =>
    have hs : start < 2 ^ prog.logSize - 1 := by simp only [List.length_cons] at before; omega
    have hn := beforeSentinel prog start fp hs
    cases steps with
    | zero => exact False.elim (hn (Option.some.inj execution))
    | succ steps =>
      rw [run_succ_of_ne hn] at execution
      obtain ⟨next, step, tail⟩ := Option.bind_eq_some_iff.mp execution
      have head := fetched 0 ins (by simp only [List.getElem?_cons_zero])
      simp only [Nat.add_zero] at head
      have he := execute_of_step head.1 step
      have hnext := executeWith_fallthrough image.read _ next ins head.2 he
      have hregs : next = ⟨gpow (start + 1), fp⟩ := by
        rw [hnext]; simp only [Regs.next, gpow_succ]
      rw [hregs] at tail
      have restBefore : start + 1 + rest.length < 2 ^ prog.logSize - 1 := by
        simp only [List.length_cons] at before; omega
      have restFetched : ∀ i chosen, rest[i]? = some chosen →
          prog.fetch (gpow (start + 1 + i)) = some chosen ∧ chosen.opcode ≠ .jump := by
        intro i chosen hi
        have h := fetched (i + 1) chosen hi
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using h
      have ht := ih (start + 1) steps restBefore restFetched tail
      intro eq member
      simp only [List.filterMap_cons] at member
      cases hq : instructionEquation ins with
      | none => rw [hq] at member; exact ht eq member
      | some headEq =>
        rw [hq] at member
        rcases List.mem_cons.mp member with hhead | hrest
        · subst headEq
          exact instructionEquation_sound image.read _ next ins eq hq he
        · exact ht eq hrest

/-- Check every supported source clause against equalities of an unavoidable bytecode prefix. -/
def validate (ast : Ast) (prog : Program) (cert : Certificate) : Bool :=
  checkPrefix prog cert.code && checkMain ast (cert.code.filterMap instructionEquation) cert.clauses

/-- Accepted translation validation implies successful source main execution for every valid VM execution. -/
theorem validate_sound (ast : Ast) (prog : Program) (cert : Certificate)
    (checked : validate ast prog cert = true) (input : PublicInput) (trace : Trace prog)
    (valid : ValidExecution prog input trace) : Main ast trace.image.read := by
  simp only [validate, Bool.and_eq_true] at checked
  obtain ⟨before, fetches⟩ := checkPrefix_sound prog cert.code checked.1
  have equations := prefixEquations_sound prog trace.image cert.code 0 trace.steps 1
    (by simpa only [Nat.zero_add] using before)
    (by simpa only [Nat.zero_add] using fetches) valid.2
  exact checkMain_sound ast trace.image.read 1 _ equations cert.clauses checked.2

end LeanVmSecurity.Recursion.Translation.Dsl

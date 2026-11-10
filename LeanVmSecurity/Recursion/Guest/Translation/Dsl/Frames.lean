/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Abi

/-! Symbolic advised-frame interpretation and base-field facts from actual VM reads. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Interpret a callee-relative term through its advised frame pointer in the caller's frame. -/
def Term.inFrame (term frame : Term) : Term := match term with
  | .constant value => .constant value
  | .local offset => .load frame offset
  | .frame offset => .mul frame (.constant (ofK offset))
  | .load pointer offset => .load (pointer.inFrame frame) offset
  | .pow base exponent => .pow (base.inFrame frame) exponent
  | .add left right => .add (left.inFrame frame) (right.inFrame frame)
  | .mul left right => .mul (left.inFrame frame) (right.inFrame frame)

/-- Symbolic rebasing uses the actual advised frame value, with no relative-placement or freshness premise. -/
theorem Term.inFrame_sound (frame term : Term) (read : K → Option E) (caller callee : K)
    (pointer : frame.eval read caller = some (ofK callee)) :
    (term.inFrame frame).eval read caller = term.eval read callee := by
  have inside : IsInK (ofK callee) := (isInK_iff _).mpr ⟨callee, rfl⟩
  induction term with
  | constant => rfl
  | «local» offset =>
    simp only [inFrame, eval, pointer]
    change ((guard (IsInK (ofK callee)) : Option Unit) >>= fun _ =>
      read ((ofK callee).limb 0 * offset)) = read (callee * offset)
    simp only [guard, inside, ↓reduceIte, limb_ofK, ↓reduceIte]
    rfl
  | frame offset =>
    simp only [inFrame, eval, pointer]
    exact congrArg some (ofK_mul callee offset).symm
  | load pointer offset ih => simp only [inFrame, eval, ih]
  | pow base exponent ih => simp only [inFrame, eval, ih]
  | add left right ihLeft ihRight | mul left right ihLeft ihRight =>
    simp only [inFrame, eval, ihLeft, ihRight]

/-- A defined term known to lie in the base field, including the actual read establishing that fact. -/
def BaseFact (read : K → Option E) (fp : K) (term : Term) : Prop :=
  ∃ value, term.eval read fp = some value ∧ IsInK value

/-- Successful dereferences and jumps certify membership only for the operands they actually check. -/
def instructionBaseFacts : Instr → List Term
  | .deref a _ _ _ => [.local a]
  | .jump a b c => [.local a, .local b, .local c]
  | _ => []

/-- Base-field facts are consequences of the reference instruction relation, independent of witness generation. -/
theorem instructionBaseFacts_sound (read : K → Option E) (r next : Regs K) (ins : Instr)
    (execution : executeWith read r ins = some next) :
    ∀ term ∈ instructionBaseFacts ins, BaseFact read r.fp term := by
  cases ins with
  | xor | mulNative | setConstant | keccak => intro term member; cases member
  | deref a b c mode =>
    obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp execution
    have inside : IsInK p := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    intro term member
    cases member with
    | head => exact ⟨p, hp, inside⟩
    | tail _ member => cases member
  | jump a b c =>
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp execution
    obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨z, hz, rest⟩ := Option.bind_eq_some_iff.mp rest
    have inside : IsInK x ∧ IsInK y ∧ IsInK z := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    intro term member
    simp only [instructionBaseFacts, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨x, hx, inside.1⟩
    · exact ⟨y, hy, inside.2.1⟩
    · exact ⟨z, hz, inside.2.2⟩

/-- Successful membership checks also certify definedness of their actual instruction operands. -/
def instructionReadEquations (ins : Instr) : List Equation :=
  (instructionBaseFacts ins).map fun term => ⟨term, term⟩

/-- Every extracted read equality includes the actual successful operand read. -/
theorem instructionReadEquations_sound (read : K → Option E) (r next : Regs K) (ins : Instr)
    (execution : executeWith read r ins = some next) :
    ∀ eq ∈ instructionReadEquations ins, eq.Holds read r.fp := by
  intro eq member
  obtain ⟨term, selected, same⟩ := List.mem_map.mp member
  cases same
  obtain ⟨value, hv, _⟩ := instructionBaseFacts_sound read r next ins execution term selected
  exact ⟨value, hv, hv⟩

/-- Finite base-field certificates reference instruction facts or use pure field closure. -/
inductive BaseProof where
  /-- Refer to a base-field fact established by an executed instruction. -/
  | premise (index : Nat)
  /-- A literal base-field value needs no memory access. -/
  | constant (value : K)
  /-- An exact stack address is always a base-field value, even when its origin is unreadable. -/
  | frame (offset : K)
  /-- Base-field values are closed under addition. -/
  | add (left right : BaseProof)
  /-- Base-field values are closed under multiplication. -/
  | mul (left right : BaseProof)

/-- Check base-field derivations without resolving unused origins or assuming allocation bounds. -/
def BaseProof.check (premises : List Term) : BaseProof → Option Term
  | .premise index => premises[index]?
  | .constant value => some (.constant (ofK value))
  | .frame offset => some (.frame offset)
  | .add left right => do pure (.add (← left.check premises) (← right.check premises))
  | .mul left right => do pure (.mul (← left.check premises) (← right.check premises))

/-- Every checked base-field derivation supplies a defined value and its actual membership proof. -/
theorem BaseProof.check_sound (premises : List Term) (read : K → Option E) (fp : K)
    (valid : ∀ term ∈ premises, BaseFact read fp term) (proof : BaseProof) (term : Term)
    (checked : proof.check premises = some term) : BaseFact read fp term := by
  induction proof generalizing term with
  | premise index => exact valid term (List.mem_of_getElem? checked)
  | constant value =>
    cases checked
    exact ⟨ofK value, rfl, (isInK_iff _).mpr ⟨value, rfl⟩⟩
  | frame offset =>
    cases checked
    exact ⟨ofK (fp * offset), rfl, (isInK_iff _).mpr ⟨fp * offset, rfl⟩⟩
  | add left right ihLeft ihRight =>
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨x, hx, insideX⟩ := ihLeft a ha
    obtain ⟨y, hy, insideY⟩ := ihRight b hb
    obtain ⟨u, rfl⟩ := (isInK_iff _).mp insideX
    obtain ⟨v, rfl⟩ := (isInK_iff _).mp insideY
    refine ⟨ofK (u + v), ?_, (isInK_iff _).mpr ⟨_, rfl⟩⟩
    simp only [Term.eval, hx, hy]
    exact congrArg some (ofK_add u v).symm
  | mul left right ihLeft ihRight =>
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨x, hx, insideX⟩ := ihLeft a ha
    obtain ⟨y, hy, insideY⟩ := ihRight b hb
    obtain ⟨u, rfl⟩ := (isInK_iff _).mp insideX
    obtain ⟨v, rfl⟩ := (isInK_iff _).mp insideY
    refine ⟨ofK (u * v), ?_, (isInK_iff _).mpr ⟨_, rfl⟩⟩
    simp only [Term.eval, hx, hy]
    exact congrArg some (ofK_mul u v).symm

/-- A symbolic cell preserves direct frame addressing and the compiler's exact indirect operands. -/
def Term.cell (frame : Term) (offset : K) : Term :=
  match frame with
  | .frame factor => .local (factor * offset)
  | _ => .load frame offset

/-- Symbolic cells read exactly the supplied frame base, including advised frame pointers. -/
theorem Term.cell_sound (frame : Term) (offset : K) (read : K → Option E) (fp base : K)
    (pointer : frame.eval read fp = some (ofK base)) :
    (frame.cell offset).eval read fp = read (base * offset) := by
  cases frame <;> try {
    change ((Term.eval read fp _ >>= fun p => (guard (IsInK p) : Option Unit) >>= fun _ =>
      read (p.limb 0 * offset))) = _
    rw [pointer]
    have inside : IsInK (ofK base) := (isInK_iff _).mpr ⟨_, rfl⟩
    change ((guard (IsInK (ofK base)) : Option Unit) >>= fun _ =>
      read ((ofK base).limb 0 * offset)) = read (base * offset)
    simp only [guard, inside, ↓reduceIte, limb_ofK]
    rfl }
  case frame factor =>
    have same : fp * factor = base := ofK_injective (Option.some.inj pointer)
    change read (fp * (factor * offset)) = _
    rw [← mul_assoc, same]

/-- A call argument is a scalar term or an exact frame-relative buffer under a symbolic advised pointer. -/
inductive AbiValue where
  /-- A scalar relative to the caller's symbolic frame. -/
  | scalar (term : Term)
  /-- A physical run with an explicit frame base and compiler offset. -/
  | buffer (frame : Term) (offset : K) (size : Nat)

/-- Interpret an indirect ABI buffer without reading any of its cells. -/
def AbiValue.eval (read : K → Option E) (fp : K) : AbiValue → Option Value
  | .scalar term => (term.eval read fp).map Value.scalar
  | .buffer frame offset size => do
    let p ← frame.eval read fp
    guard (IsInK p)
    pure (.buffer (p.limb 0 * offset) size)

/-- Base-field evidence fixes a buffer's exact base independently of its width or addressability. -/
theorem AbiValue.buffer_eval (read : K → Option E) (fp base offset : K) (frame : Term) (size : Nat)
    (pointer : frame.eval read fp = some (ofK base)) :
    (AbiValue.buffer frame offset size).eval read fp = some (.buffer (base * offset) size) := by
  have inside : IsInK (ofK base) := (isInK_iff _).mpr ⟨_, rfl⟩
  simp only [eval, pointer]
  change ((guard (IsInK (ofK base)) : Option Unit) >>= fun _ =>
    some (Value.buffer ((ofK base).limb 0 * offset) size)) = some (Value.buffer (base * offset) size)
  simp only [guard, inside, ↓reduceIte, limb_ofK]
  rfl

/-- Translate runtime ABI shapes into their actual symbolic frame, rejecting non-ABI value forms. -/
def ValueTerm.inFrame (term : ValueTerm) (frame : Term) : Option AbiValue := match term with
  | .scalar term => some (.scalar (term.inFrame frame))
  | .buffer offset size => some (.buffer frame offset size)
  | .bufferAt parent offset size => some (.buffer (parent.inFrame frame) offset size)
  | _ => none

/-- Symbolic ABI runs use the same exact saved-frame resolution as anchored source buffers. -/
theorem AbiValue.buffer_resolve (read : K → Option E) (fp : K) (frame : Term) (offset : K) (size : Nat) :
    (AbiValue.buffer frame offset size).eval read fp =
      (Compiler.resolveFrame read fp frame).map (fun parent => Value.buffer (parent * offset) size) := by
  simp only [AbiValue.eval, Compiler.resolveFrame]
  cases frame.eval read fp with
  | none => rfl
  | some pointer =>
    change ((guard (IsInK pointer) : Option Unit) >>= fun _ => some (Value.buffer (pointer.limb 0 * offset) size)) =
      (((guard (IsInK pointer) : Option Unit) >>= fun _ => some (pointer.limb 0)).map
        (fun parent => Value.buffer (parent * offset) size))
    by_cases inside : IsInK pointer <;> simp only [guard, inside, ↓reduceIte] <;> rfl

/-- Rebased source ABI values preserve the exact advised callee base, including empty runs. -/
theorem ValueTerm.inFrame_sound (frame : Term) (term : ValueTerm) (abi : AbiValue)
    (read : K → Option E) (caller callee : K) (pointer : frame.eval read caller = some (ofK callee))
    (encoded : term.inFrame frame = some abi) : abi.eval read caller = term.eval read callee := by
  cases term with
  | scalar term =>
    cases encoded
    exact congrArg (Option.map Value.scalar) (Term.inFrame_sound frame term read caller callee pointer)
  | buffer offset size =>
    cases encoded
    exact AbiValue.buffer_eval read caller callee offset frame size pointer
  | bufferAt parent offset size =>
    cases encoded
    rw [AbiValue.buffer_resolve]
    simp only [ValueTerm.eval, Compiler.resolveFrame,
      Term.inFrame_sound frame parent read caller callee pointer]
  | heapRun | array => cases encoded

end LeanVmSecurity.Recursion.Translation.Dsl

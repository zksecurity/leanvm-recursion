/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Constraints
public import LeanVmSecurity.Recursion.Guest.Translation.Program

/-! Untrusted compiler certificates retain exact ABI locations, scope events and dispatch targets. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Compiler
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A saved-frame path follows actual pointer cells, with the nearest ancestor at the end. -/
def frameTerm : List Nat → Term
  | [] => .frame 1
  | offset :: rest => .load (frameTerm rest) (gpow offset)

/-- Resolve a symbolic frame only from its defined base-field pointer, without reading buffer contents. -/
def resolveFrame (read : K → Option E) (fp : K) (frame : Term) : Option K := do
  let pointer ← frame.eval read fp
  guard (IsInK pointer)
  pure (pointer.limb 0)

/-- A defined base-field pointer resolves to its actual low limb without accessing the pointed-to run. -/
theorem resolveFrame_of (read : K → Option E) (fp : K) (frame : Term) (pointer : E)
    (accessed : frame.eval read fp = some pointer) (inside : IsInK pointer) :
    resolveFrame read fp frame = some (pointer.limb 0) := by
  unfold resolveFrame
  rw [accessed]
  change ((guard (IsInK pointer) : Option Unit) >>= fun _ => some (pointer.limb 0)) = _
  simp only [guard, inside, ↓reduceIte]
  rfl

/-- Indirect scalar reads use precisely the same frame resolution as anchored locations. -/
theorem load_resolveFrame (read : K → Option E) (fp : K) (frame : Term) (offset : K) :
    (Term.load frame offset).eval read fp =
      (resolveFrame read fp frame >>= fun parent => read (parent * offset)) := by
  unfold Term.eval resolveFrame
  cases accessed : frame.eval read fp with
  | none => rfl
  | some pointer =>
    change ((guard (IsInK pointer) : Option Unit) >>= fun _ => read (pointer.limb 0 * offset)) =
      (((guard (IsInK pointer) : Option Unit) >>= fun _ => some (pointer.limb 0)) >>= fun parent => read (parent * offset))
    by_cases inside : IsInK pointer <;> simp only [guard, inside, ↓reduceIte] <;> rfl

/-- A compiler location distinguishes scalar cells, stack aliases, constants and field-valued addresses. -/
inductive Location where
  /-- A scalar is stored at the stated frame offset. -/
  | scalar (offset : Nat)
  /-- A stack alias identifies its exact consecutive frame run. -/
  | stack (offset size : Nat)
  /-- A constant has three polynomial-basis limbs. -/
  | constant (limbs : Nat × Nat × Nat)
  /-- An address is a generator factor times an optional advised scalar cell. -/
  | address (base : Option Nat) (exponent : Nat) (run : Option (Nat × Nat))
  /-- A scalar cell retains its exact enclosing frame through saved-pointer cells. -/
  | anchoredScalar (path : List Nat) (offset : Nat)
  /-- An enclosing stack run retains its original base across by-value helper copies. -/
  | anchoredStack (path : List Nat) (offset size : Nat)
  /-- A field-valued address is computed from a scalar cell in an enclosing frame. -/
  | anchoredAddress (path : List Nat) (offset exponent : Nat) (run : Option (Nat × Nat))
  /-- A pure symbolic scalar expression preserves computed inline argument values. -/
  | computed (term : Term)
  deriving Repr, BEq

/-- A compiler binding keeps independent integer and runtime interpretations. -/
structure FrameBinding where
  /-- The compiler's integer reading. -/
  integer : Option Nat
  /-- The exact scalar cell, stack run or pure address expression. -/
  location : Location
  deriving Repr, BEq

/-- Interpret compiler locations without resolving pointers or demanding unused buffer cells. -/
def Location.eval (read : K → Option E) (fp : K) : Location → Option Value
  | .computed term => (term.eval read fp).map Value.scalar
  | .scalar offset => (read (fp * gpow offset)).map Value.scalar
  | .stack offset size => some (.buffer (fp * gpow offset) size)
  | .constant limbs => some (.scalar (Dsl.constant limbs))
  | .address none exponent _ => some (.scalar (ofK (gpow exponent)))
  | .address (some offset) exponent _ =>
    (read (fp * gpow offset)).map fun base => .scalar (base * ofK (gpow exponent))

  | .anchoredScalar path offset =>
    ((resolveFrame read fp (frameTerm path)).bind fun parent => read (parent * gpow offset)).map Value.scalar
  | .anchoredStack path offset size =>
    (resolveFrame read fp (frameTerm path)).map fun parent => .buffer (parent * gpow offset) size
  | .anchoredAddress path offset exponent _ =>
    ((resolveFrame read fp (frameTerm path)).bind fun parent => read (parent * gpow offset)).map
      fun value => .scalar (value * ofK (gpow exponent))

/-- Unread anchored runs preserve their static width without asserting an available frame pointer. -/
def Location.defaultValue : Location → Value
  | .stack _ size | .anchoredStack _ _ size => .buffer 0 size
  | _ => .scalar 0

/-- Rebase a compiler descriptor through an exact saved-frame path. -/
def Location.anchor (path : List Nat) : Location → Location
  | .computed term => .computed (term.inFrame (frameTerm path))
  | .scalar offset => .anchoredScalar path offset
  | .stack offset size => .anchoredStack path offset size
  | .constant limbs => .constant limbs
  | .address none exponent run => .address none exponent run
  | .address (some offset) exponent run => .anchoredAddress path offset exponent run
  | .anchoredScalar previous offset => .anchoredScalar (previous ++ path) offset
  | .anchoredStack previous offset size => .anchoredStack (previous ++ path) offset size
  | .anchoredAddress previous offset exponent run => .anchoredAddress (previous ++ path) offset exponent run

/-- A frame binding's integer reading does not assert a property of its runtime value. -/
def FrameBinding.eval (binding : FrameBinding) (read : K → Option E) (fp : K) : Option Binding :=
  (binding.location.eval read fp).map fun value => ⟨value, binding.integer⟩

/-- Every stack location fixes its base and width while imposing no readability premise. -/
theorem stack_location (read : K → Option E) (fp : K) (offset size : Nat) :
    (Location.stack offset size).eval read fp = some (.buffer (fp * gpow offset) size) := rfl

/-- A compiler function records its emitted range, exact ABI and specialized source body. -/
structure Function where
  /-- The specialized or generated source function. -/
  source : Func
  /-- First global instruction. -/
  entry : Nat
  /-- Number of emitted instructions. -/
  size : Nat
  /-- Complete frame width. -/
  frameSize : Nat
  /-- Runtime argument names, offsets and widths in source order. -/
  arguments : List (String × Nat × Nat)
  /-- Exact argument-cell count. -/
  argumentCells : Nat
  /-- Exact return-cell count. -/
  returnCells : Nat

/-- A jump-table entry binds one initialization cell to a function-local target. -/
structure Target where
  /-- Frame offset containing the target PC. -/
  offset : Nat
  /-- Index in the compiler function table. -/
  function : Nat
  /-- Instruction offset inside that function. -/
  localPc : Nat
  deriving Repr, BEq

/-- Decode an exact numeric jump-table record. -/
def target : List Nat → Option Target
  | [offset, function, pc] => some ⟨offset, function, pc⟩
  | _ => none

/-- Every dispatch record is checked against the actual initialized bytecode cell and code range. -/
def checkTarget (code : Array Translation.Pinned.RawInstruction) (functions : Array Function)
    (index : Nat) (t : Target) : Bool :=
  match functions[t.function]?, code[index]? with
  | some f, some (.set offset c0 c1 c2) =>
    t.localPc < f.size && offset == t.offset &&
      E.ofLimbs (K.ofBits c0) (K.ofBits c1) (K.ofBits c2) == ofK (gpow (f.entry + t.localPc))
  | _, _ => false

/-- An accepted dispatch target names its actual emitted range and exact initialization instruction. -/
theorem checkTarget_sound (code : Array Translation.Pinned.RawInstruction) (functions : Array Function)
    (index : Nat) (t : Target) (checked : checkTarget code functions index t = true) :
    ∃ f c0 c1 c2, functions[t.function]? = some f ∧ t.localPc < f.size ∧
      code[index]? = some (.set t.offset c0 c1 c2) ∧
      E.ofLimbs (K.ofBits c0) (K.ofBits c1) (K.ofBits c2) = ofK (gpow (f.entry + t.localPc)) := by
  cases hf : functions[t.function]? with
  | none => simp only [checkTarget, hf] at checked; contradiction
  | some f =>
    cases hc : code[index]? with
    | none => simp only [checkTarget, hf, hc] at checked; contradiction
    | some ins =>
      cases ins <;> try (simp only [checkTarget, hf, hc] at checked; contradiction)
      rename_i offset c0 c1 c2
      simp only [checkTarget, hf, hc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
      rcases checked with ⟨⟨bound, same⟩, value⟩
      subst offset
      exact ⟨f, c0, c1, c2, rfl, bound, rfl, value⟩

/-- A boundary event records exact cutpoints and frame-map deltas as interned numeric identifiers. -/
structure Event where
  /-- Function, source entry/exit, inline entry/exit, specialization or runtime-loop marker. -/
  kind : Nat
  /-- Current local bytecode cutpoint. -/
  pc : Nat
  /-- Next unused frame offset. -/
  next : Nat
  /-- Kind-specific source identifiers and ABI operands. -/
  payload : List Nat
  /-- Variable identifiers paired with optional interned frame bindings. -/
  changes : List (Nat × Option Nat)
  deriving Repr, BEq

/-- Decode a sparse frame-map delta, retaining removals explicitly. -/
def changes : List Nat → Option (List (Nat × Option Nat))
  | [] => some []
  | name :: value :: rest => do
    let tail ← changes rest
    pure ((name, if value = 0 then none else some (value - 1)) :: tail)
  | _ => none

/-- Decode one exact event, rejecting missing columns or malformed frame-map pairs. -/
def event (numbers : List Nat) : Option Event := do
  match numbers with
  | kind :: pc :: next :: count :: rest =>
    guard (count ≤ rest.length)
    pure ⟨kind, pc, next, rest.take count, ← changes (rest.drop count)⟩
  | _ => none

/-- Parse one numeric record without permitting implicit zeroes or ignored fields. -/
def record (line : String) : Option (List Nat) := (line.splitOn ",").mapM String.toNat?

/-- Parse function-local certificate events without trusting the exporter's binding interpretation. -/
def events (text : String) : Option (Array Event) :=
  text.splitOn "\n" |>.toArray.mapM fun line => record line >>= event

end LeanVmSecurity.Recursion.Translation.Dsl.Compiler

namespace LeanVmSecurity.Recursion.Translation.Dsl.Compiler

/-- Scalar arguments occupy one ABI cell and stack arguments occupy their complete declared run. -/
def shapeCells : Shape → Nat
  | .scalar => 1
  | .stackBuf n => n

/-- Validate every argument's name, shape and exact consecutive ABI offset. -/
def checkArguments : Nat → List Param → List (String × Nat × Nat) → Bool
  | _, [], [] => true
  | offset, ⟨name, .runtime shape⟩ :: params, (other, actual, width) :: args =>
    name == other && offset == actual && width == shapeCells shape &&
      checkArguments (offset + width) params args
  | _, _, _ => false

/-- A frame descriptor cannot refer outside the exported frame or overflow a source literal. -/
def FrameBinding.check (frameSize : Nat) (binding : FrameBinding) : Bool :=
  binding.integer.all (· < 2 ^ 128) && match binding.location with
  | .scalar offset => offset < frameSize
  | .stack offset size => offset + size ≤ frameSize
  | .constant (a, b, c) => a < 2 ^ 64 && b < 2 ^ 64 && c < 2 ^ 64
  | .address base exponent run => base.all (· < frameSize) && exponent < 2 ^ 128 &&
    run.all fun (offset, size) => offset + size ≤ frameSize
  | .computed .. | .anchoredScalar .. | .anchoredStack .. | .anchoredAddress .. => false

/-- A compiler range has a complete ABI, a nonempty code interval and a bounded frame. -/
def Function.check (f : Function) (next : Nat) : Bool :=
  !f.source.inline && f.entry == next && f.size > 0 && f.frameSize < 2 ^ 32 &&
    checkArguments 2 f.source.params f.arguments &&
    f.argumentCells == (f.arguments.map (·.2.2)).sum &&
    f.returnCells == (f.source.returns.map shapeCells).sum &&
    2 + f.argumentCells + f.returnCells ≤ f.frameSize

/-- Scope checking reconstructs statement nesting, inline nesting, identifiers and frame-map deltas. -/
structure Scope where
  /-- Last local bytecode cutpoint. -/
  pc : Nat := 0
  /-- Next statement or inline identifier. -/
  nextId : Nat := 0
  /-- Enclosing statements, innermost first. -/
  statements : List Nat := []
  /-- Enclosing inline occurrences, innermost first. -/
  inlines : List Nat := []
  /-- Current compiler frame map, with removals represented by absence. -/
  bindings : Std.HashMap Nat Nat := {}

/-- Consume exact name/expression pairs used by Const substitutions. -/
def constPairs (names expressions : Nat) : Nat → List Nat → Option (List Nat)
  | 0, rest => some rest
  | n + 1, name :: value :: rest => do
    guard (name < names ∧ value < expressions)
    constPairs names expressions n rest
  | _, _ => none

/-- Validate name/width pairs in a generated loop's capture order. -/
def captures (names : Nat) : Nat → List Nat → Bool
  | 0, [] => true
  | n + 1, name :: width :: rest => name < names && width > 0 && captures names n rest
  | _, _ => false

/-- Apply every interned binding delta while checking both dictionary membership and frame extent. -/
def applyChanges (frameSize names : Nat) (dictionary : Array FrameBinding)
    (initial : Std.HashMap Nat Nat) (delta : List (Nat × Option Nat)) : Option (Std.HashMap Nat Nat) := do
  delta.foldlM (init := initial) fun state (name, value) => do
    guard (name < names)
    match value with
    | none =>
      guard (state.contains name)
      pure (state.erase name)
    | some index =>
      let binding ← dictionary[index]?
      guard (binding.check frameSize)
      pure (state.insert name index)

/-- Scope events must preserve exact nesting and bind only existing compiler records. -/
def Scope.step (frameSize names expressions functions : Nat) (dictionary : Array FrameBinding)
    (state : Scope) (e : Event) : Option Scope := do
  guard (state.pc ≤ e.pc ∧ e.next ≤ frameSize)
  let bindings ← applyChanges frameSize names dictionary state.bindings e.changes
  let state := { state with pc := e.pc, bindings := bindings }
  match e.kind, e.payload with
  | 0, [] =>
    guard (state.nextId = 0 ∧ state.statements = [] ∧ state.inlines = [] ∧ e.pc = 0)
    pure state
  | 1, [id, _] =>
    guard (id = state.nextId)
    pure { state with nextId := id + 1, statements := id :: state.statements }
  | 2, [id] =>
    guard (state.statements.head? = some id)
    pure { state with statements := state.statements.tail }
  | 3, id :: name :: count :: rest =>
    guard (id = state.nextId ∧ name < names)
    let rest ← constPairs names expressions count rest
    match rest with
    | count :: offsets =>
      guard (count = offsets.length ∧ offsets.all (· < frameSize))
      pure { state with nextId := id + 1, inlines := id :: state.inlines }
    | _ => none
  | 4, [id] =>
    guard (state.inlines.head? = some id)
    pure { state with inlines := state.inlines.tail }
  | 5, name :: inst :: count :: rest =>
    guard (name < names ∧ inst < functions)
    let rest ← constPairs names expressions count rest
    guard rest.isEmpty
    pure state
  | 6, helper :: name :: _ :: boundKind :: bound :: count :: rest =>
    guard (helper < functions ∧ name < names ∧
      (boundKind = 0 ∨ (boundKind = 1 ∧ bound < expressions)))
    guard (captures names count rest)
    pure state
  | _, _ => none

/-- Check every boundary and scope in one complete exported function. -/
def checkEvents (names expressions functions : Nat) (dictionary : Array FrameBinding)
    (f : Function) (records : Array Event) : Bool :=
  match records[0]? with
  | some first => first.kind == 0 && match records.foldlM (init := ({} : Scope)) (m := Option)
      (fun state e => do
        guard (e.pc ≤ f.size)
        state.step f.frameSize names expressions functions dictionary e) with
    | some state => state.statements.isEmpty && state.inlines.isEmpty
    | none => false
  | none => false

end LeanVmSecurity.Recursion.Translation.Dsl.Compiler

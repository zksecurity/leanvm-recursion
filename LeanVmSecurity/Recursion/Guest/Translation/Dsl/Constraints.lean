/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NativeArithmetic
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Semantics

/-! A proof checker for equalities derived from successful fixed-image instruction constraints. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The exact ordered product of consecutive generator roots. -/
def rootProduct (value : E) : Nat → Nat → E
  | _, 0 => 1
  | start, count + 1 => (value + ofK (gpow start)) * rootProduct value (start + 1) count

/-- Symbolic source values name constants, local cells and pure field expressions. -/
inductive Term where
  /-- A literal extension-field value. -/
  | constant (value : E)
  /-- A cell relative to the current frame pointer. -/
  | local (offset : K)
  /-- The exact address of a frame-relative stack run. -/
  | frame (offset : K)
  /-- A pure field power with a checked compile-time exponent. -/
  | pow (base : Term) (exponent : Nat)
  /-- An indirect read through a field-valued pointer. -/
  | load (pointer : Term) (offset : K)
  /-- An exact polynomial-basis coefficient of a defined extension-field expression. -/
  | limb (value : Term) (index : Fin 3)
  /-- A compact exact product of consecutive generator roots of one defined value. -/
  | roots (value : Term) (start count : Nat)
  /-- Field addition of symbolic operands. -/
  | add (left right : Term)
  /-- Field multiplication of symbolic operands. -/
  | mul (left right : Term)
  deriving DecidableEq, Repr

/-- Compare symbolic terms structurally without constructing recursive decidability evidence. -/
def Term.equal : Term → Term → Bool
  | .constant a, .constant b => a == b
  | .local a, .local b | .frame a, .frame b => a == b
  | .pow a n, .pow b m => a.equal b && n == m
  | .load a n, .load b m => a.equal b && n == m
  | .limb a n, .limb b m => a.equal b && n == m
  | .roots a start count, .roots b other width => a.equal b && start == other && count == width
  | .add a b, .add c d | .mul a b, .mul c d => a.equal c && b.equal d
  | _, _ => false

/-- Structural comparison preserves exact symbolic syntax, offsets and literal values. -/
theorem Term.equal_iff (a b : Term) : a.equal b = true ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp_all [Term.equal, and_assoc]

/-- Symbolic search uses the proved structural Boolean comparison. -/
instance : BEq Term := ⟨Term.equal⟩

/-- Structural term comparison is reflexive and reflects exact term equality. -/
instance : LawfulBEq Term where
  eq_of_beq := (Term.equal_iff _ _).mp
  rfl := (Term.equal_iff _ _).mpr rfl

/-- Term decidability evaluates the same exact structural comparison. -/
def Term.decideEqual (a b : Term) : Decidable (a = b) :=
  if h : a.equal b = true then isTrue ((Term.equal_iff a b).mp h)
  else isFalse (fun same => h ((Term.equal_iff a b).mpr same))

/-- Shared source terms retain exact constructor and operand equality. -/
def Term.decideShared (a b : Term) : Decidable (a = b) :=
  withPtrEqDecEq a b fun _ =>
    match a, b with
    | .pow x n, .pow y m =>
      letI := x.decideShared y
      decidable_of_iff (x = y ∧ n = m) (by simp only [Term.pow.injEq])
    | .load x n, .load y m =>
      letI := x.decideShared y
      decidable_of_iff (x = y ∧ n = m) (by simp only [Term.load.injEq])
    | .limb x n, .limb y m =>
      letI := x.decideShared y
      decidable_of_iff (x = y ∧ n = m) (by simp only [Term.limb.injEq])
    | .roots x n k, .roots y m j =>
      letI := x.decideShared y
      decidable_of_iff (x = y ∧ n = m ∧ k = j) (by simp only [Term.roots.injEq])
    | .add x y, .add z w =>
      letI := x.decideShared z
      letI := y.decideShared w
      decidable_of_iff (x = z ∧ y = w) (by simp only [Term.add.injEq])
    | .mul x y, .mul z w =>
      letI := x.decideShared z
      letI := y.decideShared w
      decidable_of_iff (x = z ∧ y = w) (by simp only [Term.mul.injEq])
    | a, b => Term.decideEqual a b
termination_by structural a
/-- Shared comparison supplies the identical structural Boolean result. -/
def Term.equalShared (a b : Term) : Bool := @decide (a = b) (a.decideShared b)
/-- Shared comparison supplies the same executable Boolean equality interface. -/
@[instance_reducible] def Term.sharedBEq : BEq Term := ⟨Term.equalShared⟩
/-- Native Boolean equality skips shared subtrees and compares distinct allocations structurally. -/
@[csimp] theorem Term.beq_shared : instBEqTerm = Term.sharedBEq := by
  change BEq.mk Term.equal = BEq.mk Term.equalShared
  congr 1
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp only [Term.equal_iff, Term.equalShared, decide_eq_true_eq]
/-- Native equality retains the kernel-proved structural decision with shared subterms. -/
@[csimp] theorem Term.decidableEqual_native : instDecidableEqTerm = Term.decideShared := by
  funext a b
  exact Subsingleton.elim _ _

/-- Hash symbolic expressions through their exact field limbs and constructor tags. -/
def Term.searchHash : Term → UInt64
  | .constant value => mixHash 1 (mixHash (hash (value.limb 0).toBitVec.toNat)
      (mixHash (hash (value.limb 1).toBitVec.toNat) (hash (value.limb 2).toBitVec.toNat)))
  | .local offset => mixHash 2 (hash offset.toBitVec.toNat)
  | .frame offset => mixHash 3 (hash offset.toBitVec.toNat)
  | .pow base exponent => mixHash 4 (mixHash base.searchHash (hash exponent))
  | .load pointer offset => mixHash 5 (mixHash pointer.searchHash (hash offset.toBitVec.toNat))
  | .limb value index => mixHash 8 (mixHash value.searchHash (hash index.val))
  | .roots value start count => mixHash 9 (mixHash value.searchHash (mixHash (hash start) (hash count)))
  | .add left right => mixHash 6 (mixHash left.searchHash right.searchHash)
  | .mul left right => mixHash 7 (mixHash left.searchHash right.searchHash)

/-- Search hashes affect candidate lookup only; all emitted proofs are independently checked. -/
instance : Hashable Term := ⟨Term.searchHash⟩

/-- Evaluate a symbolic value with the VM's exact reader and current frame pointer. -/
def Term.eval (read : K → Option E) (fp : K) : Term → Option E
  | .constant x => some x
  | .local offset => read (fp * offset)
  | .frame offset => some (ofK (fp * offset))
  | .pow base exponent => (base.eval read fp).map (· ^ exponent)
  | .limb value index => (value.eval read fp).map (fun x => ofK (x.limb index))
  | .roots value start count => (value.eval read fp).map (fun x => rootProduct x start count)
  | .load pointer offset => do
    let p ← pointer.eval read fp
    guard (IsInK p)
    read (p.limb 0 * offset)
  | .add left right => do pure ((← left.eval read fp) + (← right.eval read fp))
  | .mul left right => do pure ((← left.eval read fp) * (← right.eval read fp))

/-- Interpret a callee-relative term through its advised frame pointer in the caller's frame. -/
def Term.inFrame (term frame : Term) : Term := match term with
  | .constant value => .constant value
  | .local offset => .load frame offset
  | .frame offset => .mul frame (.constant (ofK offset))
  | .load pointer offset => .load (pointer.inFrame frame) offset
  | .pow base exponent => .pow (base.inFrame frame) exponent
  | .limb value index => .limb (value.inFrame frame) index
  | .roots value start count => .roots (value.inFrame frame) start count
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
  | limb value index ih => simp only [inFrame, eval, ih]
  | roots value start count ih => simp only [inFrame, eval, ih]
  | add left right ihLeft ihRight | mul left right ihLeft ihRight =>
    simp only [inFrame, eval, ihLeft, ihRight]

/-- Select a strict operand that must be defined when its enclosing term successfully evaluates. -/
def Term.operand (term : Term) (index : Nat) : Option Term :=
  match term, index with
  | .add left _, 0 | .mul left _, 0 | .pow left _, 0 | .load left _, 0 | .limb left _, 0 | .roots left _ _, 0 => some left
  | .add _ right, 1 | .mul _ right, 1 => some right
  | _, _ => none

/-- Successful compound evaluation certifies each selected operand's actual defined value. -/
theorem Term.operand_defined (read : K → Option E) (fp : K) (term part : Term) (index : Nat) (value : E)
    (evaluated : term.eval read fp = some value) (selected : term.operand index = some part) :
    ∃ x, part.eval read fp = some x := by
  cases term with
  | constant | «local» | frame => cases index <;> cases selected
  | add left right | mul left right =>
    cases index with
    | zero =>
      cases selected
      obtain ⟨x, hx, _⟩ := Option.bind_eq_some_iff.mp evaluated
      exact ⟨x, hx⟩
    | succ index =>
      cases index with
      | zero =>
        cases selected
        obtain ⟨x, _, rest⟩ := Option.bind_eq_some_iff.mp evaluated
        obtain ⟨y, hy, _⟩ := Option.bind_eq_some_iff.mp rest
        exact ⟨y, hy⟩
      | succ => cases selected
  | pow base exponent | limb base exponent | roots base _ exponent =>
    cases index with
    | zero =>
      cases selected
      obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.mp evaluated
      exact ⟨x, hx⟩
    | succ => cases selected
  | load pointer offset =>
    cases index with
    | zero =>
      cases selected
      obtain ⟨x, hx, _⟩ := Option.bind_eq_some_iff.mp evaluated
      exact ⟨x, hx⟩
    | succ => cases selected

/-- A successful indirect read also reads its exact scaled-pointer form, with membership inherited from that actual access. -/
theorem Term.load_scaled (read : K → Option E) (fp : K) (pointer : Term) (offset : K) (value : E)
    (accessed : (Term.load pointer offset).eval read fp = some value) :
    (Term.load (.mul pointer (.constant (ofK offset))) 1).eval read fp = some value := by
  obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp accessed
  have inside : IsInK p := by
    by_contra h
    simp only [guard, h, ↓reduceIte] at rest
    contradiction
  obtain ⟨base, rfl⟩ := (isInK_iff _).mp inside
  have hg : (guard (IsInK (ofK base)) : Option Unit) = some () := by
    simp only [guard, inside, ↓reduceIte, pure]
  rw [hg] at rest
  change read ((ofK base).limb 0 * offset) = some value at rest
  change read (base * offset) = some value at rest
  simp only [Term.eval, hp]
  change ((guard (IsInK (ofK base * ofK offset)) : Option Unit) >>= fun _ =>
    read ((ofK base * ofK offset).limb 0 * 1)) = some value
  rw [← ofK_mul]
  have productInside : IsInK (ofK (base * offset)) := (isInK_iff _).mpr ⟨_, rfl⟩
  have productGuard : (guard (IsInK (ofK (base * offset))) : Option Unit) = some () := by
    simp only [guard, productInside, ↓reduceIte, pure]
  rw [productGuard]
  change read ((ofK (base * offset)).limb 0 * 1) = some value
  change read (base * offset * 1) = some value
  simpa only [mul_one] using rest

/-- A nonzero source scale preserves the exact original indirect access. -/
theorem Term.load_unscaled (read : K → Option E) (fp : K) (pointer : Term) (offset : K) (value : E)
    (nonzero : offset ≠ 0)
    (accessed : (Term.load (.mul pointer (.constant (ofK offset))) 1).eval read fp = some value) :
    (Term.load pointer offset).eval read fp = some value := by
  obtain ⟨scaled, scaledRead, rest⟩ := Option.bind_eq_some_iff.mp accessed
  obtain ⟨scalar, scalarRead, productRead⟩ := Option.bind_eq_some_iff.mp scaledRead
  have productSame : scalar * ofK offset = scaled := Option.some.inj productRead
  subst scaled
  have inside : IsInK (scalar * ofK offset) := by
    by_contra absent
    simp only [guard, absent, ↓reduceIte] at rest
    contradiction
  obtain ⟨p, hp⟩ := (isInK_iff _).mp inside
  have lifted : ofK offset ≠ 0 := by
    intro same
    exact nonzero (ofK_injective (same.trans (map_zero (algebraMap K E)).symm))
  have same : scalar = ofK (p / offset) := by
    apply mul_right_cancel₀ lifted
    rw [← ofK_mul, div_mul_cancel₀ _ nonzero]
    exact hp
  subst scalar
  rw [← ofK_mul, div_mul_cancel₀ _ nonzero] at rest
  have member : IsInK (ofK p) := (isInK_iff _).mpr ⟨_, rfl⟩
  simp only [guard, member, ↓reduceIte] at rest
  change read (p * 1) = some value at rest
  change (pointer.eval read fp >>= fun x => (guard (IsInK x) : Option Unit) >>=
    fun _ => read (x.limb 0 * offset)) = some value
  rw [scalarRead]
  simp only [guard]
  change read (p / offset * offset) = some value
  simpa only [div_mul_cancel₀ _ nonzero, mul_one] using rest

/-- A checked equality requires both operands to be defined and equal. -/
structure Equation where
  /-- The left symbolic operand. -/
  left : Term
  /-- The right symbolic operand. -/
  right : Term

/-- Equality includes successful reads, so failed reads cannot prove an assertion. -/
def Equation.Holds (read : K → Option E) (fp : K) (eq : Equation) : Prop :=
  ∃ x, eq.left.eval read fp = some x ∧ eq.right.eval read fp = some x

/-- An equality certificate contains only syntactic proof steps and premise indices. -/
inductive EqualityProof where
  /-- Refer to a checked equality in the current lexical certificate scope. -/
  | reference (key : Nat)
  /-- Check one intermediate equality once and bind it within the continuation certificate. -/
  | share (key : Nat) (first second : EqualityProof)
  /-- Refer to a previously established instruction equality. -/
  | premise (index : Nat)
  /-- Reverse an established equality. -/
  | symm (proof : EqualityProof)
  /-- Compose two equalities whose intermediate terms agree syntactically. -/
  | trans (first second : EqualityProof)
  /-- Add two pairs of equal symbolic values. -/
  | add (first second : EqualityProof)
  /-- Reassociate three defined additive operands without discarding a read. -/
  | addAssoc (first second third : EqualityProof)
  /-- Exchange additive terms following a shared defined prefix. -/
  | addSwap (first second third : EqualityProof)
  /-- Commute two defined additive operands. -/
  | addComm (first second : EqualityProof)
  /-- Multiply two pairs of equal symbolic values. -/
  | mul (first second : EqualityProof)
  /-- Square both endpoints while checking the shared operand derivation once. -/
  | square (proof : EqualityProof)
  /-- Reassociate three defined multiplicative operands without discarding any read. -/
  | mulAssoc (first second third : EqualityProof)
  /-- Commute two defined multiplicative operands. -/
  | mulComm (first second : EqualityProof)
  /-- Exchange two defined factors following a shared defined prefix. -/
  | mulSwap (first second third : EqualityProof)
  /-- A literal generator factor scales an exact frame address. -/
  | frameScale (offset factor : K)
  /-- A read at a pure frame address is the corresponding local read. -/
  | loadFrame (offset index : K) (defined : EqualityProof)
  /-- A nonzero exact scale moves between a pointer and its indirect offset, retaining an actual read. -/
  | loadScale (pointer : Term) (offset : K) (defined : EqualityProof)
  /-- A defined base raised to zero is one. -/
  | powZero (defined : EqualityProof)
  /-- A defined base raised to one is itself. -/
  | powOne (defined : EqualityProof)
  /-- An even power is the product of its two equal half powers. -/
  | powEven (defined : EqualityProof) (half : Nat)
  /-- An odd power is its base times the next even power. -/
  | powOdd (defined : EqualityProof) (half : Nat)
  /-- A defined product raised to a power distributes over its two original factors. -/
  | mulPow (first second : EqualityProof) (exponent : Nat)
  /-- Defined powers of the same value combine by addition of natural exponents. -/
  | powAdd (defined : EqualityProof) (left right : Nat)
  /-- A nested defined power combines by multiplication of natural exponents. -/
  | powMul (defined : EqualityProof) (inner outer : Nat)
  /-- A literal is defined and equal to itself. -/
  | constant (value : E)
  /-- Evaluate the addition of two literal field values. -/
  | constantAdd (left right : E)
  /-- Evaluate the multiplication of two literal field values. -/
  | constantMul (left right : E)
  /-- An established operand is defined and equal to itself. -/
  | left (proof : EqualityProof)
  /-- An established right operand is defined and equal to itself. -/
  | right (proof : EqualityProof)
  /-- Select a defined operand of an established left-hand expression. -/
  | operand (index : Nat) (proof : EqualityProof)
  /-- Eliminate the additive zero for a defined term. -/
  | addZero (proof : EqualityProof)
  /-- Eliminate a leading additive zero for a defined term. -/
  | zeroAdd (proof : EqualityProof)
  /-- Eliminate a leading multiplicative identity for a defined term. -/
  | oneMul (proof : EqualityProof)
  /-- Eliminate the multiplicative identity for a defined term. -/
  | mulOne (proof : EqualityProof)
  /-- A defined term multiplied by zero has value zero. -/
  | mulZero (proof : EqualityProof)
  /-- Zero multiplied by a defined term has value zero. -/
  | zeroMul (proof : EqualityProof)
  /-- Two equal defined terms cancel in characteristic two. -/
  | addSelf (proof : EqualityProof)
  /-- An exact frame address is a pure defined value. -/
  | frame (offset : K)
  /-- Raise both sides of a defined equality to the same natural power. -/
  | pow (proof : EqualityProof) (exponent : Nat)
  /-- Evaluate a literal field power. -/
  | constantPow (value : E) (exponent : Nat)
  /-- Transport a successfully read indirect cell along a defined pointer equality. -/
  | load (pointer : EqualityProof) (offset : K) (read : EqualityProof)
  /-- Exact coefficient extraction preserves a defined equality. -/
  | limb (proof : EqualityProof) (index : Fin 3)
  /-- A defined value equality preserves the complete exact root interval. -/
  | roots (proof : EqualityProof) (start count : Nat)
  /-- Evaluate an exact root product at a literal field value. -/
  | constantRoots (value : E) (start count : Nat)
  /-- Extract one exact coefficient of a literal. -/
  | constantLimb (value : E) (index : Fin 3)
  /-- Coefficient extraction distributes over a defined field sum. -/
  | limbAdd (left right : EqualityProof) (index : Fin 3)

/-- Check a finite equality derivation with constant-time access to each established instruction premise. -/
def EqualityProof.checkScoped (premises : Array Equation) (locals : Nat → Option Equation) : EqualityProof → Option Equation
  | .constantRoots value start count =>
    some ⟨.roots (.constant value) start count, .constant (rootProduct value start count)⟩
  | .roots proof start count => do
    let eq ← proof.checkScoped premises locals
    pure ⟨.roots eq.left start count, .roots eq.right start count⟩
  | .loadScale pointer offset defined => do
    guard (offset ≠ 0)
    let equation ← defined.checkScoped premises locals
    let source := Term.load pointer offset
    let scaled := Term.load (.mul pointer (.constant (ofK offset))) 1
    guard (equation.left = source ∨ equation.left = scaled)
    pure ⟨source, scaled⟩
  | .constantLimb value index => some ⟨.limb (.constant value) index, .constant (ofK (value.limb index))⟩
  | .limbAdd first second index => do
    let a ← first.checkScoped premises locals
    let b ← second.checkScoped premises locals
    pure ⟨.limb (.add a.left b.left) index, .add (.limb a.left index) (.limb b.left index)⟩
  | .limb proof index => do
    let eq ← proof.checkScoped premises locals
    pure ⟨.limb eq.left index, .limb eq.right index⟩
  | .reference key => locals key
  | .share key first second => do
    let equation ← first.checkScoped premises locals
    second.checkScoped premises (fun selected => if selected = key then some equation else locals selected)
  | .premise i => premises[i]?
  | .symm proof => do
    let eq ← proof.checkScoped premises locals
    pure ⟨eq.right, eq.left⟩
  | .trans first second => do
    let a ← first.checkScoped premises locals
    let b ← second.checkScoped premises locals
    guard (a.right = b.left)
    pure ⟨a.left, b.right⟩
  | .add first second => do
    let a ← first.checkScoped premises locals
    let b ← second.checkScoped premises locals
    pure ⟨.add a.left b.left, .add a.right b.right⟩
  | .addAssoc first second third => do
    let a ← first.checkScoped premises locals
    let b ← second.checkScoped premises locals
    let c ← third.checkScoped premises locals
    pure ⟨.add (.add a.left b.left) c.left, .add a.left (.add b.left c.left)⟩
  | .addSwap first second third => do
    let a ← first.checkScoped premises locals
    let b ← second.checkScoped premises locals
    let c ← third.checkScoped premises locals
    pure ⟨.add (.add a.left b.left) c.left, .add (.add a.left c.left) b.left⟩
  | .addComm first second => do
    let a ← first.checkScoped premises locals
    let b ← second.checkScoped premises locals
    pure ⟨.add a.left b.left, .add b.left a.left⟩
  | .mul first second => do
    let a ← first.checkScoped premises locals
    let b ← second.checkScoped premises locals
    pure ⟨.mul a.left b.left, .mul a.right b.right⟩
  | .square proof => do
    let eq ← proof.checkScoped premises locals
    pure ⟨.mul eq.left eq.left, .mul eq.right eq.right⟩
  | .mulAssoc first second third => do
    let a ← first.checkScoped premises locals
    let b ← second.checkScoped premises locals
    let c ← third.checkScoped premises locals
    pure ⟨.mul (.mul a.left b.left) c.left, .mul a.left (.mul b.left c.left)⟩
  | .mulComm first second => do
    let a ← first.checkScoped premises locals
    let b ← second.checkScoped premises locals
    pure ⟨.mul a.left b.left, .mul b.left a.left⟩
  | .mulSwap first second third => do
    let a ← first.checkScoped premises locals
    let b ← second.checkScoped premises locals
    let c ← third.checkScoped premises locals
    pure ⟨.mul (.mul a.left b.left) c.left, .mul (.mul a.left c.left) b.left⟩
  | .frameScale offset factor => some ⟨.mul (.frame offset) (.constant (ofK factor)), .frame (offset * factor)⟩
  | .loadFrame offset index defined => do
    let eq ← defined.checkScoped premises locals
    guard (eq.left = .local (offset * index))
    pure ⟨.load (.frame offset) index, .local (offset * index)⟩
  | .powZero defined => do
    let eq ← defined.checkScoped premises locals
    pure ⟨.pow eq.left 0, .constant 1⟩
  | .powOne defined => do
    let eq ← defined.checkScoped premises locals
    pure ⟨.pow eq.left 1, eq.left⟩
  | .powEven defined half => do
    let eq ← defined.checkScoped premises locals
    pure ⟨.pow eq.left (2 * half), .mul (.pow eq.left half) (.pow eq.left half)⟩
  | .powOdd defined half => do
    let eq ← defined.checkScoped premises locals
    pure ⟨.pow eq.left (2 * half + 1), .mul (.pow eq.left (2 * half)) eq.left⟩
  | .powAdd defined m n => do
    let eq ← defined.checkScoped premises locals
    pure ⟨.mul (.pow eq.left m) (.pow eq.left n), .pow eq.left (m + n)⟩
  | .powMul defined inner outer => do
    let eq ← defined.checkScoped premises locals
    pure ⟨.pow (.pow eq.left inner) outer, .pow eq.left (inner * outer)⟩
  | .mulPow first second exponent => do
    let a ← first.checkScoped premises locals
    let b ← second.checkScoped premises locals
    pure ⟨.pow (.mul a.left b.left) exponent, .mul (.pow a.left exponent) (.pow b.left exponent)⟩
  | .constant x => some ⟨.constant x, .constant x⟩
  | .constantAdd x y => some ⟨.add (.constant x) (.constant y), .constant (x + y)⟩
  | .constantMul x y => some ⟨.mul (.constant x) (.constant y), .constant (x * y)⟩
  | .left proof => do
    let eq ← proof.checkScoped premises locals
    pure ⟨eq.left, eq.left⟩
  | .right proof => do
    let eq ← proof.checkScoped premises locals
    pure ⟨eq.right, eq.right⟩

  | .operand index proof => do
    let eq ← proof.checkScoped premises locals
    let part ← eq.left.operand index
    pure ⟨part, part⟩
  | .addZero proof => do
    let eq ← proof.checkScoped premises locals
    pure ⟨.add eq.left (.constant 0), eq.left⟩
  | .zeroAdd proof => do
    let eq ← proof.checkScoped premises locals
    pure ⟨.add (.constant 0) eq.left, eq.left⟩
  | .oneMul proof => do
    let eq ← proof.checkScoped premises locals
    pure ⟨.mul (.constant 1) eq.left, eq.left⟩
  | .mulOne proof => do
    let eq ← proof.checkScoped premises locals
    pure ⟨.mul eq.left (.constant 1), eq.left⟩
  | .mulZero proof => do
    let eq ← proof.checkScoped premises locals
    pure ⟨.mul eq.left (.constant 0), .constant 0⟩
  | .zeroMul proof => do
    let eq ← proof.checkScoped premises locals
    pure ⟨.mul (.constant 0) eq.left, .constant 0⟩
  | .addSelf proof => do
    let eq ← proof.checkScoped premises locals
    pure ⟨.add eq.left eq.left, .constant 0⟩
  | .frame offset => some ⟨.frame offset, .frame offset⟩
  | .pow proof exponent => do
    let eq ← proof.checkScoped premises locals
    pure ⟨.pow eq.left exponent, .pow eq.right exponent⟩
  | .constantPow value exponent => some ⟨.pow (.constant value) exponent, .constant (value ^ exponent)⟩

  | .load pointer offset read => do
    let address ← pointer.checkScoped premises locals
    let cell ← read.checkScoped premises locals
    guard (cell.left = .load address.left offset)
    pure ⟨.load address.left offset, .load address.right offset⟩

/-- A complete equality derivation starts with an empty lexical reference scope. -/
def EqualityProof.checkArray (premises : Array Equation) (proof : EqualityProof) : Option Equation :=
  proof.checkScoped premises (fun _ => none)

/-- Convert the established premise list once before checking the entire finite equality derivation. -/
def EqualityProof.check (premises : List Equation) (proof : EqualityProof) : Option Equation :=
  proof.checkArray premises.toArray

/-- Every accepted equality certificate establishes a defined equality in the identical memory image. -/
theorem EqualityProof.checkScoped_sound (premises : Array Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises.toList, eq.Holds read fp) (proof : EqualityProof)
    (locals : Nat → Option Equation) (localValid : ∀ key eq, locals key = some eq → eq.Holds read fp)
    (result : Equation) (checked : proof.checkScoped premises locals = some result) : result.Holds read fp := by
  induction proof generalizing locals result with
  | constantRoots value start count => cases checked; exact ⟨rootProduct value start count, rfl, rfl⟩
  | roots proof start count ih =>
    have ih := ih locals localValid
    obtain ⟨source, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, left, right⟩ := ih source accepted
    exact ⟨rootProduct value start count, by simp only [Term.eval, left, Option.map_some],
      by simp only [Term.eval, right, Option.map_some]⟩
  | constantLimb value index => cases checked; exact ⟨ofK (value.limb index), rfl, rfl⟩
  | limbAdd left right index ihLeft ihRight =>
    have ihLeft := ihLeft locals localValid
    have ihRight := ihRight locals localValid
    obtain ⟨a, checkedLeft, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, checkedRight, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    obtain ⟨x, readLeft, _⟩ := ihLeft a checkedLeft
    obtain ⟨z, readRight, _⟩ := ihRight b checkedRight
    refine ⟨ofK ((x + z).limb index), ?_, ?_⟩
    · simp only [Term.eval, readLeft, readRight]; rfl
    · simp only [Term.eval, readLeft, readRight]
      exact congrArg some (by rw [limb_add, ofK_add])
  | limb proof index ih =>
    have ih := ih locals localValid
    obtain ⟨source, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, left, right⟩ := ih source accepted
    exact ⟨ofK (value.limb index), by simp only [Term.eval, left, Option.map_some],
      by simp only [Term.eval, right, Option.map_some]⟩
  | reference key => exact localValid key result checked
  | share key first second ihFirst ihSecond =>
    obtain ⟨equation, firstChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
    have firstSound := ihFirst locals localValid equation firstChecked
    apply ihSecond _ _ result tail
    intro selected value found
    split at found
    · cases found; exact firstSound
    · exact localValid selected value found
  | premise i => exact valid result (Array.mem_toList_iff.mpr (Array.mem_of_getElem? checked))
  | symm proof ih =>
    have ih := ih locals localValid
    obtain ⟨eq, heq, hresult⟩ := Option.bind_eq_some_iff.mp checked
    cases hresult
    obtain ⟨x, hl, hr⟩ := ih _ heq
    exact ⟨x, hr, hl⟩
  | trans first second ihFirst ihSecond =>
    have ihFirst := ihFirst locals localValid
    have ihSecond := ihSecond locals localValid
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    have heq : a.right = b.left := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    simp only [guard, heq, ↓reduceIte, pure] at rest
    cases rest
    obtain ⟨x, hxl, hxr⟩ := ihFirst _ ha
    obtain ⟨y, hyl, hyr⟩ := ihSecond _ hb
    have hxy : x = y := Option.some.inj ((heq ▸ hxr).symm.trans hyl)
    exact ⟨x, hxl, hxy ▸ hyr⟩
  | add first second ihFirst ihSecond =>
    have ihFirst := ihFirst locals localValid
    have ihSecond := ihSecond locals localValid
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨x, hxl, hxr⟩ := ihFirst _ ha
    obtain ⟨y, hyl, hyr⟩ := ihSecond _ hb
    exact ⟨x + y, by simp only [Term.eval, hxl, hyl]; rfl,
      by simp only [Term.eval, hxr, hyr]; rfl⟩
  | addAssoc first second third ihFirst ihSecond ihThird =>
    have ihFirst := ihFirst locals localValid
    have ihSecond := ihSecond locals localValid
    have ihThird := ihThird locals localValid
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨c, hc, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    obtain ⟨x, hx, _⟩ := ihFirst a ha
    obtain ⟨y, hy, _⟩ := ihSecond b hb
    obtain ⟨z, hz, _⟩ := ihThird c hc
    refine ⟨(x + y) + z, ?_, ?_⟩
    · simp only [Term.eval, hx, hy, hz]; rfl
    · simp only [Term.eval, hx, hy, hz]
      exact congrArg some (add_assoc x y z).symm
  | addSwap first second third ihFirst ihSecond ihThird =>
    have ihFirst := ihFirst locals localValid
    have ihSecond := ihSecond locals localValid
    have ihThird := ihThird locals localValid
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨c, hc, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    obtain ⟨x, hx, _⟩ := ihFirst a ha
    obtain ⟨y, hy, _⟩ := ihSecond b hb
    obtain ⟨z, hz, _⟩ := ihThird c hc
    refine ⟨(x + y) + z, by simp only [Term.eval, hx, hy, hz]; rfl, ?_⟩
    simp only [Term.eval, hx, hy, hz]
    exact congrArg some (by rw [add_assoc x z y, add_comm z y, ← add_assoc])
  | addComm first second ihFirst ihSecond =>
    have ihFirst := ihFirst locals localValid
    have ihSecond := ihSecond locals localValid
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    obtain ⟨x, hx, _⟩ := ihFirst a ha
    obtain ⟨y, hy, _⟩ := ihSecond b hb
    refine ⟨x + y, by simp only [Term.eval, hx, hy]; rfl, ?_⟩
    simp only [Term.eval, hx, hy]
    exact congrArg some (add_comm y x)
  | mul first second ihFirst ihSecond =>
    have ihFirst := ihFirst locals localValid
    have ihSecond := ihSecond locals localValid
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨x, hxl, hxr⟩ := ihFirst _ ha
    obtain ⟨y, hyl, hyr⟩ := ihSecond _ hb
    exact ⟨x * y, by simp only [Term.eval, hxl, hyl]; rfl,
      by simp only [Term.eval, hxr, hyr]; rfl⟩
  | square proof ih =>
    have ih := ih locals localValid
    obtain ⟨eq, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨x, left, right⟩ := ih eq accepted
    exact ⟨x * x, by simp only [Term.eval, left]; rfl,
      by simp only [Term.eval, right]; rfl⟩
  | mulAssoc first second third ihFirst ihSecond ihThird =>
    have ihFirst := ihFirst locals localValid
    have ihSecond := ihSecond locals localValid
    have ihThird := ihThird locals localValid
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨c, hc, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    obtain ⟨x, hx, _⟩ := ihFirst a ha
    obtain ⟨y, hy, _⟩ := ihSecond b hb
    obtain ⟨z, hz, _⟩ := ihThird c hc
    refine ⟨(x * y) * z, ?_, ?_⟩
    · simp only [Term.eval, hx, hy, hz]; rfl
    · simp only [Term.eval, hx, hy, hz]
      exact congrArg some (mul_assoc x y z).symm
  | mulComm first second ihFirst ihSecond =>
    have ihFirst := ihFirst locals localValid
    have ihSecond := ihSecond locals localValid
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    obtain ⟨x, hx, _⟩ := ihFirst a ha
    obtain ⟨y, hy, _⟩ := ihSecond b hb
    refine ⟨x * y, by simp only [Term.eval, hx, hy]; rfl, ?_⟩
    simp only [Term.eval, hx, hy]
    exact congrArg some (mul_comm y x)
  | mulSwap first second third ihFirst ihSecond ihThird =>
    have ihFirst := ihFirst locals localValid
    have ihSecond := ihSecond locals localValid
    have ihThird := ihThird locals localValid
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨c, hc, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    obtain ⟨x, hx, _⟩ := ihFirst a ha
    obtain ⟨y, hy, _⟩ := ihSecond b hb
    obtain ⟨z, hz, _⟩ := ihThird c hc
    refine ⟨(x * y) * z, by simp only [Term.eval, hx, hy, hz]; rfl, ?_⟩
    simp only [Term.eval, hx, hy, hz]
    exact congrArg some (by rw [mul_assoc x z y, mul_comm z y, ← mul_assoc])
  | frameScale offset factor =>
    cases checked
    refine ⟨ofK (fp * offset * factor), ?_, ?_⟩
    · simp only [Term.eval]
      exact congrArg some (ofK_mul (fp * offset) factor).symm
    · simp only [Term.eval, mul_assoc]
  | loadScale pointer offset defined ih =>
    have ih := ih locals localValid
    obtain ⟨_, nonzeroGuard, tail⟩ := Option.bind_eq_some_iff.mp checked
    have nonzero : offset ≠ 0 := by
      by_contra zero
      simp only [guard, zero, ne_eq, not_true_eq_false, ↓reduceIte] at nonzeroGuard
      contradiction
    obtain ⟨equation, accepted, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, selectedGuard, same⟩ := Option.bind_eq_some_iff.mp tail
    have selected : equation.left = .load pointer offset ∨
        equation.left = .load (.mul pointer (.constant (ofK offset))) 1 := by
      by_contra absent
      simp only [guard, absent, ↓reduceIte] at selectedGuard
      contradiction
    cases same
    obtain ⟨value, accessed, _⟩ := ih equation accepted
    rcases selected with source | scaled
    · rw [source] at accessed
      exact ⟨value, accessed, Term.load_scaled read fp pointer offset value accessed⟩
    · rw [scaled] at accessed
      exact ⟨value, Term.load_unscaled read fp pointer offset value nonzero accessed, accessed⟩
  | loadFrame offset index defined ih =>
    have ih := ih locals localValid
    obtain ⟨eq, accepted, rest⟩ := Option.bind_eq_some_iff.mp checked
    have same : eq.left = .local (offset * index) := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    simp only [guard, same, ↓reduceIte, pure] at rest
    cases rest
    obtain ⟨value, accessed, _⟩ := ih eq accepted
    rw [same] at accessed
    refine ⟨value, ?_, accessed⟩
    have inside : IsInK (ofK (fp * offset)) := (isInK_iff _).mpr ⟨_, rfl⟩
    change ((guard (IsInK (ofK (fp * offset))) : Option Unit) >>=
      fun _ => read ((ofK (fp * offset)).limb 0 * index)) = some value
    simp only [guard, inside, ↓reduceIte, pure]
    change read (fp * offset * index) = some value
    simpa only [Term.eval, mul_assoc] using accessed
  | powZero defined ih =>
    have ih := ih locals localValid
    obtain ⟨eq, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, accessed, _⟩ := ih eq accepted
    exact ⟨1, by simp only [Term.eval, accessed, Option.map_some, pow_zero], rfl⟩
  | powOne defined ih =>
    have ih := ih locals localValid
    obtain ⟨eq, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, accessed, _⟩ := ih eq accepted
    exact ⟨value, by simp only [Term.eval, accessed, Option.map_some, pow_one], accessed⟩
  | powEven defined half ih =>
    have ih := ih locals localValid
    obtain ⟨eq, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, accessed, _⟩ := ih eq accepted
    refine ⟨value ^ (2 * half), by simp only [Term.eval, accessed, Option.map_some], ?_⟩
    simp only [Term.eval, accessed, Option.map_some]
    exact congrArg some (by rw [two_mul, pow_add])
  | powOdd defined half ih =>
    have ih := ih locals localValid
    obtain ⟨eq, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, accessed, _⟩ := ih eq accepted
    refine ⟨value ^ (2 * half + 1), by simp only [Term.eval, accessed, Option.map_some], ?_⟩
    simp only [Term.eval, accessed, Option.map_some]
    exact congrArg some (pow_succ value (2 * half)).symm
  | powAdd defined m n ih =>
    have ih := ih locals localValid
    obtain ⟨eq, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, accessed, _⟩ := ih eq accepted
    refine ⟨value ^ (m + n), ?_, ?_⟩
    · simp only [Term.eval, accessed, Option.map_some]
      exact congrArg some (pow_add value m n).symm
    · simp only [Term.eval, accessed, Option.map_some]
  | powMul defined inner outer ih =>
    have ih := ih locals localValid
    obtain ⟨eq, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, accessed, _⟩ := ih eq accepted
    refine ⟨value ^ (inner * outer), ?_, ?_⟩
    · simp only [Term.eval, accessed, Option.map_some]
      exact congrArg some (pow_mul value inner outer).symm
    · simp only [Term.eval, accessed, Option.map_some]
  | mulPow first second exponent ihFirst ihSecond =>
    have ihFirst := ihFirst locals localValid
    have ihSecond := ihSecond locals localValid
    obtain ⟨a, firstChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, secondChecked, same⟩ := Option.bind_eq_some_iff.mp tail
    cases same
    obtain ⟨x, hx, _⟩ := ihFirst a firstChecked
    obtain ⟨y, hy, _⟩ := ihSecond b secondChecked
    refine ⟨(x * y) ^ exponent, ?_, ?_⟩
    · simp only [Term.eval, hx, hy]
      rfl
    · simp only [Term.eval, hx, hy, Option.map_some]
      exact congrArg some (mul_pow x y exponent).symm
  | constant x => cases checked; exact ⟨x, rfl, rfl⟩
  | constantAdd x y => cases checked; exact ⟨x + y, rfl, rfl⟩
  | constantMul x y => cases checked; exact ⟨x * y, rfl, rfl⟩
  | left proof ih =>
    have ih := ih locals localValid
    obtain ⟨eq, heq, hresult⟩ := Option.bind_eq_some_iff.mp checked
    cases hresult
    obtain ⟨x, hl, _⟩ := ih _ heq
    exact ⟨x, hl, hl⟩
  | right proof ih =>
    have ih := ih locals localValid
    obtain ⟨eq, heq, hresult⟩ := Option.bind_eq_some_iff.mp checked
    cases hresult
    obtain ⟨x, _, hr⟩ := ih _ heq
    exact ⟨x, hr, hr⟩

  | operand index proof ih =>
    have ih := ih locals localValid
    obtain ⟨eq, checkedEq, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨part, selected, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    obtain ⟨value, defined, _⟩ := ih eq checkedEq
    obtain ⟨x, hx⟩ := Term.operand_defined read fp eq.left part index value defined selected
    exact ⟨x, hx, hx⟩
  | addZero proof ih =>
    have ih := ih locals localValid
    obtain ⟨eq, checkedEq, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, defined, _⟩ := ih eq checkedEq
    refine ⟨value, ?_, defined⟩
    simp only [Term.eval, defined]
    exact congrArg some (add_zero value)
  | zeroAdd proof ih =>
    have ih := ih locals localValid
    obtain ⟨eq, checkedEq, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, defined, _⟩ := ih eq checkedEq
    refine ⟨value, ?_, defined⟩
    simp only [Term.eval, defined]
    exact congrArg some (zero_add value)
  | oneMul proof ih =>
    have ih := ih locals localValid
    obtain ⟨eq, checkedEq, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, defined, _⟩ := ih eq checkedEq
    refine ⟨value, ?_, defined⟩
    simp only [Term.eval, defined]
    exact congrArg some (one_mul value)
  | mulOne proof ih =>
    have ih := ih locals localValid
    obtain ⟨eq, checkedEq, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, defined, _⟩ := ih eq checkedEq
    refine ⟨value, ?_, defined⟩
    simp only [Term.eval, defined]
    exact congrArg some (mul_one value)
  | mulZero proof ih =>
    have ih := ih locals localValid
    obtain ⟨eq, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, accessed, _⟩ := ih eq accepted
    refine ⟨0, ?_, rfl⟩
    simp only [Term.eval, accessed]
    exact congrArg some (mul_zero value)
  | zeroMul proof ih =>
    have ih := ih locals localValid
    obtain ⟨eq, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, accessed, _⟩ := ih eq accepted
    refine ⟨0, ?_, rfl⟩
    simp only [Term.eval, accessed]
    exact congrArg some (zero_mul value)
  | addSelf proof ih =>
    have ih := ih locals localValid
    obtain ⟨eq, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, accessed, _⟩ := ih eq accepted
    refine ⟨0, ?_, rfl⟩
    simp only [Term.eval, accessed]
    exact congrArg some (CharTwo.add_self_eq_zero value)
  | frame offset => cases checked; exact ⟨ofK (fp * offset), rfl, rfl⟩
  | pow proof exponent ih =>
    have ih := ih locals localValid
    obtain ⟨eq, checkedEq, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    obtain ⟨value, left, right⟩ := ih eq checkedEq
    exact ⟨value ^ exponent, by simp only [Term.eval, left]; rfl, by simp only [Term.eval, right]; rfl⟩
  | constantPow value exponent => cases checked; exact ⟨value ^ exponent, rfl, rfl⟩

  | load pointer offset readProof ihPointer ihRead =>
    have ihPointer := ihPointer locals localValid
    have ihRead := ihRead locals localValid
    obtain ⟨address, checkedAddress, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨cell, checkedCell, rest⟩ := Option.bind_eq_some_iff.mp rest
    have sameLeft : cell.left = .load address.left offset := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    simp only [guard, sameLeft, ↓reduceIte, pure] at rest
    cases rest
    obtain ⟨p, left, right⟩ := ihPointer address checkedAddress
    obtain ⟨value, cellRead, _⟩ := ihRead cell checkedCell
    rw [sameLeft] at cellRead
    refine ⟨value, cellRead, ?_⟩
    simpa only [Term.eval, left, right] using cellRead

/-- Every closed equality certificate establishes its exact endpoints from original instruction premises. -/
theorem EqualityProof.checkArray_sound (premises : Array Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises.toList, eq.Holds read fp) (proof : EqualityProof) (result : Equation)
    (checked : proof.checkArray premises = some result) : result.Holds read fp := by
  exact proof.checkScoped_sound premises read fp valid (fun _ => none)
    (by intro key eq impossible; cases impossible) result checked

/-- Every accepted equality certificate establishes a defined equality in the identical memory image. -/
theorem EqualityProof.check_sound (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (proof : EqualityProof) (result : Equation)
    (checked : proof.check premises = some result) : result.Holds read fp := by
  exact proof.checkArray_sound premises.toArray read fp (by simpa only [List.toList_toArray] using valid) result checked

/-- Extract the directly asserted field equality of an arithmetic or cell-dereference instruction. -/
def instructionEquation : Instr → Option Equation
  | .xor a b c => some ⟨.local c, .add (.local a) (.local b)⟩
  | .mulNative a b c => some ⟨.local c, .mul (.local a) (.local b)⟩
  | .setConstant offset value => some ⟨.local offset, .constant value⟩
  | .deref a b c .cell => some ⟨.load (.local a) b, .local c⟩
  | _ => none

/-- Executing a supported instruction establishes its extracted equality, including successful reads. -/
theorem instructionEquation_sound (read : K → Option E) (r next : Regs K) (ins : Instr)
    (eq : Equation) (extracted : instructionEquation ins = some eq)
    (execution : executeWith read r ins = some next) : eq.Holds read r.fp := by
  cases ins with
  | xor a b c =>
    cases extracted
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp execution
    obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨z, hz, rest⟩ := Option.bind_eq_some_iff.mp rest
    have heq : z = x + y := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    exact ⟨z, hz, by simp only [Term.eval, hx, hy]; exact congrArg some heq.symm⟩
  | mulNative a b c =>
    cases extracted
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp execution
    obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨z, hz, rest⟩ := Option.bind_eq_some_iff.mp rest
    have heq : z = x * y := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    exact ⟨z, hz, by simp only [Term.eval, hx, hy]; exact congrArg some heq.symm⟩
  | setConstant offset value =>
    cases extracted
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp execution
    have heq : x = value := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    exact ⟨value, heq ▸ hx, rfl⟩
  | deref a b c mode =>
    cases mode with
    | pc | fp => cases extracted
    | cell =>
      cases extracted
      obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp execution
      have hk : IsInK p := by
        by_contra h
        simp only [guard, h, ↓reduceIte] at rest
        contradiction
      simp only [guard, hk, ↓reduceIte] at rest
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp rest
      have heq : y = x := by
        by_contra h
        simp only [derefSource, h, ↓reduceIte] at rest
        contradiction
      refine ⟨x, ?_, hx⟩
      simp only [Term.eval, hp]
      change ((guard (IsInK p) : Option Unit) >>= fun _ => read (p.limb 0 * b)) = some x
      have hg : (guard (IsInK p) : Option Unit) = some () := by
        simp only [guard, hk, ↓reduceIte, pure]
      rw [hg]
      exact heq ▸ hy
  | jump => cases extracted
  | keccak => cases extracted

end LeanVmSecurity.Recursion.Translation.Dsl

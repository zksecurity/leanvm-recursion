/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Expressions
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Division
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Inequality
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Validator

/-! Computable checks for exact scalar and buffer bindings under executed instruction equalities. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A value equality either compares pure runs or supplies a scalar equality derivation. -/
inductive ValueEvidence where
  /-- Exact stack runs and constant arrays need no memory premise. -/
  | pure
  /-- Scalar values and heap bases need an established, defined field equality. -/
  | scalar (proof : EqualityProof)

/-- Compare exact source values without demanding unused buffer cells. -/
def ValueTerm.checkEq (premises : List Equation) (left right : ValueTerm) (evidence : ValueEvidence) : Bool :=
  match left, right, evidence with
  | .buffer a n, .buffer b m, .pure => decide (a = b ∧ n = m)
  | .array xs, .array ys, .pure => decide (xs = ys)
  | .scalar a, .scalar b, .scalar proof =>
    match proof.check premises with
    | some eq => decide (eq.left = a ∧ eq.right = b)
    | none => false
  | .heapRun a n, .heapRun b m, .scalar proof =>
    match proof.check premises with
    | some eq => decide (n = m ∧ eq.left = a ∧ eq.right = b)
    | none => false
  | _, _, _ => false

/-- Accepted value equality supplies identical defined values at the exact physical locations. -/
theorem ValueTerm.checkEq_sound (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (left right : ValueTerm) (evidence : ValueEvidence)
    (checked : left.checkEq premises right evidence = true) :
    ∃ value, left.eval read fp = some value ∧ right.eval read fp = some value := by
  cases left <;> cases right <;> cases evidence <;> try cases checked
  case buffer.buffer.pure a n b m =>
    simp only [checkEq, decide_eq_true_eq] at checked
    rcases checked with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl⟩
  case array.array.pure xs ys =>
    simp only [checkEq, decide_eq_true_eq] at checked
    subst ys
    exact ⟨_, rfl, rfl⟩
  case scalar.scalar.scalar a b proof =>
    cases hp : proof.check premises with
    | none => simp only [checkEq, hp] at checked; contradiction
    | some eq =>
      simp only [checkEq, hp, decide_eq_true_eq] at checked
      obtain ⟨x, hx, hy⟩ := proof.check_sound premises read fp valid eq hp
      have ha : a.eval read fp = some x := checked.1 ▸ hx
      have hb : b.eval read fp = some x := checked.2 ▸ hy
      exact ⟨.scalar x, congrArg (Option.map Value.scalar) ha, congrArg (Option.map Value.scalar) hb⟩
  case heapRun.heapRun.scalar a n b m proof =>
    cases hp : proof.check premises with
    | none => simp only [checkEq, hp] at checked; contradiction
    | some eq =>
      simp only [checkEq, hp, decide_eq_true_eq] at checked
      obtain ⟨x, hx, hy⟩ := proof.check_sound premises read fp valid eq hp
      rcases checked with ⟨rfl, ha, hb⟩
      have ha' : a.eval read fp = some x := ha ▸ hx
      have hb' : b.eval read fp = some x := hb ▸ hy
      exact ⟨.heapRun x n, congrArg (Option.map (fun x => Value.heapRun x n)) ha',
        congrArg (Option.map (fun x => Value.heapRun x n)) hb'⟩

/-- The source advice intrinsics evaluate their arguments but assert nothing about hinted contents. -/
def adviceNames : List String := ["hint_decompose_bits", "hint_decompose_bits_exponent",
  "hint_decompose_digits_exponent", "hint_windows_exponent", "hint_f192_limbs"]

/-- Evaluate all advice arguments without reading the contents of destination buffers. -/
def checkAdviceArguments (ast : Ast) (map : FrameMap) (premises : List Equation) :
    List Expr → List ValueEvidence → Bool
  | [], [] => true
  | e :: es, evidence :: rest => match map.encode ast e with
    | some term => term.checkEq premises term evidence && checkAdviceArguments ast map premises es rest
    | none => false
  | _, _ => false

/-- Checked advice arguments supply the source argument judgment with no eager region reads. -/
theorem checkAdviceArguments_sound (ast : Ast) (map : FrameMap) (premises : List Equation)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (args : List Expr) (evidence : List ValueEvidence)
    (checked : checkAdviceArguments ast map premises args evidence = true) : ∃ values, Args ast read env args values := by
  induction args generalizing evidence with
  | nil => exact ⟨[], .nil⟩
  | cons e es ih =>
    cases evidence with
    | nil => cases checked
    | cons head rest =>
      cases encoded : map.encode ast e with
      | none => simp only [checkAdviceArguments, encoded] at checked; contradiction
      | some term =>
        simp only [checkAdviceArguments, encoded, Bool.and_eq_true] at checked
        obtain ⟨value, evaluated, _⟩ := term.checkEq_sound premises read fp valid term head checked.1
        obtain ⟨values, tail⟩ := ih rest checked.2
        exact ⟨value :: values, .cons (map.encode_sound ast env read fp represented e term value encoded evaluated) tail⟩

/-- A let certificate fixes its destination location and independent integer reading. -/
def checkBinding (ast : Ast) (map : FrameMap) (premises : List Equation)
    (e : Expr) (binding : Compiler.FrameBinding) (evidence : ValueEvidence) : Bool :=
  match map.encode ast e with
  | none => false
  | some source => decide (binding.integer = map.integer ast e) &&
      source.checkEq premises binding.location.term evidence

/-- Initialized scalar or alias bindings preserve exact frame and integer interpretations. -/
theorem checkBinding_sound (ast : Ast) (map : FrameMap) (premises : List Equation)
    (read : K → Option E) (fp : K) (env : Env) (represents : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (line : Nat) (name : String)
    (e : Expr) (binding : Compiler.FrameBinding) (evidence : ValueEvidence)
    (notList : ∀ es, e ≠ .listLit es) (checked : checkBinding ast map premises e binding evidence = true) :
    ∃ next, Statement ast read env (.let_ line name e) (.next next) ∧
      FrameMap.Represents ((name, binding) :: map) next read fp := by
  cases he : map.encode ast e with
  | none => simp only [checkBinding, he] at checked; contradiction
  | some source =>
    simp only [checkBinding, he, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨value, hs, hd⟩ := source.checkEq_sound premises read fp valid binding.location.term evidence checked.2
    have runtime := map.encode_sound ast env read fp represents e source value he hs
    have same := binding.total_value read fp value (binding.location.term_sound read fp ▸ hd)
    have hint := checked.1.trans (map.integer_sound ast e env read fp represents)
    refine ⟨bind env name value binding.integer, ?_, represents.bind name binding value same⟩
    rw [hint]
    exact .let_ notList runtime

/-- A scalar assertion compares the exact encodings of both source operands. -/
def checkFrameAssertion (ast : Ast) (map : FrameMap) (premises : List Equation)
    (a b : Expr) (proof : EqualityProof) : Bool :=
  match map.encode ast a, map.encode ast b with
  | some (.scalar left), some (.scalar right) =>
    (ValueTerm.scalar left).checkEq premises (.scalar right) (.scalar proof)
  | _, _ => false

/-- Accepted frame-aware equality assertions execute successfully on the identical image. -/
theorem checkFrameAssertion_sound (ast : Ast) (map : FrameMap) (premises : List Equation)
    (read : K → Option E) (fp : K) (env : Env) (represents : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (line : Nat) (a b : Expr) (proof : EqualityProof)
    (checked : checkFrameAssertion ast map premises a b proof = true) :
    Statement ast read env (.assertEq line a b) (.next env) := by
  cases ha : map.encode ast a <;> try (simp only [checkFrameAssertion, ha] at checked; contradiction)
  rename_i left
  cases left <;> try (simp only [checkFrameAssertion, ha] at checked; contradiction)
  rename_i left
  cases hb : map.encode ast b <;> try (simp only [checkFrameAssertion, ha, hb] at checked; contradiction)
  rename_i right
  cases right <;> try (simp only [checkFrameAssertion, ha, hb] at checked; contradiction)
  rename_i right
  simp only [checkFrameAssertion, ha, hb] at checked
  obtain ⟨value, hl, hr⟩ := ValueTerm.checkEq_sound premises read fp valid (.scalar left) (.scalar right)
    (.scalar proof) checked
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact .assertEq (map.encode_sound ast env read fp represents a _ _ ha (congrArg (Option.map Value.scalar) hx))
    (map.encode_sound ast env read fp represents b _ _ hb hr) rfl

/-- Encode only writable stack cells and heap products, rejecting constant-array destinations. -/
def encodeStore (ast : Ast) (map : FrameMap) (base idx : Expr) : Option Term := do
  match ← map.encode ast base with
  | .buffer offset size =>
    let k ← map.integer ast idx
    guard (k < size)
    pure (.local (offset * gpow k))
  | .bufferAt frame offset size =>
    let k ← map.integer ast idx
    guard (k < size)
    pure (.load frame (offset * gpow k))
  | .scalar pointer =>
    let .scalar index ← map.encode ast idx | none
    pure (.load (.mul pointer index) 1)
  | _ => none

/-- A readable encoded store address supplies exactly the source store's access premises. -/
theorem encodeStore_sound (ast : Ast) (map : FrameMap) (read : K → Option E) (fp : K)
    (env : Env) (represents : map.Represents env read fp) (line : Nat) (base idx e : Expr)
    (term : Term) (x : E) (encoded : encodeStore ast map base idx = some term)
    (accessed : term.eval read fp = some x) (value : Eval ast read env e (.scalar x)) :
    Statement ast read env (.store line base idx e) (.next env) := by
  obtain ⟨baseTerm, hb, rest⟩ := Option.bind_eq_some_iff.mp encoded
  cases baseTerm with
  | buffer offset size =>
    obtain ⟨k, hk, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨bound, rest⟩ := guard_some rest
    cases rest
    apply Statement.storeStack value (map.encode_sound ast env read fp represents base _ _ hb rfl)
      ((map.integer_sound ast idx env read fp represents) ▸ hk) bound
    simpa only [Term.eval, mul_assoc] using accessed
  | bufferAt frame offset size =>
    obtain ⟨k, hk, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨bound, rest⟩ := guard_some rest
    cases rest
    obtain ⟨pointer, pointerRead, remaining⟩ := Option.bind_eq_some_iff.mp accessed
    obtain ⟨inside, stored⟩ := guard_some remaining
    have baseEval : (ValueTerm.bufferAt frame offset size).eval read fp =
        some (.buffer (pointer.limb 0 * offset) size) := by
      rw [ValueTerm.eval, Compiler.resolveFrame_of read fp frame pointer pointerRead inside]
      rfl
    apply Statement.storeStack value (map.encode_sound ast env read fp represents base _ _ hb baseEval)
      ((map.integer_sound ast idx env read fp represents) ▸ hk) bound
    simpa only [mul_assoc] using stored
  | scalar pointer =>
    obtain ⟨indexTerm, hi, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases indexTerm with
    | scalar index =>
      cases rest
      obtain ⟨product, hp, rest⟩ := Option.bind_eq_some_iff.mp accessed
      obtain ⟨inside, accessed⟩ := guard_some rest
      obtain ⟨p, hpointer, rest⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨i, hindex, same⟩ := Option.bind_eq_some_iff.mp rest
      cases same
      apply Statement.storeHeap value
        (map.encode_sound ast env read fp represents base _ _ hb (congrArg (Option.map Value.scalar) hpointer))
        (map.encode_sound ast env read fp represents idx _ _ hi (congrArg (Option.map Value.scalar) hindex)) inside
      simpa only [mul_one] using accessed
    | buffer | bufferAt | heapRun | array => cases rest
  | heapRun | array => cases rest

/-- Check the stored value against the exact writable address read by the instruction relation. -/
def checkFrameStore (ast : Ast) (map : FrameMap) (premises : List Equation)
    (base idx e : Expr) (proof : EqualityProof) : Bool :=
  match encodeStore ast map base idx, map.encode ast e with
  | some address, some (.scalar value) =>
    (ValueTerm.scalar address).checkEq premises (.scalar value) (.scalar proof)
  | _, _ => false

/-- Accepted stores constrain the actual memory cell and preserve the exact source environment. -/
theorem checkFrameStore_sound (ast : Ast) (map : FrameMap) (premises : List Equation)
    (read : K → Option E) (fp : K) (env : Env) (represents : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (line : Nat) (base idx e : Expr) (proof : EqualityProof)
    (checked : checkFrameStore ast map premises base idx e proof = true) :
    Statement ast read env (.store line base idx e) (.next env) := by
  cases ha : encodeStore ast map base idx with
  | none => simp only [checkFrameStore, ha] at checked; contradiction
  | some address =>
    cases he : map.encode ast e with
    | none => simp only [checkFrameStore, ha, he] at checked; contradiction
    | some value =>
      cases value <;> try (simp only [checkFrameStore, ha, he] at checked; contradiction)
      rename_i value
      simp only [checkFrameStore, ha, he] at checked
      obtain ⟨v, hl, hr⟩ := ValueTerm.checkEq_sound premises read fp valid (.scalar address) (.scalar value)
        (.scalar proof) checked
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact encodeStore_sound ast map read fp env represents line base idx e address x ha hx
        (map.encode_sound ast env read fp represents e _ _ he hr)

/-- Check every initialized buffer word against its exact destination cell. -/
def checkInitializers (ast : Ast) (map : FrameMap) (premises : List Equation) :
    K → List Expr → List EqualityProof → Bool
  | _, [], [] => true
  | offset, e :: es, proof :: proofs =>
    match map.encode ast e with
    | some (.scalar value) =>
      (ValueTerm.scalar (.local offset)).checkEq premises (.scalar value) (.scalar proof) &&
        checkInitializers ast map premises (offset * g) es proofs
    | _ => false
  | _, _, _ => false

/-- A head cell and a consecutive stored tail constitute the complete physical run. -/
theorem Stores.cons {read : K → Option E} {base : K} {x : E} {xs : List E}
    (head : read base = some x) (tail : Stores read (base * g) xs) : Stores read base (x :: xs) := by
  intro i value found
  cases i with
  | zero =>
    cases found
    simpa only [pow_zero, mul_one] using head
  | succ i =>
    have next := tail i value found
    simpa only [gpow_succ, mul_assoc] using next

/-- Accepted initialization proves scalar evaluation, exact width and every physical store. -/
theorem checkInitializers_sound (ast : Ast) (map : FrameMap) (premises : List Equation)
    (read : K → Option E) (fp : K) (env : Env) (represents : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (es : List Expr) (proofs : List EqualityProof)
    (offset : K) (checked : checkInitializers ast map premises offset es proofs = true) :
    ∃ xs, Scalars ast read env es xs ∧ xs.length = es.length ∧ Stores read (fp * offset) xs := by
  induction es generalizing proofs offset with
  | nil =>
    cases proofs <;> try cases checked
    exact ⟨[], .nil, rfl, by intro i value found; cases found⟩
  | cons e es ih =>
    cases proofs with
    | nil => cases checked
    | cons proof proofs =>
      cases he : map.encode ast e with
      | none => simp only [checkInitializers, he] at checked; contradiction
      | some value =>
        cases value <;> try (simp only [checkInitializers, he] at checked; contradiction)
        rename_i value
        simp only [checkInitializers, he, Bool.and_eq_true] at checked
        obtain ⟨v, hl, hr⟩ := ValueTerm.checkEq_sound premises read fp valid (.scalar (.local offset))
          (.scalar value) (.scalar proof) checked.1
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hl
        obtain ⟨xs, scalars, width, stored⟩ := ih proofs (offset * g) checked.2
        refine ⟨x :: xs, .cons (map.encode_sound ast env read fp represents e _ _ he hr) scalars,
          congrArg Nat.succ width, ?_⟩
        apply Stores.cons hx
        simpa only [mul_assoc] using stored

/-- A source-step certificate fixes exact allocation offsets or checks a value derivation. -/
inductive FrameClause where
  /-- Allocate an unused or later-constrained physical stack run. -/
  | stack (offset : Nat)
  /-- Bind a static heap allocation's advised pointer cell. -/
  | heap (offset : Nat)
  /-- Allocate an advised heap pointer after checking the actually evaluated dynamic size. -/
  | heapDynamic (offset : Nat) (size : ValueEvidence)
  /-- Bind a scalar hint at its exact frame cell. -/
  | hint (offset : Nat)
  /-- Bind arbitrary scalar advice after checking every computed hint argument. -/
  | hintLog (offset : Nat) (arguments : List ValueEvidence)
  /-- Evaluate an advice destination without asserting anything about its hinted contents. -/
  | advice (evidence : ValueEvidence)
  /-- Evaluate every argument of a source advice intrinsic without assuming advice correctness. -/
  | hintCall (arguments : List ValueEvidence)
  /-- Bind a defined value or physical alias at its compiler location. -/
  | binding (destination : Compiler.FrameBinding) (evidence : ValueEvidence)
  /-- Bind a source quotient using its multiplication constraint and nonzero denominator evidence. -/
  | division (destination : Compiler.FrameBinding) (multiplication : EqualityProof) (nonzero : NonzeroProof)
  /-- Prove a scalar source equality. -/
  | assertion (proof : EqualityProof)
  /-- Prove a source inequality from its actual nonzero sum. -/
  | inequality (proof : NonzeroProof)
  /-- Prove a write to an actual stack or heap cell. -/
  | store (proof : EqualityProof)
  /-- Allocate and constrain an initialized stack list at its exact frame run. -/
  | initialized (offset : Nat) (proofs : List EqualityProof)

/-- Check one source operation and compute its exact successor frame map. -/
def checkFrameStep (ast : Ast) (map : FrameMap) (premises : List Equation) (stmt : Stmt) :
    FrameClause → Option FrameMap
  | .stack offset => match stmt with
    | .let_ _ name (.stackBuf size) => some (stackAllocation map name offset size)
    | _ => none
  | .heap offset => match stmt with
    | .let_ _ name (.heapBuf _) => some (heapAllocation map name (.scalar offset))
    | _ => none
  | .heapDynamic offset evidence => match stmt with
    | .let_ _ name (.heapBufDyn e) => do
      let .scalar size ← map.encode ast e | none
      guard ((ValueTerm.scalar size).checkEq premises (.scalar size) evidence)
      pure (heapAllocation map name (.scalar offset))
    | _ => none
  | .hint offset => match stmt with
    | .letHintWitness _ name _ => some ((name, ⟨none, .scalar offset⟩) :: map)
    | _ => none
  | .hintLog offset evidence => match stmt with
    | .let_ _ name (.call intrinsic args) => do
      guard (intrinsic = "hint_log2_ceil")
      guard (checkAdviceArguments ast map premises args evidence)
      pure ((name, ⟨none, .scalar offset⟩) :: map)
    | _ => none
  | .advice evidence => match stmt with
    | .hintWitness _ destination _ => do
      let value ← map.encode ast destination
      guard (value.checkEq premises value evidence)
      pure map
    | _ => none
  | .hintCall evidence => match stmt with
    | .call _ name args => do
      guard (name ∈ adviceNames)
      guard (checkAdviceArguments ast map premises args evidence)
      pure map
    | _ => none
  | .division destination multiplication nonzero => match stmt with
    | .let_ _ name (.fieldDiv a b) => do
      let _ ← Division.check ast map premises a b destination multiplication nonzero
      pure ((name, destination) :: map)
    | _ => none
  | .binding destination evidence => match stmt with
    | .let_ _ name e => do
      guard (checkBinding ast map premises e destination evidence)
      pure ((name, destination) :: map)
    | _ => none
  | .initialized offset proofs => match stmt with
    | .let_ _ name (.listLit values) => do
      guard (checkInitializers ast map premises (gpow offset) values proofs)
      pure (stackAllocation map name offset values.length)
    | _ => none
  | .store proof => match stmt with
    | .store _ base idx e => do
      guard (checkFrameStore ast map premises base idx e proof)
      pure map
    | _ => none
  | .assertion proof => match stmt with
    | .assertEq _ a b => do
      guard (checkFrameAssertion ast map premises a b proof)
      pure map
    | _ => none

  | .inequality proof => match stmt with
    | .assertNe _ a b => do
      let _ ← Inequality.check ast map premises a b proof
      pure map
    | _ => none

/-- A defined expression encoding excludes initialized lists, which require a store certificate. -/
theorem FrameMap.encode_notList {map : FrameMap} {ast : Ast} {e : Expr} {term : ValueTerm}
    (encoded : map.encode ast e = some term) : ∀ es, e ≠ .listLit es := by
  intro es h
  subst e
  cases encoded

/-- Accepted step checking constructs a source step preserving all exact locations and static readings. -/
theorem checkFrameStep_sound (ast : Ast) (map : FrameMap) (premises : List Equation)
    (read : K → Option E) (fp : K) (env : Env) (represents : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (stmt : Stmt) (clause : FrameClause) (result : FrameMap)
    (checked : checkFrameStep ast map premises stmt clause = some result) :
    ∃ next, Statement ast read env stmt (.next next) ∧ result.Represents next read fp := by
  cases clause with
  | stack offset =>
    cases stmt <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i line name e
    cases e <;> try (simp only [checkFrameStep] at checked; contradiction)
    simp only [checkFrameStep] at checked
    cases checked
    exact stackAllocation_sound ast read fp map env represents _ _ _ _
  | heap offset =>
    cases stmt <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i line name e
    cases e <;> try (simp only [checkFrameStep] at checked; contradiction)
    simp only [checkFrameStep] at checked
    cases checked
    exact heapAllocation_sound ast read fp map env represents _ _ _ _
  | heapDynamic offset evidence =>
    cases stmt <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i line name e
    cases e <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i sizeExpr
    obtain ⟨size, encoded, rest⟩ := Option.bind_eq_some_iff.mp checked
    cases size with
    | buffer | bufferAt | heapRun | array => cases rest
    | scalar size =>
      obtain ⟨accepted, same⟩ := guard_some rest
      cases same
      obtain ⟨value, defined, _⟩ := ValueTerm.checkEq_sound premises read fp valid (.scalar size) (.scalar size) evidence accepted
      obtain ⟨sizeValue, sizeRead, rfl⟩ := Option.map_eq_some_iff.mp defined
      have sizeEval := map.encode_sound ast env read fp represents sizeExpr (.scalar size) (.scalar sizeValue)
        encoded (congrArg (Option.map Value.scalar) sizeRead)
      let pointer := (read (fp * gpow offset)).getD 0
      refine ⟨bind env name (.scalar pointer) none, .let_ (by intro es impossible; cases impossible) (.heapDyn sizeEval), ?_⟩
      apply represents.bind name ⟨none, .scalar offset⟩ (.scalar pointer)
      cases accessed : read (fp * gpow offset) <;>
        simp only [Compiler.FrameBinding.total, Compiler.Location.eval, Compiler.Location.defaultValue,
          accessed, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, pointer]
  | hint offset =>
    cases stmt <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i line name stream
    simp only [checkFrameStep] at checked
    cases checked
    let value := (read (fp * gpow offset)).getD 0
    refine ⟨bind env name (.scalar value) none, .letHint, ?_⟩
    apply represents.bind name ⟨none, .scalar offset⟩ (.scalar value)
    cases h : read (fp * gpow offset) <;>
      simp only [Compiler.FrameBinding.total, Compiler.Location.eval, Compiler.Location.defaultValue, h, Option.map_none,
        Option.map_some, Option.getD_none, Option.getD_some, value]
  | hintLog offset evidence =>
    cases stmt <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i line name expression
    cases expression <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i intrinsic args
    obtain ⟨rfl, tail⟩ := guard_some checked
    obtain ⟨arguments, same⟩ := guard_some tail
    cases same
    obtain ⟨values, evaluated⟩ := checkAdviceArguments_sound ast map premises read fp env represents valid args evidence arguments
    let value := (read (fp * gpow offset)).getD 0
    refine ⟨bind env name (.scalar value) none, .let_ (by intro es impossible; cases impossible) (.hintLog evaluated), ?_⟩
    apply represents.bind name ⟨none, .scalar offset⟩ (.scalar value)
    cases h : read (fp * gpow offset) <;>
      simp only [Compiler.FrameBinding.total, Compiler.Location.eval, Compiler.Location.defaultValue, h,
        Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, value]
  | advice evidence =>
    cases stmt <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i line destination stream
    simp only [checkFrameStep] at checked
    obtain ⟨term, encoded, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨accepted, same⟩ := guard_some rest
    cases same
    obtain ⟨value, defined, _⟩ := ValueTerm.checkEq_sound premises read fp valid term term evidence accepted
    exact ⟨env, .hint (map.encode_sound ast env read fp represents destination term value encoded defined), represents⟩
  | hintCall evidence =>
    cases stmt <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i line name args
    obtain ⟨advice, rest⟩ := guard_some checked
    obtain ⟨arguments, same⟩ := guard_some rest
    cases same
    obtain ⟨values, evaluated⟩ := checkAdviceArguments_sound ast map premises read fp env represents valid args evidence arguments
    have intrinsic : Intrinsic read name values := by
      simp only [adviceNames, List.mem_cons, List.not_mem_nil, or_false] at advice
      rcases advice with rfl | rfl | rfl | rfl | rfl <;> trivial
    exact ⟨env, .intrinsic evaluated intrinsic, represents⟩
  | division destination multiplication nonzero =>
    cases stmt <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i line name e
    cases e <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i a b
    obtain ⟨selected, divisionChecked, same⟩ := Option.bind_eq_some_iff.mp checked
    cases selected
    cases same
    exact Division.check_sound ast map premises a b destination multiplication nonzero read fp env represents valid line name divisionChecked
  | binding destination evidence =>
    cases stmt <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i line name e
    simp only [checkFrameStep] at checked
    have accepted := (guard_some checked).1
    have same := (guard_some checked).2
    cases same
    have notList : ∀ es, e ≠ .listLit es := by
      cases he : map.encode ast e with
      | none => simp only [checkBinding, he] at accepted; contradiction
      | some source => exact FrameMap.encode_notList he
    exact checkBinding_sound ast map premises read fp env represents valid line name e destination evidence notList accepted
  | assertion proof =>
    cases stmt <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i line a b
    simp only [checkFrameStep] at checked
    obtain ⟨accepted, same⟩ := guard_some checked
    cases same
    exact ⟨env, checkFrameAssertion_sound ast map premises read fp env represents valid line a b proof accepted, represents⟩

  | inequality proof =>
    cases stmt <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i line a b
    obtain ⟨operands, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    exact ⟨env, Inequality.check_sound ast map premises a b proof operands accepted read fp env represents valid line, represents⟩

  | store proof =>
    cases stmt <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i line base idx e
    simp only [checkFrameStep] at checked
    obtain ⟨accepted, same⟩ := guard_some checked
    cases same
    exact ⟨env, checkFrameStore_sound ast map premises read fp env represents valid line base idx e proof accepted, represents⟩

  | initialized offset proofs =>
    cases stmt <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i line name e
    cases e <;> try (simp only [checkFrameStep] at checked; contradiction)
    rename_i values
    simp only [checkFrameStep] at checked
    obtain ⟨accepted, same⟩ := guard_some checked
    cases same
    obtain ⟨xs, scalars, width, stored⟩ := checkInitializers_sound ast map premises read fp env represents valid
      values proofs (gpow offset) accepted
    refine ⟨bind env name (.buffer (fp * gpow offset) xs.length) none, .letList scalars stored, ?_⟩
    rw [width]
    exact represents.bind name ⟨none, .stack offset values.length⟩ _ rfl

/-- Check every statement in a straight-line block and retain its exact final frame map. -/
def checkFrameBlock (ast : Ast) (premises : List Equation) :
    FrameMap → List Stmt → List FrameClause → Option FrameMap
  | map, [], [] => some map
  | map, stmt :: rest, clause :: clauses => do
    let next ← checkFrameStep ast map premises stmt clause
    checkFrameBlock ast premises next rest clauses
  | _, _, _ => none

/-- Successful block checking proves source execution with the exported exact environment. -/
theorem checkFrameBlock_sound (ast : Ast) (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (body : List Stmt) (clauses : List FrameClause)
    (map result : FrameMap) (env : Env) (represents : map.Represents env read fp)
    (checked : checkFrameBlock ast premises map body clauses = some result) :
    ∃ next, Block ast read env body (.next next) ∧ result.Represents next read fp := by
  induction body generalizing clauses map env with
  | nil =>
    cases clauses with
    | nil => cases checked; exact ⟨env, .nil, represents⟩
    | cons => cases checked
  | cons stmt rest ih =>
    cases clauses with
    | nil => cases checked
    | cons clause clauses =>
      obtain ⟨middle, step, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨middleEnv, sourceStep, represented⟩ :=
        checkFrameStep_sound ast map premises read fp env represents valid stmt clause middle step
      obtain ⟨next, sourceTail, final⟩ := ih clauses middle middleEnv represented tail
      exact ⟨next, .next sourceStep sourceTail, final⟩

/-- Check that every instruction in a nonjump interval is bound to its actual program position. -/
def checkInterval (prog : Program) (start : Nat) (code : List Instr) : Bool :=
  decide (start + code.length < 2 ^ prog.logSize - 1) && (code.zipIdx.all fun (ins, i) =>
    if h : start + i < 2 ^ prog.logSize then
      decide (prog.code ⟨start + i, h⟩ = ins ∧ ins.opcode ≠ .jump)
    else false)

/-- Accepted interval checking establishes the exact fetches and excludes the halt sentinel. -/
theorem checkInterval_sound (prog : Program) (start : Nat) (code : List Instr)
    (checked : checkInterval prog start code = true) :
    start + code.length < 2 ^ prog.logSize - 1 ∧
      ∀ i ins, code[i]? = some ins → prog.fetch (gpow (start + i)) = some ins ∧ ins.opcode ≠ .jump := by
  simp only [checkInterval, Bool.and_eq_true, decide_eq_true_eq] at checked
  refine ⟨checked.1, ?_⟩
  intro i ins found
  have bound : start + i < 2 ^ prog.logSize := by
    have h := (List.getElem?_eq_some_iff.mp found).1
    omega
  have member : (ins, i) ∈ code.zipIdx := List.mem_zipIdx_iff_getElem?.mpr found
  have h := List.all_eq_true.mp checked.2 (ins, i) member
  simp only [bound, ↓reduceDIte, decide_eq_true_eq] at h
  exact ⟨h.1 ▸ prog.fetch_gpow ⟨start + i, bound⟩, h.2⟩

/-- A local source-block certificate supplies actual interval instructions and one checked source clause per step. -/
structure FrameCertificate where
  /-- The exact interval before the continuation executes. -/
  code : List Instr
  /-- Source-step derivations and exact allocation destinations. -/
  clauses : List FrameClause

/-- Validate a source block and its exact frame map against a bound nonjump interval. -/
def validateFrameBlock (ast : Ast) (prog : Program) (start : Nat) (map : FrameMap)
    (body : List Stmt) (certificate : FrameCertificate) : Option FrameMap := do
  guard (checkInterval prog start certificate.code)
  checkFrameBlock ast (certificate.code.filterMap instructionEquation) map body certificate.clauses

/-- Accepted interval validation simulates the source block in every successful reference continuation. -/
theorem validateFrameBlock_sound (ast : Ast) (prog : Program) (start : Nat) (map : FrameMap)
    (body : List Stmt) (certificate : FrameCertificate) (result : FrameMap)
    (checked : validateFrameBlock ast prog start map body certificate = some result)
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K) (env : Env)
    (represents : map.Represents env image.read fp)
    (execution : run prog image steps ⟨gpow start, fp⟩ = some (Regs.final prog)) :
    ∃ next, Block ast image.read env body (.next next) ∧ result.Represents next image.read fp := by
  obtain ⟨interval, source⟩ := guard_some checked
  obtain ⟨before, fetched⟩ := checkInterval_sound prog start certificate.code interval
  have valid := prefixEquations_sound prog image certificate.code start steps fp before fetched execution
  exact checkFrameBlock_sound ast _ image.read fp valid body certificate.clauses map result env represents source

end LeanVmSecurity.Recursion.Translation.Dsl

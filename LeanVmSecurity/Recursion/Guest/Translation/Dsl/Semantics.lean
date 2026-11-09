/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Substitution

/-! Relational source execution over one fixed write-once memory reader. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Interpret a source literal as polynomial-basis bits, rather than a characteristic-two cast. -/
def literal (n : Nat) : E := E.ofLimbs (K.ofBits n) (K.ofBits (n / 2 ^ 64)) 0

/-- Interpret a raw three-limb constant without arithmetic casting. -/
def constant (n : Nat × Nat × Nat) : E :=
  E.ofLimbs (K.ofBits n.1) (K.ofBits n.2.1) (K.ofBits n.2.2)

/-- A source value is a scalar, a physical stack run, a constant array, or a keyword operand. -/
inductive Value where
  /-- A runtime field value, including an unconstrained heap pointer. -/
  | scalar (value : E)
  /-- A physical stack run whose cells belong to the fixed memory image. -/
  | buffer (base : K) (size : Nat)
  /-- A heap slice retains its advised field-valued pointer until a cell is accessed. -/
  | heapRun (base : E) (size : Nat)
  /-- A top-level immutable constant array. -/
  | array (values : List E)
  /-- A parser-encoded Keccak keyword operand. -/
  | keyword (name : String) (value : Value)

/-- An integer reading is carried separately from a binding's runtime field value. -/
structure Binding where
  /-- The source value. -/
  value : Value
  /-- The compile-time integer reading, when one exists. -/
  integer : Option Nat

/-- A lexical environment shadows names by prepending immutable bindings. -/
abbrev Env := List (String × Binding)

/-- Find the nearest lexical binding of a name. -/
def lookup (env : Env) (name : String) : Option Binding :=
  (env.find? (fun p => p.1 == name)).map Prod.snd

/-- Shadow one source name with a new binding. -/
def bind (env : Env) (name : String) (value : Value) (integer : Option Nat) : Env :=
  (name, ⟨value, integer⟩) :: env

/-- Reject a compile-time integer outside the source language's u128 domain. -/
def bounded (n : Nat) : Option Nat := if n < 2 ^ 128 then some n else none

/-- Look up an unlowered source function by its exact name. -/
def Ast.function (ast : Ast) (name : String) : Option Func :=
  ast.funcs.find? (fun f => f.name == name)

/-- Look up a top-level constant array by its exact name. -/
def Ast.array (ast : Ast) (name : String) : Option (List E) :=
  (ast.arrays.find? (fun a => a.name == name)).map (fun a => a.values.map constant)

/-- Read a field-valued address only when it embeds an address of the base field. -/
def readField (read : K → Option E) (address : E) : Option E := do
  guard (IsInK address)
  read (address.limb 0)

/-- Read every word of a physical or constant source run from the same memory image. -/
def words (read : K → Option E) : Value → Option (List E)
  | .buffer base n => (List.range n).mapM (fun i => read (base * gpow i))
  | .heapRun base n => (List.range n).mapM (fun i => readField read (base * ofK (gpow i)))
  | .array values => some values
  | _ => none

/-- Read only a run's suffix, leaving unused rate cells unconstrained in overwrite duplexing. -/
def suffixWords (read : K → Option E) (value : Value) (count : Nat) : Option (List E) := do
  match value with
  | .buffer base n =>
    guard (count ≤ n)
    (List.range count).mapM (fun i => read (base * gpow (n - count + i)))
  | .heapRun base n =>
    guard (count ≤ n)
    (List.range count).mapM (fun i => readField read (base * ofK (gpow (n - count + i))))
  | _ => none

/-- A physical run has the stated size without asserting readability of unused cells. -/
def RunSize : Value → Nat → Prop
  | .buffer _ n, m | .heapRun _ n, m => n = m
  | _, _ => False

/-- A source buffer store asserts equality at every cell rather than mutating memory. -/
def Stores (read : K → Option E) (base : K) (values : List E) : Prop :=
  ∀ i v, values[i]? = some v → read (base * gpow i) = some v

/-- A by-value ABI transfer preserves all buffer contents while allowing a different physical run. -/
def Transfer (read : K → Option E) : Shape → Value → Value → Prop
  | .scalar, .scalar x, .scalar y => x = y
  | .stackBuf n, .buffer a m, .buffer b k =>
    m = n ∧ k = n ∧ ∀ i, i < n → read (a * gpow i) = read (b * gpow i)
  | _, _, _ => False

/-- A scalar or run has the declared source return shape. -/
def HasShape : Shape → Value → Prop
  | .scalar, .scalar _ => True
  | .stackBuf n, .buffer _ m => m = n
  | _, _ => False

/-- The compile-time length reading retains only stack and constant-array widths. -/
def Value.staticLength : Value → Option Nat
  | .buffer _ n => some n
  | .array values => some values.length
  | _ => none

/-- Resolve a length using lexical shapes before consulting top-level arrays. -/
def staticLength (ast : Ast) (env : Env) (name : String) : Option Nat :=
  match (lookup env name).bind (fun binding => binding.value.staticLength) with
  | some n => bounded n
  | none => do bounded (← ast.array name).length

/-- A compile-time interpretation is independent of the runtime arithmetic reading. -/
def integer (ast : Ast) (env : Env) : Expr → Option Nat
  | .lit n => bounded n
  | .var name => (lookup env name).bind Binding.integer
  | .add a b => do bounded ((← integer ast env a) + (← integer ast env b))
  | .mul a b => do bounded ((← integer ast env a) * (← integer ast env b))
  | .sub a b => do
    let x ← integer ast env a
    let y ← integer ast env b
    if y ≤ x then bounded (x - y) else none
  | .div a b => do
    let x ← integer ast env a
    let y ← integer ast env b
    if y = 0 then none else bounded (x / y)
  | .mod a b => do
    let x ← integer ast env a
    let y ← integer ast env b
    if y = 0 then none else bounded (x % y)
  | .pow a b => do
    let x ← integer ast env a
    let y ← integer ast env b
    if y < 2 ^ 32 then bounded (x ^ y) else none
  | .call "const" [a] => integer ast env a
  | .call "len" [.var name] => staticLength ast env name
  | .index (.var name) idx => do
    let i ← integer ast env idx
    let value ← (← ast.arrays.find? (fun a => a.name == name)).values[i]?
    if value.2.2 = 0 then bounded (value.1 + 2 ^ 64 * value.2.1) else none
  | _ => none

/-- A static binding uses its integer reading when its arithmetic has no field reading. -/
def bindingInteger (ast : Ast) (env : Env) (e : Expr) : Option Nat := integer ast env e

/-- Resolve a Const argument to the literal substituted by the pinned compiler. -/
def constArgument (ast : Ast) (caller : Env) : Expr → Option Expr
  | .lit n => if n < 2 ^ 128 then some (.lit n) else none
  | .gen => some (.gpow 1)
  | .gpow n => some (.gpow n)
  | e => do
    let n ← integer ast caller e
    guard (n < 2 ^ 32)
    pure (.lit n)

/-- Specialize a source body in parameter order using caller-side constant readings. -/
def specializeBody (ast : Ast) (caller : Env) : List Param → List Expr → List Stmt → Option (List Stmt)
  | [], [], body => some body
  | ⟨name, .const⟩ :: ps, e :: es, body => do
    let replacement ← constArgument ast caller e
    specializeBody ast caller ps es (substituteBlock name replacement body)
  | ⟨_, .runtime _⟩ :: ps, _ :: es, body => specializeBody ast caller ps es body
  | _, _, _ => none

/-- Serialize the two low polynomial-basis limbs of one canonical Keccak cell. -/
def cellBytes (value : E) : List UInt8 :=
  (List.range 16).map fun i =>
    let lane := laneWord (value.limb (if i < 8 then 0 else 1))
    ((lane >>> (8 * (i % 8)).toUInt64) &&& 255).toUInt8

/-- Decode a zero-extended little-endian Keccak lane from source message bytes. -/
def messageLane (bytes : List UInt8) (offset : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc j => acc |||
    ((bytes[offset + j]?.getD 0).toUInt64 <<< (8 * j).toUInt64)) 0

/-- Absorb complete 136-byte blocks into a Keccak state and permute after each block. -/
def spongeBlocks (bytes : List UInt8) : Nat → Nat → KeccakState → KeccakState
  | 0, _, state => state
  | n + 1, offset, state =>
    let next := keccakState (fun i => if i.val < 17 then
      state i ^^^ messageLane bytes (offset + 8 * i.val) else state i)
    spongeBlocks bytes n (offset + 136) next

/-- Source Keccak uses the ordinary byte padding and the complete 25-lane permutation. -/
def sponge (cells : List E) (length : Option Nat) (initial : KeccakState) : Fin 13 → E :=
  let raw := cells.flatMap cellBytes
  let bytes := match length with
    | none => raw
    | some n =>
      let front := raw.take n
      let zeros := (135 - n % 136) % 136
      if n % 136 = 135 then front ++ [129]
      else front ++ [1] ++ List.replicate (zeros - 1) 0 ++ [128]
  let count := (bytes.length + 135) / 136
  stateToCells false (spongeBlocks bytes count 0 initial)

/-- Decode a positional source value as a scalar. -/
def scalar : Value → Option E
  | .scalar x => some x
  | _ => none

/-- Extract a unique named Keccak keyword, rejecting duplicates. -/
def keyword (name : String) (args : List Value) : Option (Option Value) :=
  match args.filterMap (fun v => match v with
      | .keyword key value => if key == name then some value else none
      | _ => none) with
  | [] => some none
  | [value] => some (some value)
  | _ => none

/-- Compare an optional compile-time byte count with the source message length. -/
def byteCount (value : Option Value) (max : Nat) : Option Nat := do
  match value with
  | none => pure max
  | some (.scalar x) =>
    let n := (laneWord (x.limb 0)).toNat
    guard (x = literal n ∧ n ≤ max)
    pure n
  | _ => none

/-- A precompile output is a two-cell digest or a complete thirteen-cell sponge state. -/
def Output (read : K → Option E) (value : Value) (cells : Fin 13 → E) : Prop :=
  ∃ n, (n = 2 ∨ n = 13) ∧ match value with
    | .buffer base m => m = n ∧ ∀ i : Fin 13, i.val < n →
        read (base * gpow i.val) = some (cells i)
    | .heapRun base m => m = n ∧ ∀ i : Fin 13, i.val < n →
        readField read (base * ofK (gpow i.val)) = some (cells i)
    | _ => False

/-- Keccak source calls constrain their named outputs using byte hashing or overwrite duplexing. -/
def KeccakCall (read : K → Option E) (name : String) (args : List Value) : Prop :=
  if name = "keccak" then
    ∃ a b out rest cellsA cellsB tail len cap,
      args = a :: b :: out :: rest ∧ words read a = some cellsA ∧ cellsA.length = 2 ∧
      words read b = some cellsB ∧ cellsB.length = 2 ∧
      keyword "tail" rest = some tail ∧ keyword "len" rest = some len ∧
      keyword "cap" rest = some cap ∧
      ∃ cellsT, (match tail with
        | none => cellsT = []
        | some v => words read v = some cellsT ∧ cellsT.length = 4) ∧
      let cells := cellsA ++ cellsB ++ cellsT
      (∀ x ∈ cells, IsCanonical128 x) ∧
      match cap with
      | none => ∃ n, byteCount len (16 * cells.length) = some n ∧
          Output read out (sponge cells (some n) (fun _ => 0))
      | some v => ∃ caps, len = none ∧ suffixWords read v 5 = some caps ∧
          (RunSize v 5 ∨ RunSize v 13) ∧ (∀ x ∈ caps, IsCanonical128 x) ∧
          let inputs := (cells ++ List.replicate (8 - cells.length) 0) ++ caps
          Output read out (stateToCells false (keccakState (cellsToState false
            (fun i => inputs[i.val]?.getD 0))))
  else if name = "keccak_cells" then
    ∃ message out rest cells len state final,
      args = message :: out :: rest ∧ words read message = some cells ∧ cells ≠ [] ∧
      (∀ x ∈ cells, IsCanonical128 x) ∧ keyword "len" rest = some len ∧
      keyword "state" rest = some state ∧ keyword "final" rest = some final ∧
      ∃ initial, (match state with
        | none => initial = (fun _ => 0)
        | some v => ∃ previous, words read v = some previous ∧ previous.length = 13 ∧
            (∀ x ∈ previous, IsCanonical128 x) ∧
            initial = cellsToState false (fun i => previous[i.val]?.getD 0)) ∧
      if (match final with | some (.scalar x) => x == 0 | _ => false) then len = none ∧ Output read out (sponge cells none initial)
      else ∃ n, byteCount len (16 * cells.length) = some n ∧
        Output read out (sponge cells (some n) initial)
  else False

/-- Statement intrinsics assert base-field membership, bounded addressability or an exact hash. -/
def Intrinsic (read : K → Option E) (name : String) (args : List Value) : Prop :=
  match name, args with
  | "assert_in_k", [.scalar a, .scalar b] => IsInK a ∧ IsInK b
  | "assert_gpow", [.scalar x] => IsInK x ∧ ∃ v, read (x.limb 0) = some v
  | "hint_decompose_bits", _ | "hint_decompose_bits_exponent", _ |
    "hint_decompose_digits_exponent", _ | "hint_windows_exponent", _ |
    "hint_f192_limbs", _ => True
  | _, _ => KeccakCall read name args

/-- Source control flow either falls through with an environment or returns source values. -/
inductive Outcome where
  /-- A block falls through into its continuation. -/
  | next (env : Env)
  /-- A return exits all enclosing source blocks. -/
  | returned (values : List Value)

mutual
  /-- A source expression evaluates against the fixed image with unconstrained allocation advice. -/
  inductive Eval (ast : Ast) (read : K → Option E) : Env → Expr → Value → Prop where
    /-- A literal is interpreted by its polynomial-basis bits. -/
    | lit {env n} : n < 2 ^ 128 → Eval ast read env (.lit n) (.scalar (literal n))
    /-- The source generator denotes the VM generator. -/
    | gen {env} : Eval ast read env .gen (.scalar (ofK g))
    /-- A generator exponent is interpreted in the base field. -/
    | gpow {env n} : Eval ast read env (.gpow n) (.scalar (ofK (gpow n)))
    /-- A computed generator exponent has a compile-time integer reading. -/
    | genPow {env e n} : integer ast env e = some n → n < 2 ^ 32 →
        Eval ast read env (.genPow e) (.scalar (ofK (gpow n)))
    /-- A bound variable supplies exactly its current source value. -/
    | var {env name b} : lookup env name = some b → Eval ast read env (.var name) b.value
    /-- A top-level array is available unless shadowed by a local binding. -/
    | array {env name values} : lookup env name = none → ast.array name = some values →
        Eval ast read env (.var name) (.array values)
    /-- Source addition in value positions is field addition. -/
    | add {env a b x y} : Eval ast read env a (.scalar x) → Eval ast read env b (.scalar y) →
        Eval ast read env (.add a b) (.scalar (x + y))
    /-- Source multiplication in value positions is field multiplication. -/
    | mul {env a b x y} : Eval ast read env a (.scalar x) → Eval ast read env b (.scalar y) →
        Eval ast read env (.mul a b) (.scalar (x * y))
    /-- Source division requires a nonzero denominator as well as the quotient equation. -/
    | fieldDiv {env a b x y} : Eval ast read env a (.scalar x) → Eval ast read env b (.scalar y) →
        y ≠ 0 → Eval ast read env (.fieldDiv a b) (.scalar (x / y))
    /-- A field power has a compile-time exponent. -/
    | pow {env a b x n} : Eval ast read env a (.scalar x) → integer ast env b = some n →
        n < 2 ^ 32 → Eval ast read env (.pow a b) (.scalar (x ^ n))
    /-- An integer-only expression is embedded as literal bits when bound as a value. -/
    | intOnly {env e n} : integer ast env e = some n →
        (∃ a b, e = .sub a b ∨ e = .div a b ∨ e = .mod a b) →
        Eval ast read env e (.scalar (literal n))
    /-- Explicit integer reinterpretation has no runtime arithmetic. -/
    | const {env e n} : integer ast env e = some n →
        Eval ast read env (.call "const" [e]) (.scalar (literal n))
    /-- Buffer length is a compile-time literal. -/
    | len {env e n} : integer ast env (.call "len" [e]) = some n →
        Eval ast read env (.call "len" [e]) (.scalar (literal n))
    /-- A raw three-limb intrinsic has literal arguments. -/
    | f192 {env a b c} : a < 2 ^ 64 → b < 2 ^ 64 → c < 2 ^ 64 →
        Eval ast read env (.call "f192" [.lit a, .lit b, .lit c]) (.scalar (constant (a,b,c)))
    /-- A stack address exposes the selected physical run. -/
    | addr {env e p n} : Eval ast read env e (.buffer p n) →
        Eval ast read env (.call "addr" [e]) (.scalar (ofK p))
    /-- Computed scalar hints carry no correctness assertion. -/
    | hintLog {env args values x} : Args ast read env args values →
        Eval ast read env (.call "hint_log2_ceil" args) (.scalar x)
    /-- Static heap allocation supplies an arbitrary scalar pointer. -/
    | heap {env n x} : Eval ast read env (.heapBuf n) (.scalar x)
    /-- Dynamic heap allocation does not certify its advised size or pointer. -/
    | heapDyn {env e size x} : Eval ast read env e (.scalar size) →
        Eval ast read env (.heapBufDyn e) (.scalar x)
    /-- Stack allocation selects a physical consecutive run without a freshness axiom. -/
    | stack {env n p} : Eval ast read env (.stackBuf n) (.buffer p n)
    /-- A direct stack read uses a compile-time integer offset. -/
    | stackIndex {env a i p n k x} : Eval ast read env a (.buffer p n) →
        integer ast env i = some k → k < n → read (p * gpow k) = some x →
        Eval ast read env (.index a i) (.scalar x)
    /-- A constant-array read uses a compile-time integer offset. -/
    | arrayIndex {env a i values k x} : Eval ast read env a (.array values) →
        integer ast env i = some k → values[k]? = some x →
        Eval ast read env (.index a i) (.scalar x)
    /-- A heap read checks base-field pointers and actual memory addressability. -/
    | heapIndex {env a i p offset x} : Eval ast read env a (.scalar p) →
        Eval ast read env i (.scalar offset) → IsInK (p * offset) →
        read ((p * offset).limb 0) = some x →
        Eval ast read env (.index a i) (.scalar x)
    /-- A stack slice retains the same physical cells. -/
    | stackSlice {env a lo hi p n l h} : Eval ast read env a (.buffer p n) →
        integer ast env lo = some l → integer ast env hi = some h → l ≤ h → h ≤ n →
        Eval ast read env (.slice a lo hi) (.buffer (p * gpow l) (h - l))
    /-- A heap slice interprets static endpoints as generator exponents. -/
    | heapSlice {env a lo hi p l h} : Eval ast read env a (.scalar p) →
        integer ast env lo = some l → integer ast env hi = some h → l ≤ h →
        Eval ast read env (.slice a lo hi) (.heapRun (p * ofK (gpow l)) (h - l))
    /-- A runtime-start heap slice advances its field pointer by the given g-power index. -/
    | heapSliceRuntime {env a lo p offset k} : Eval ast read env a (.scalar p) →
        Eval ast read env lo (.scalar offset) → k < 2 ^ 32 →
        Eval ast read env (.slice a lo (.add lo (.lit k))) (.heapRun (p * offset) k)
    /-- An operand list has no physical allocation until it is bound as a stack buffer. -/
    | list {env es xs} : Scalars ast read env es xs →
        Eval ast read env (.listLit es) (.array xs)
    /-- A comprehension evaluates each body with the substituted integer binding. -/
    | comprehension {env e name lo hi l h xs} : integer ast env lo = some l →
        integer ast env hi = some h → l ≤ h → Comprehension ast read env name e l h xs →
        Eval ast read env (.listComp e name lo hi) (.array xs)
    /-- Encoded keyword operands retain their names until intrinsic dispatch. -/
    | keyword {env name e v} : name ∈ ["__kw_tail", "__kw_len", "__kw_cap", "__kw_state", "__kw_final"] →
        Eval ast read env e v → Eval ast read env (.call name [e]) (.keyword (name.drop 5 |>.toString) v)
    /-- A source call executes the actual named function body, including inline bodies. -/
    | call {env name es v} : Invoke ast read env name es [v] →
        Eval ast read env (.call name es) v

  /-- Evaluate argument expressions in their common lexical environment. -/
  inductive Args (ast : Ast) (read : K → Option E) : Env → List Expr → List Value → Prop where
    /-- The empty argument list evaluates to no values. -/
    | nil {env} : Args ast read env [] []
    /-- Every argument expression is evaluated. -/
    | cons {env e es v vs} : Eval ast read env e v → Args ast read env es vs →
        Args ast read env (e :: es) (v :: vs)

  /-- Evaluate a list of scalar source expressions. -/
  inductive Scalars (ast : Ast) (read : K → Option E) : Env → List Expr → List E → Prop where
    /-- An empty scalar list has no obligations. -/
    | nil {env} : Scalars ast read env [] []
    /-- Every element of a scalar list is evaluated. -/
    | cons {env e es v vs} : Eval ast read env e (.scalar v) → Scalars ast read env es vs →
        Scalars ast read env (e :: es) (v :: vs)

  /-- Evaluate the body of a static scalar comprehension at every integer in its range. -/
  inductive Comprehension (ast : Ast) (read : K → Option E) :
      Env → String → Expr → Nat → Nat → List E → Prop where
    /-- An empty range contributes no words. -/
    | done {env name e h} : Comprehension ast read env name e h h []
    /-- Each integer is textually substituted into the comprehension body. -/
    | step {env name e l h x xs} : l < h →
        Eval ast read env (e.substitute name (.lit l)) (.scalar x) →
        Comprehension ast read env name e (l + 1) h xs →
        Comprehension ast read env name e l h (x :: xs)

  /-- Bind every formal parameter with exact arity, constant instantiation and buffer transfer. -/
  inductive Parameters (ast : Ast) (read : K → Option E) :
      Env → Bool → List Param → List Expr → Env → Prop where
    /-- Empty parameters require empty actual arguments. -/
    | nil {caller inline} : Parameters ast read caller inline [] [] []
    /-- A constant parameter is instantiated from the caller's integer environment. -/
    | const {caller inline name ps e es n env} : constArgument ast caller e = some (.lit n) →
        Parameters ast read caller inline ps es env →
        Parameters ast read caller inline (⟨name, .const⟩ :: ps) (e :: es)
          (bind env name (.scalar (literal n)) (some n))
    /-- A literal generator constant keeps its field reading without acquiring an integer reading. -/
    | constGPow {caller inline name ps e es n env} : constArgument ast caller e = some (.gpow n) →
        Parameters ast read caller inline ps es env →
        Parameters ast read caller inline (⟨name, .const⟩ :: ps) (e :: es)
          (bind env name (.scalar (ofK (gpow n))) none)
    /-- A runtime parameter preserves its declared by-value shape and all transferred contents. -/
    | runtime {caller name shape ps e es actual formal env} : Eval ast read caller e actual →
        Transfer read shape actual formal → Parameters ast read caller false ps es env →
        Parameters ast read caller false (⟨name, .runtime shape⟩ :: ps) (e :: es) (bind env name formal none)

    /-- Inline scalar parameters preserve buffer aliases as well as scalar values. -/
    | inlineScalar {caller name ps e es actual env} : Eval ast read caller e actual →
        Parameters ast read caller true ps es env →
        Parameters ast read caller true (⟨name, .runtime .scalar⟩ :: ps) (e :: es)
          (bind env name actual none)
    /-- An explicitly shaped inline buffer parameter preserves its physical run. -/
    | inlineStack {caller name n ps e es p env} : Eval ast read caller e (.buffer p n) →
        Parameters ast read caller true ps es env →
        Parameters ast read caller true (⟨name, .runtime (.stackBuf n)⟩ :: ps) (e :: es)
          (bind env name (.buffer p n) none)

  /-- Function invocation executes the unlowered body with no assumption about advice correctness. -/
  inductive Invoke (ast : Ast) (read : K → Option E) : Env → String → List Expr → List Value → Prop where
    /-- All assertions in the called source body must succeed before its declared return is transferred. -/
    | body {caller name es f env specialized actual result} : ast.function name = some f →
        Parameters ast read caller f.inline f.params es env →
        specializeBody ast caller f.params es f.body = some specialized →
        Block ast read env specialized (.returned actual) →
        (if f.inline then actual = result else List.Forall₂
          (fun shape values => Transfer read shape values.1 values.2) f.returns (actual.zip result)) →
        actual.length = f.returns.length →
        result.length = f.returns.length → Invoke ast read caller name es result

    /-- Falling off a function with no results is an implicit bare return. -/
    | fallthrough {caller name es f env specialized final} : ast.function name = some f →
        f.returns = [] → Parameters ast read caller f.inline f.params es env →
        specializeBody ast caller f.params es f.body = some specialized →
        Block ast read env specialized (.next final) → Invoke ast read caller name es []

  /-- A source block executes each statement until fall-through or an explicit return. -/
  inductive Block (ast : Ast) (read : K → Option E) : Env → List Stmt → Outcome → Prop where
    /-- An empty block leaves its environment unchanged. -/
    | nil {env} : Block ast read env [] (.next env)
    /-- Fall-through executes the remainder of the source block. -/
    | next {env stmt rest middle out} : Statement ast read env stmt (.next middle) →
        Block ast read middle rest out → Block ast read env (stmt :: rest) out
    /-- A return exits the source block without evaluating its unreachable suffix. -/
    | returned {env stmt rest values} : Statement ast read env stmt (.returned values) →
        Block ast read env (stmt :: rest) (.returned values)

  /-- Each source statement enforces its own assertions on the fixed memory image. -/
  inductive Statement (ast : Ast) (read : K → Option E) : Env → Stmt → Outcome → Prop where
    /-- A let binding records both its value and its independent integer reading. -/
    | let_ {env line name e v} : (∀ es, e ≠ .listLit es) → Eval ast read env e v →
        Statement ast read env (.let_ line name e) (.next (bind env name v (bindingInteger ast env e)))
    /-- Binding an initialized list selects and constrains its physical stack run. -/
    | letList {env line name es xs p} : Scalars ast read env es xs → Stores read p xs →
        Statement ast read env (.let_ line name (.listLit es)) (.next (bind env name (.buffer p xs.length) none))
    /-- A tuple binding requires the exact number of call results. -/
    | tuple {env line names name es values result} : Invoke ast read env name es values →
        names.length = values.length → Bindings ast read env names values result →
        Statement ast read env (.letTuple line names name es) (.next result)
    /-- An equality assertion holds only when both evaluated field values are equal. -/
    | assertEq {env line a b x y} : Eval ast read env a (.scalar x) →
        Eval ast read env b (.scalar y) → x = y →
        Statement ast read env (.assertEq line a b) (.next env)
    /-- An inequality assertion holds only when the evaluated field values differ. -/
    | assertNe {env line a b x y} : Eval ast read env a (.scalar x) →
        Eval ast read env b (.scalar y) → x ≠ y →
        Statement ast read env (.assertNe line a b) (.next env)
    /-- A static exponent assertion proves membership below its actual integer bound. -/
    | assertLt {env line e n k} : Eval ast read env e (.scalar (ofK (gpow k))) → k < n →
        Statement ast read env (.assertLt line e (.const n)) (.next env)
    /-- A runtime exponent assertion compares the exponents of both evaluated values. -/
    | assertLtRuntime {env line e b n k} : Eval ast read env e (.scalar (ofK (gpow k))) →
        Eval ast read env b (.scalar (ofK (gpow n))) → k < n → n < 2 ^ 64 - 1 →
        Statement ast read env (.assertLt line e (.runtime b)) (.next env)
    /-- A statement call executes a source function, including every assertion it contains. -/
    | call {env line name es values} : Invoke ast read env name es values →
        Statement ast read env (.call line name es) (.next env)
    /-- Intrinsic calls enforce their concrete memory or precompile relation. -/
    | intrinsic {env line name es values} : Args ast read env es values → Intrinsic read name values →
        Statement ast read env (.call line name es) (.next env)
    /-- Buffer advice asserts no property of the hinted values or stream. -/
    | hint {env line dest stream value} : Eval ast read env dest value →
        Statement ast read env (.hintWitness line dest stream) (.next env)
    /-- Scalar advice can be any extension-field value. -/
    | letHint {env line name stream value} :
        Statement ast read env (.letHintWitness line name stream) (.next (bind env name (.scalar value) none))
    /-- Debug printing evaluates its operand but makes no additional assertion. -/
    | print {env line label e value} : Eval ast read env e value →
        Statement ast read env (.print line label e) (.next env)
    /-- A folded integer condition retains the selected arm's bindings. -/
    | ifConst {env line eq a b yes no force x y out} : integer ast env a = some x →
        integer ast env b = some y → Block ast read env (if (x == y) == eq then yes else no) out →
        Statement ast read env (.if_ line eq a b yes no force) out
    /-- A forced static field comparison retains its selected arm's bindings. -/
    | ifFieldConst {env line eq a b yes no x y out} :
        (integer ast env a = none ∨ integer ast env b = none) →
        Eval ast read env a (.scalar x) → Eval ast read env b (.scalar y) →
        Block ast read env (if decide (x = y) == eq then yes else no) out →
        Statement ast read env (.if_ line eq a b yes no true) out
    /-- A runtime conditional discards arm-local bindings at its join. -/
    | ifRuntime {env line eq a b yes no x y middle} :
        (integer ast env a = none ∨ integer ast env b = none) → Eval ast read env a (.scalar x) →
        Eval ast read env b (.scalar y) → Block ast read env (if decide (x = y) == eq then yes else no) (.next middle) →
        Statement ast read env (.if_ line eq a b yes no false) (.next env)
    /-- A return in a selected runtime arm exits its enclosing blocks. -/
    | ifReturn {env line eq a b yes no x y values} :
        (integer ast env a = none ∨ integer ast env b = none) → Eval ast read env a (.scalar x) →
        Eval ast read env b (.scalar y) → Block ast read env (if decide (x = y) == eq then yes else no) (.returned values) →
        Statement ast read env (.if_ line eq a b yes no false) (.returned values)
    /-- A match must select an existing exponent-indexed arm and bind all its targets. -/
    | match_ {env line targets e arms k arm values result} :
        Eval ast read env e (.scalar (ofK (gpow k))) → arms[k]? = some arm →
        Arm ast read env arm values → Targets ast read env targets values result →
        Statement ast read env (.match_ line targets e arms) (.next result)
    /-- Stack writes assert equality in the existing physical cell. -/
    | storeStack {env line a i e p n k x} : Eval ast read env e (.scalar x) →
        Eval ast read env a (.buffer p n) → integer ast env i = some k → k < n →
        read (p * gpow k) = some x → Statement ast read env (.store line a i e) (.next env)
    /-- Heap writes check the field-valued address and assert the stored value. -/
    | storeHeap {env line a i e p offset x} : Eval ast read env e (.scalar x) →
        Eval ast read env a (.scalar p) → Eval ast read env i (.scalar offset) →
        IsInK (p * offset) → read ((p * offset).limb 0) = some x →
        Statement ast read env (.store line a i e) (.next env)
    /-- A static runtime-loop bound denotes a field-valued stopping counter. -/
    | forConst {env line name lo hi body out} : Loop ast read env name body (gpow lo) (gpow hi) out →
        Statement ast read env (.for_ line name lo (.const hi) body) out
    /-- A dynamic runtime-loop bound is evaluated in the enclosing lexical environment. -/
    | forRuntime {env line name lo hi stop body out} : Eval ast read env hi (.scalar (ofK stop)) →
        Loop ast read env name body (gpow lo) stop out →
        Statement ast read env (.for_ line name lo (.runtime hi) body) out
    /-- An unroll requires static integer bounds and executes each integer substitution. -/
    | unroll {env line name lo hi l h body out} : integer ast env lo = some l →
        integer ast env hi = some h → l ≤ h → Unroll ast read env name body l h out →
        Statement ast read env (.unroll line name lo hi body) out
    /-- A return evaluates every returned source expression. -/
    | return_ {env line es values} : Args ast read env es values →
        Statement ast read env (.return_ line es) (.returned values)
    /-- An untaken internal tail call falls through. -/
    | callIfEq {env line a b name es x} : Eval ast read env a (.scalar x) → Eval ast read env b (.scalar x) →
        Statement ast read env (.callIfNe line a b name es) (.next env)
    /-- A taken internal tail call returns its callee's results. -/
    | callIfNe {env line a b name es x y values} : Eval ast read env a (.scalar x) →
        Eval ast read env b (.scalar y) → x ≠ y → Invoke ast read env name es values →
        Statement ast read env (.callIfNe line a b name es) (.returned values)

  /-- Bind a tuple's values with exact source arity. -/
  inductive Bindings (ast : Ast) (read : K → Option E) : Env → List String → List Value → Env → Prop where
    /-- No names bind no values. -/
    | nil {env} : Bindings ast read env [] [] env
    /-- Tuple names are bound in order. -/
    | cons {env name names value values result} : Bindings ast read (bind env name value none) names values result →
        Bindings ast read env (name :: names) (value :: values) result

  /-- A match arm can return one expression or all results of a source function call. -/
  inductive Arm (ast : Ast) (read : K → Option E) : Env → Expr → List Value → Prop where
    /-- A scalar arm supplies one result. -/
    | single {env e value} : Eval ast read env e value → Arm ast read env e [value]
    /-- A tuple-returning call supplies every result to the match join. -/
    | call {env name args values} : Invoke ast read env name args values →
        Arm ast read env (.call name args) values

  /-- Every match target is bound or checked, with exact tuple arity. -/
  inductive Targets (ast : Ast) (read : K → Option E) : Env → List Expr → List Value → Env → Prop where
    /-- An empty match tuple has no targets. -/
    | nil {env} : Targets ast read env [] [] env
    /-- A named result binds at the match join. -/
    | name {env name rest value values result} :
        Targets ast read (bind env name value none) rest values result →
        Targets ast read env (.var name :: rest) (value :: values) result
    /-- A scalar stack-cell target is checked against the fixed image. -/
    | stack {env a idx rest p n k x values result} : Eval ast read env a (.buffer p n) →
        integer ast env idx = some k → k < n → read (p * gpow k) = some x →
        Targets ast read env rest values result →
        Targets ast read env (.index a idx :: rest) (.scalar x :: values) result
    /-- A heap-cell target is checked at the product's actual field-valued address. -/
    | heap {env a idx rest p offset x values result} : Eval ast read env a (.scalar p) →
        Eval ast read env idx (.scalar offset) → IsInK (p * offset) →
        read ((p * offset).limb 0) = some x → Targets ast read env rest values result →
        Targets ast read env (.index a idx :: rest) (.scalar x :: values) result

  /-- Runtime-loop iterations restore the enclosing bindings and advance by the generator. -/
  inductive Loop (ast : Ast) (read : K → Option E) :
      Env → String → List Stmt → K → K → Outcome → Prop where
    /-- The stopping counter is excluded from execution. -/
    | done {env name body stop} : Loop ast read env name body stop stop (.next env)
    /-- Each nonfinal iteration executes its complete body in an iteration-local environment. -/
    | step {env name body current stop middle out} : current ≠ stop →
        Block ast read (bind env name (.scalar (ofK current)) none) body (.next middle) →
        Loop ast read env name body (current * g) stop out → Loop ast read env name body current stop out
    /-- An explicit return exits a runtime loop. -/
    | returned {env name body current stop values} : current ≠ stop →
        Block ast read (bind env name (.scalar (ofK current)) none) body (.returned values) →
        Loop ast read env name body current stop (.returned values)

  /-- Static unrolls retain body bindings while substituting counters without binding them. -/
  inductive Unroll (ast : Ast) (read : K → Option E) :
      Env → String → List Stmt → Nat → Nat → Outcome → Prop where
    /-- An empty unroll preserves its current bindings. -/
    | done {env name body h} : Unroll ast read env name body h h (.next env)
    /-- An unroll step executes its body and preserves every resulting binding. -/
    | step {env name body l h middle out} : l < h →
        Block ast read env (substituteBlock name (.lit l) body) (.next middle) →
        Unroll ast read middle name body (l + 1) h out → Unroll ast read env name body l h out
    /-- An explicit return exits a static unroll. -/
    | returned {env name body l h values} : l < h →
        Block ast read env (substituteBlock name (.lit l) body) (.returned values) →
        Unroll ast read env name body l h (.returned values)
end

/-- A successful source main executes on the identical memory reader and returns no source values. -/
def Main (ast : Ast) (read : K → Option E) : Prop := Invoke ast read [] "main" [] []

/-- A successful equality assertion supplies the actual equality of its evaluated operands. -/
theorem assertEq_holds {ast : Ast} {read : K → Option E} {env : Env} {line : Nat} {a b : Expr}
    {out : Outcome} (h : Statement ast read env (.assertEq line a b) out) :
    ∃ x, Eval ast read env a (.scalar x) ∧ Eval ast read env b (.scalar x) := by
  cases h with
  | assertEq ha hb he => exact ⟨_, ha, he ▸ hb⟩

end LeanVmSecurity.Recursion.Translation.Dsl

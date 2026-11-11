/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.PairPacking

/-! Original zero-tag transcript packing constrains the DA challenge's actual two physical cells. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.FsPacking
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The original packing body with its DA challenge offset specialized to zero. -/
def body : List Stmt := substituteBlock "k" (.lit 0) Pinned.function5.body

/-- The two stores constrained by the original zero-tag helper. -/
def low (word high : E) : E := word + (tower*tower)*high

/-- A zero-tag high cell lies in the base field, and a canonical low cell fixes the full original challenge. -/
theorem reconstruct (word high : E) (inside : IsInK high) (canonical : IsCanonical128 (low word high)) :
    low word high = E.ofLimbs (word.limb 0) (word.limb 1) 0 ∧
      high = ofK (word.limb 2) ∧
      E.ofLimbs ((low word high).limb 0) ((low word high).limb 1) (high.limb 0) = word := by
  obtain ⟨h,rfl⟩ := (isInK_iff high).mp inside
  have product : tower*tower*ofK h = E.ofLimbs 0 0 h := by
    rw [tower,ofK_eq_ofLimbs,mul_limbs,mul_limbs]
    simp only [mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add]
  have sum : low word (ofK h) = E.ofLimbs (word.limb 0) (word.limb 1) (word.limb 2+h) := by
    rw [low,product]
    have same := congrArg (fun x => x+E.ofLimbs 0 0 h) (ofLimbs_limb word).symm
    rw [add_limbs] at same
    simpa only [add_zero] using same
  have top : word.limb 2+h=0 := by
    have actual := canonical
    rw [IsCanonical128,sum,limb_ofLimbs] at actual
    change word.limb 2+h=0 at actual
    exact actual
  have exactHigh : word.limb 2=h := by
    calc word.limb 2 = (word.limb 2+h)+h := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
         _ = h := by rw [top,zero_add]
  have exactLow : low word (ofK h)=E.ofLimbs (word.limb 0) (word.limb 1) 0 := by rw [sum,top]
  refine ⟨exactLow,congrArg ofK exactHigh.symm,?_⟩
  rw [exactLow,limb_ofLimbs,limb_ofLimbs,limb_ofK]
  change E.ofLimbs (word.limb 0) (word.limb 1) h = word
  rw [←exactHigh]
  exact ofLimbs_limb word

/-- A distinct lexical binding preserves an existing input. -/
private theorem lookup_other (env : Env) (name key : String) (value : Value) (n : Option Nat)
    (different : name ≠ key) : lookup (bind env name value n) key = lookup env key := by
  simp only [Translation.Dsl.lookup, Translation.Dsl.bind, List.find?_cons, beq_eq_false_iff_ne.mpr different]

/-- The most recent binding supplies its exact value and integer metadata. -/
private theorem lookup_self (env : Env) (name : String) (value : Value) (n : Option Nat) :
    lookup (bind env name value n) name = some ⟨value, n⟩ := by
  simp only [Translation.Dsl.lookup, Translation.Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

/-- A bounded literal keeps its exact natural interpretation. -/
private theorem integer_lit (env : Env) (n : Nat) (bound : n < 2 ^ 128) :
    integer Pinned.source env (.lit n) = some n := by
  simp only [integer, Translation.Dsl.bounded, bound, ↓reduceIte]

/-- A stack allocation exposes its actual buffer and continuation. -/
private theorem stack_let_tail (read : K → Option E) (env : Env) (line : Nat)
    (name : String) (width : Nat) (rest : List Stmt) (out : Outcome)
    (checked : Block Pinned.source read env (.let_ line name (.stackBuf width) :: rest) out) :
    ∃ base, Block Pinned.source read (bind env name (.buffer base width) none) rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | let_ _ evaluated =>
      cases evaluated with
      | stack => exact ⟨_, tail⟩
      | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A successful store to the actual output buffer supplies its bounds and exact physical read. -/
private theorem store_tail (read : K → Option E) (env : Env) (base : K) (width line : Nat)
    (index value : Expr) (rest : List Stmt) (out : Outcome)
    (buffer : lookup env "rate" = some ⟨.buffer base width, none⟩)
    (checked : Block Pinned.source read env (.store line (.var "rate") index value :: rest) out) :
    ∃ k x, integer Pinned.source env index = some k ∧ k < width ∧
      Eval Pinned.source read env value (.scalar x) ∧ read (base * gpow k) = some x ∧
      Block Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | storeStack evaluated selected actual bound accessed =>
      obtain ⟨rfl, rfl⟩ := Value.buffer.inj (variable_value _ _ _ _ _ _ buffer selected)
      exact ⟨_, _, actual, bound, evaluated, accessed, tail⟩
    | storeHeap _ selected _ _ _ => cases variable_value _ _ _ _ _ _ buffer selected

/-- A call falls through without changing its caller's lexical bindings. -/
private theorem call_tail (read : K → Option E) (env : Env) (line : Nat) (name : String)
    (args : List Expr) (rest : List Stmt) (out : Outcome)
    (checked : Block Pinned.source read env (.call line name args :: rest) out) :
    Dsl.Statement Pinned.source read env (.call line name args) (.next env) ∧
      Block Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | call called => exact ⟨.call called, tail⟩
    | intrinsic args relation => exact ⟨.intrinsic args relation, tail⟩

/-- A direct stack-index return reads the exact scalar constrained by the hash output. -/
private theorem index_value (read : K → Option E) (env : Env) (name : String) (base : K)
    (i : Nat) (small : i < 2 ^ 128) (value : E) (actual : Value)
    (buffer : lookup env name = some ⟨.buffer base 3, none⟩)
    (accessed : read (base * gpow i) = some value)
    (checked : Eval Pinned.source read env (.index (.var name) (.lit i)) actual) :
    actual = .scalar value := by
  cases checked with
  | stackIndex selected number _ found =>
    obtain ⟨rfl, rfl⟩ := Value.buffer.inj (variable_value _ _ _ _ _ _ buffer selected)
    have expected : integer Pinned.source env (.lit i) = some i := by
      simp only [integer, Translation.Dsl.bounded, small, ↓reduceIte]
    cases Option.some.inj (number.symm.trans expected)
    cases Option.some.inj (found.symm.trans accessed)
    rfl
  | arrayIndex selected _ _ | heapIndex selected _ _ _ =>
    cases variable_value _ _ _ _ _ _ buffer selected
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Scalar multiplication preserves both actual evaluated operands. -/
private theorem mul_value (read : K → Option E) (env : Env) (left right : Expr) (a b : E)
    (leftValue : ∀ value, Eval Pinned.source read env left value → value = .scalar a)
    (rightValue : ∀ value, Eval Pinned.source read env right value → value = .scalar b)
    (value : Value) (checked : Eval Pinned.source read env (.mul left right) value) :
    value = .scalar (a * b) := by
  cases checked with
  | mul first second =>
    cases Value.scalar.inj (leftValue _ first)
    cases Value.scalar.inj (rightValue _ second)
    rfl
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A bounded static power retains the exact field exponent. -/
private theorem pow_value (read : K → Option E) (env : Env) (expr exponent : Expr) (x : E) (n : Nat)
    (number : integer Pinned.source env exponent = some n)
    (input : ∀ value, Eval Pinned.source read env expr value → value = .scalar x)
    (value : Value) (checked : Eval Pinned.source read env (.pow expr exponent) value) :
    value = .scalar (x ^ n) := by
  cases checked with
  | pow first count _ =>
    cases Value.scalar.inj (input _ first)
    cases Option.some.inj (count.symm.trans number)
    rfl
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Literal evaluation fixes its actual scalar value. -/
private theorem literal_value (read : K → Option E) (env : Env) (n : Nat) (value : Value)
    (checked : Eval Pinned.source read env (.lit n) value) : value = .scalar (literal n) := by
  cases checked with
  | lit _ => rfl
  | intOnly _ shape => obtain ⟨_,_,h|h|h⟩ := shape <;> cases h

/-- Source addition retains both actual field operands. -/
private theorem add_value (read : K → Option E) (env : Env) (left right : Expr) (a b : E)
    (leftValue : ∀ value, Eval Pinned.source read env left value → value = .scalar a)
    (rightValue : ∀ value, Eval Pinned.source read env right value → value = .scalar b)
    (value : Value) (checked : Eval Pinned.source read env (.add left right) value) : value = .scalar (a+b) := by
  cases checked with
  | add first second =>
    cases Value.scalar.inj (leftValue _ first)
    cases Value.scalar.inj (rightValue _ second)
    rfl
  | intOnly _ shape => obtain ⟨_,_,h|h|h⟩ := shape <;> cases h

/-- The checked high-limb assertion supplies its actual base-field value and fixed stack read. -/
private theorem high_assertion (read : K → Option E) (env : Env) (limbs : K)
    (buffer : lookup env "limbs" = some ⟨.buffer limbs 3,none⟩)
    (tag : lookup env "tag" = some ⟨.scalar 0,none⟩)
    (checked : Translation.Dsl.Statement Pinned.source read env
      (.call 598 "assert_in_k" [.index (.var "limbs") (.lit 2),.var "tag"]) (.next env)) :
    ∃ high, IsInK high ∧ read (limbs*gpow 2) = some high := by
  cases checked with
  | call invoked =>
    have absent : Pinned.source.function "assert_in_k" = none := rfl
    cases invoked with
    | body found _ _ _ _ _ _ | fallthrough found _ _ _ _ => rw [absent] at found; cases found
  | intrinsic args actual =>
    cases args with
    | cons first rest =>
      cases rest with
      | cons second rest =>
        cases variable_value _ _ _ _ _ _ tag second
        cases rest
        cases first with
        | stackIndex selected index _ accessed =>
          obtain ⟨rfl,rfl⟩ := Value.buffer.inj (variable_value _ _ _ _ _ _ buffer selected)
          cases Option.some.inj (index.symm.trans (integer_lit env 2 (by decide)))
          exact ⟨_,actual.1,accessed⟩
        | arrayIndex selected _ _ | heapIndex selected _ _ _ =>
          cases variable_value _ _ _ _ _ _ buffer selected
        | intOnly _ shape => obtain ⟨_,_,h|h|h⟩ := shape <;> cases h

/-- The original literal tower constant has its exact polynomial-basis interpretation. -/
private theorem tower_value (read : K → Option E) (env : Env) (value : Value)
    (checked : Eval Pinned.source read env (.lit 18446744073709551616) value) : value = .scalar tower := by
  exact literal_value read env _ value checked

/-- The first original store uses the unconstrained hinted high limb without assuming it is correct. -/
private theorem low_value (read : K → Option E) (env : Env) (limbs : K) (word high : E) (value : Value)
    (buffer : lookup env "limbs" = some ⟨.buffer limbs 3,none⟩)
    (input : lookup env "x" = some ⟨.scalar word,none⟩)
    (accessed : read (limbs*gpow 2)=some high)
    (checked : Eval Pinned.source read env
      (.add (.var "x") (.mul (.mul (.lit 18446744073709551616) (.lit 18446744073709551616))
        (.index (.var "limbs") (.lit 2)))) value) : value = .scalar (low word high) := by
  exact add_value read env _ _ word ((tower*tower)*high)
    (fun value actual => variable_value _ _ _ _ _ value input actual)
    (mul_value read env _ _ (tower*tower) high
      (mul_value read env _ _ tower tower (tower_value read env) (tower_value read env))
      (fun value actual => index_value read env "limbs" limbs 2 (by decide) high value buffer accessed actual)) value checked

/-- The second original zero-tag store exposes exactly the checked base-field high value. -/
private theorem high_value (read : K → Option E) (env : Env) (limbs : K) (high : E) (value : Value)
    (buffer : lookup env "limbs" = some ⟨.buffer limbs 3,none⟩)
    (tag : lookup env "tag" = some ⟨.scalar 0,none⟩)
    (accessed : read (limbs*gpow 2)=some high)
    (checked : Eval Pinned.source read env
      (.add (.index (.var "limbs") (.lit 2)) (.mul (.lit 18446744073709551616) (.var "tag"))) value) :
    value = .scalar high := by
  have same := add_value read env _ _ high (tower*0)
    (fun value actual => index_value read env "limbs" limbs 2 (by decide) high value buffer accessed actual)
    (mul_value read env _ _ tower 0 (tower_value read env)
      (fun value actual => variable_value _ _ _ _ _ value tag actual)) value checked
  simpa only [mul_zero,add_zero] using same

/-- Actual original zero-tag source packing supplies both physical output stores and the checked base-field high value. -/
theorem body_stores (read : K → Option E) (env : Env) (base : K) (width : Nat) (word : E) (out : Outcome)
    (rate : lookup env "rate"=some ⟨.buffer base width,none⟩)
    (input : lookup env "x"=some ⟨.scalar word,none⟩)
    (tag : lookup env "tag"=some ⟨.scalar 0,none⟩)
    (checked : Block Pinned.source read env body out) :
    ∃ high, IsInK high ∧ 1<width ∧ read (base*gpow 0)=some (low word high) ∧
      read (base*gpow 1)=some high ∧ out = .returned [] := by
  simp only [body,Pinned.function5,substituteBlock,Stmt.substitute,Stmt.binds,Expr.substitute,List.map_cons,List.map_nil] at checked
  dsimp at checked
  obtain ⟨limbs,tail⟩ := stack_let_tail read env 596 "limbs" 3 _ out checked
  let current := bind env "limbs" (.buffer limbs 3) none
  change Block Pinned.source read current _ out at tail
  have buffer : lookup current "limbs"=some ⟨.buffer limbs 3,none⟩ := lookup_self ..
  have rateNow : lookup current "rate"=some ⟨.buffer base width,none⟩ :=
    (lookup_other _ "limbs" "rate" _ _ (by decide)).trans rate
  have inputNow : lookup current "x"=some ⟨.scalar word,none⟩ :=
    (lookup_other _ "limbs" "x" _ _ (by decide)).trans input
  have tagNow : lookup current "tag"=some ⟨.scalar 0,none⟩ :=
    (lookup_other _ "limbs" "tag" _ _ (by decide)).trans tag
  obtain ⟨_,tail⟩ := call_tail read current 597 "hint_f192_limbs" _ _ out tail
  obtain ⟨asserted,tail⟩ := call_tail read current 598 "assert_in_k" _ _ out tail
  obtain ⟨high,inside,accessed⟩ := high_assertion read current limbs buffer tagNow asserted
  obtain ⟨i,first,index,bound,evaluated,read0,tail⟩ := store_tail read current base width 599 _ _ _ out rateNow tail
  have zero : integer Pinned.source current (.mul (.lit 2) (.lit 0))=some 0 := rfl
  cases Option.some.inj (index.symm.trans zero)
  cases Value.scalar.inj (low_value read current limbs word high _ buffer inputNow accessed evaluated)
  obtain ⟨i,second,index,bound,evaluated,read1,tail⟩ := store_tail read current base width 600 _ _ _ out rateNow tail
  have one : integer Pinned.source current (.add (.mul (.lit 2) (.lit 0)) (.lit 1))=some 1 := rfl
  cases Option.some.inj (index.symm.trans one)
  cases Value.scalar.inj (high_value read current limbs high _ buffer tagNow accessed evaluated)
  cases tail with
  | next statement _ => cases statement
  | returned statement =>
    cases statement with
    | return_ args =>
      cases args
      exact ⟨high,inside,bound,read0,read1,rfl⟩

/-- The actual original zero-offset, zero-tag invocation constrains both physical challenge cells. -/
theorem invoke_stores (read : K → Option E) (caller : Env) (rateExpr wordExpr : Expr)
    (base : K) (width : Nat) (word : E) (result : List Value)
    (rateValue : ∀ value, Eval Pinned.source read caller rateExpr value → value = .buffer base width)
    (wordValue : ∀ value, Eval Pinned.source read caller wordExpr value → value = .scalar word)
    (checked : Invoke Pinned.source read caller "fs_pack" [rateExpr,.lit 0,wordExpr,.lit 0] result) :
    ∃ high, IsInK high ∧ 1<width ∧ read (base*gpow 0)=some (low word high) ∧ read (base*gpow 1)=some high := by
  have expected : Pinned.source.function "fs_pack" = some Pinned.function5 := rfl
  cases checked with
  | body found params specialized source _ _ _ | fallthrough found _ params specialized source =>
    cases Option.some.inj (found.symm.trans expected)
    change some body = some _ at specialized
    rw [←Option.some.inj specialized] at source
    cases params with
    | inlineScalar evaluated rest =>
      cases rateValue _ evaluated
      cases rest with
      | const constant rest =>
        change some (Expr.lit 0) = some (Expr.lit _) at constant
        cases Option.some.inj constant
        cases rest with
        | inlineScalar evaluated rest =>
          cases wordValue _ evaluated
          cases rest with
          | inlineScalar evaluated rest =>
            cases literal_value read caller 0 _ evaluated
            cases rest
            obtain ⟨high,inside,bound,read0,read1,_⟩ := body_stores read _ base width word _
              (lookup_self ..)
              ((lookup_other _ "rate" "x" _ _ (by decide)).trans
                ((lookup_other _ "k" "x" _ _ (by decide)).trans (lookup_self ..)))
              ((lookup_other _ "rate" "tag" _ _ (by decide)).trans
                ((lookup_other _ "k" "tag" _ _ (by decide)).trans
                  ((lookup_other _ "x" "tag" _ _ (by decide)).trans (lookup_self ..)))) source
            exact ⟨high,inside,bound,read0,read1⟩
      | constGPow constant _ =>
        change some (Expr.lit 0) = some (Expr.gpow _) at constant
        cases constant

end LeanVmSecurity.Recursion.GuestReader.FsPacking

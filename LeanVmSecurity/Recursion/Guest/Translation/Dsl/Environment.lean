/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Compiler
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Constraints

/-! Scalar and buffer source environments bind exact compiler locations without eager memory reads. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- An unread scalar location is arbitrary advice until a source operation demands its value. -/
def Compiler.FrameBinding.total (binding : Compiler.FrameBinding) (read : K → Option E) (fp : K) : Binding :=
  ⟨(binding.location.eval read fp).getD binding.location.defaultValue, binding.integer⟩

/-- A successful location interpretation agrees with the totalized source binding. -/
theorem Compiler.FrameBinding.total_value (binding : Compiler.FrameBinding) (read : K → Option E)
    (fp : K) (value : Value) (evaluated : binding.location.eval read fp = some value) :
    (binding.total read fp).value = value := by
  simp only [FrameBinding.total, evaluated, Option.getD_some]

/-- A totalized binding retains exactly its separate compile-time integer reading. -/
theorem Compiler.FrameBinding.total_integer (binding : Compiler.FrameBinding) (read : K → Option E) (fp : K) :
    (binding.total read fp).integer = binding.integer := rfl

/-- A frame map is a lexical environment of exact compiler binding descriptors. -/
abbrev FrameMap := List (String × Compiler.FrameBinding)

/-- Find the closest descriptor, retaining scalar versus buffer shape and integer metadata. -/
def FrameMap.lookup (map : FrameMap) (name : String) : Option Compiler.FrameBinding :=
  (map.find? (fun entry => entry.1 == name)).map Prod.snd

/-- Interpret every lexical binding while leaving unused cells and pointer origins unconstrained. -/
def FrameMap.environment (map : FrameMap) (read : K → Option E) (fp : K) : Env :=
  map.map fun (name, binding) => (name, binding.total read fp)

/-- Descriptor lookup and concrete source lookup commute, including shadowing and absent names. -/
theorem FrameMap.lookup_environment (map : FrameMap) (read : K → Option E) (fp : K) (name : String) :
    Dsl.lookup (map.environment read fp) name = (map.lookup name).map (fun binding => binding.total read fp) := by
  induction map with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨other, binding⟩
    by_cases same : other == name
    · simp only [environment, List.map_cons, Dsl.lookup, FrameMap.lookup,
        List.find?_cons, same, Option.map_some]
    · simpa only [environment, List.map_cons, Dsl.lookup, FrameMap.lookup,
        List.find?_cons, same, Bool.false_eq_true, ↓reduceIte] using ih

/-- A simulation environment preserves every source name, integer reading and exact physical location. -/
def FrameMap.Represents (map : FrameMap) (env : Env) (read : K → Option E) (fp : K) : Prop :=
  ∀ name, Dsl.lookup env name = (map.lookup name).map (fun binding => binding.total read fp)

/-- The directly interpreted frame map satisfies its exact environment invariant. -/
theorem FrameMap.represents_environment (map : FrameMap) (read : K → Option E) (fp : K) :
    map.Represents (map.environment read fp) read fp := map.lookup_environment read fp

/-- Binding a checked location preserves the exact source environment invariant. -/
theorem FrameMap.Represents.bind {map : FrameMap} {env : Env} {read : K → Option E} {fp : K}
    (represents : map.Represents env read fp) (name : String) (binding : Compiler.FrameBinding)
    (value : Value) (same : (binding.total read fp).value = value) :
    FrameMap.Represents ((name, binding) :: map) (Dsl.bind env name value binding.integer) read fp := by
  intro query
  by_cases equal : name == query
  · simp only [Dsl.lookup, Dsl.bind, FrameMap.lookup, List.find?_cons, equal,
      Option.map_some]
    congr 1
    exact congrArg (fun value => Binding.mk value binding.integer) same.symm
  · simpa only [Dsl.lookup, Dsl.bind, FrameMap.lookup, List.find?_cons, equal,
      Bool.false_eq_true, ↓reduceIte] using represents query

/-- An accepted stack allocation fixes its exact frame offset without an addressability guard. -/
def stackAllocation (map : FrameMap) (name : String) (offset size : Nat) : FrameMap :=
  (name, ⟨none, .stack offset size⟩) :: map

/-- Stack allocation simulates the source operation at the certificate's exact physical run. -/
theorem stackAllocation_sound (ast : Ast) (read : K → Option E) (fp : K)
    (map : FrameMap) (env : Env) (represents : map.Represents env read fp)
    (line : Nat) (name : String) (offset size : Nat) :
    ∃ next, Statement ast read env (.let_ line name (.stackBuf size)) (.next next) ∧
      (stackAllocation map name offset size).Represents next read fp := by
  refine ⟨bind env name (.buffer (fp * gpow offset) size) none, ?_, ?_⟩
  · exact .let_ (by intro es h; cases h) .stack
  · exact represents.bind name ⟨none, .stack offset size⟩ _ rfl

/-- A heap pointer is bound as advice even when its allocation origin is not readable. -/
def heapAllocation (map : FrameMap) (name : String) (location : Compiler.Location) : FrameMap :=
  (name, ⟨none, location⟩) :: map

/-- Static heap allocation accepts an arbitrary scalar location value and certifies no unused accesses. -/
theorem heapAllocation_sound (ast : Ast) (read : K → Option E) (fp : K)
    (map : FrameMap) (env : Env) (represents : map.Represents env read fp)
    (line : Nat) (name : String) (offset size : Nat) :
    ∃ next, Statement ast read env (.let_ line name (.heapBuf size)) (.next next) ∧
      (heapAllocation map name (.scalar offset)).Represents next read fp := by
  let value := (read (fp * gpow offset)).getD 0
  refine ⟨bind env name (.scalar value) none, .let_ (by intro es h; cases h) .heap, ?_⟩
  apply represents.bind name ⟨none, .scalar offset⟩ (.scalar value)
  cases h : read (fp * gpow offset) <;> simp only [Compiler.FrameBinding.total,
    Compiler.Location.eval, Compiler.Location.defaultValue, h, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, value]

/-- An exact stack descriptor supplies a source variable denoting that physical run. -/
theorem FrameMap.Represents.stack {ast : Ast} {map : FrameMap} {env : Env} {read : K → Option E} {fp : K}
    (represents : map.Represents env read fp) (name : String) (offset size : Nat) (int : Option Nat)
    (located : map.lookup name = some ⟨int, .stack offset size⟩) :
    Eval ast read env (.var name) (.buffer (fp * gpow offset) size) := by
  have found := represents name
  rw [located] at found
  exact Eval.var found

/-- An actual indexed read, rather than allocation, supplies the buffer's addressability premise. -/
theorem FrameMap.Represents.stackIndex {ast : Ast} {map : FrameMap} {env : Env} {read : K → Option E} {fp : K}
    (represents : map.Represents env read fp) (name : String) (offset size index : Nat) (int : Option Nat)
    (located : map.lookup name = some ⟨int, .stack offset size⟩)
    (bound : index < size) (literalBound : index < 2 ^ 128) (value : E)
    (accessed : read (fp * gpow offset * gpow index) = some value) :
    Eval ast read env (.index (.var name) (.lit index)) (.scalar value) :=
  .stackIndex (represents.stack name offset size int located)
    (by simp only [integer, bounded, literalBound, ↓reduceIte]) bound accessed

end LeanVmSecurity.Recursion.Translation.Dsl

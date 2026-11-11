/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Addressing
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Environment

/-! Source exponent assertions justify the reader's exact bounded count decoding. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation

/-- A source variable evaluation agrees with the exact binding retained by simulation. -/
theorem variable_value (ast : Dsl.Ast) (read : K → Option E) (env : Dsl.Env)
    (name : String) (binding : Dsl.Binding) (value : Dsl.Value)
    (found : Dsl.lookup env name = some binding) (evaluated : Dsl.Eval ast read env (.var name) value) :
    value = binding.value := by
  cases evaluated with
  | var actual =>
    have same := Option.some.inj (found.symm.trans actual)
    cases same
    rfl
  | array absent _ => rw [found] at absent; cases absent
  | intOnly _ shape =>
    obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape

/-- Evaluating an indexed source buffer reads exactly the buffer address retained by simulation. -/
theorem source_stack_read (ast : Dsl.Ast) (read : K → Option E) (env : Dsl.Env)
    (name : String) (binding : Dsl.Binding) (base : K) (size index : Nat) (expr : Dsl.Expr) (value : E)
    (found : Dsl.lookup env name = some binding) (buffer : binding.value = .buffer base size)
    (integer : Dsl.integer ast env expr = some index)
    (evaluated : Dsl.Eval ast read env (.index (.var name) expr) (.scalar value)) :
    index < size ∧ read (base * gpow index) = some value := by
  cases evaluated with
  | stackIndex selected actual bound accessed =>
      have same := (variable_value ast read env name binding _ found selected).trans buffer
      rcases Dsl.Value.buffer.inj same with ⟨rfl, rfl⟩
      have indexEq := Option.some.inj (actual.symm.trans integer)
      cases indexEq
      exact ⟨bound, accessed⟩
  | arrayIndex selected _ _ =>
      have same := (variable_value ast read env name binding _ found selected).trans buffer
      cases same
  | heapIndex selected _ _ _ =>
      have same := (variable_value ast read env name binding _ found selected).trans buffer
      cases same
  | intOnly _ shape =>
      obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape

/-- A source count assertion reads the identical buffer cell that the theorem-facing reader decodes. -/
theorem source_stack_count {κ : Nat} (ast : Dsl.Ast) (image : MemImage κ) (small : κ < 64)
    (env : Dsl.Env) (name : String) (binding : Dsl.Binding) (base : K)
    (size index line bound : Nat) (expr : Dsl.Expr)
    (space : bound ≤ 2 ^ κ) (found : Dsl.lookup env name = some binding)
    (buffer : binding.value = .buffer base size) (integer : Dsl.integer ast env expr = some index)
    (assertion : Dsl.Statement ast image.read env
      (.assertLt line (.index (.var name) expr) (.const bound)) (.next env)) :
    ∃ count, count < bound ∧
      (Memory.mk (imageBytes image) κ).cellAt (ofK base) index = .ok (ofK (gpow count)) ∧
      (Memory.mk (imageBytes image) κ).count (ofK (gpow count)) bound = .ok count := by
  cases assertion with
  | assertLt evaluated less =>
      obtain ⟨_, accessed⟩ := source_stack_read ast image.read env name binding base size index expr _
        found buffer integer evaluated
      refine ⟨_, less, memory_cellAt_of_read image small base index _ accessed, ?_⟩
      rw [Memory.count, Memory.log_of_power (Memory.mk (imageBytes image) κ) small
        ⟨_, Nat.lt_of_lt_of_le less space⟩]
      simp only [less, ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-- The guest's actual source assertion supplies exactly the count accepted by the reader. -/
theorem source_count (ast : Dsl.Ast) (read : K → Option E) (env : Dsl.Env) (name : String)
    (binding : Dsl.Binding) (value : E) (line bound : Nat) (memory : Memory)
    (small : memory.logSize < 64) (space : bound ≤ memory.size)
    (found : Dsl.lookup env name = some binding) (scalar : binding.value = .scalar value)
    (assertion : Dsl.Statement ast read env (.assertLt line (.var name) (.const bound)) (.next env)) :
    ∃ count, count < bound ∧ value = ofK (gpow count) ∧ memory.count value bound = .ok count := by
  cases assertion with
  | assertLt evaluated less =>
    have same := (variable_value ast read env name binding _ found evaluated).trans scalar
    have valueEq := (Dsl.Value.scalar.inj same).symm
    refine ⟨_, less, valueEq, ?_⟩
    rw [valueEq]
    have indexBound := Nat.lt_of_lt_of_le less space
    rw [Memory.count, Memory.log_of_power memory small ⟨_, indexBound⟩]
    simp only [less, ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-- The guest's bounded product-exponent assertion enforces the reader's ordinary total-count guard. -/
theorem total_claim_count_of_power (nx dx ns ds total : Nat)
    (nxBound : nx < GuestLayout.maxClaims) (dxBound : dx < GuestLayout.maxClaims)
    (nsBound : ns < GuestLayout.maxClaims) (dsBound : ds < GuestLayout.maxClaims)
    (totalBound : total < GuestLayout.maxClaims)
    (product : ofK (gpow nx) * ofK (gpow dx) * ofK (gpow ns) * ofK (gpow ds) = ofK (gpow total)) :
    nx + dx + ns + ds < GuestLayout.maxClaims := by
  have encoded : gpow (nx + dx + ns + ds) = gpow total := by
    apply ofK_injective
    simpa only [gpow, pow_add, ofK_mul] using product
  have sumBound : nx + dx + ns + ds < 2 ^ 64 - 1 := by
    change nx < 65536 at nxBound
    change dx < 65536 at dxBound
    change ns < 65536 at nsBound
    change ds < 65536 at dsBound
    omega
  have exponentBound : total < 2 ^ 64 - 1 := by
    change total < 65536 at totalBound
    omega
  have same := gpow_injOn sumBound exponentBound encoded
  rw [same]
  exact totalBound

/-- A checked scalar-frame binding and the guest's assertion establish the actual count cell's read. -/
theorem source_frame_count {κ : Nat} (ast : Dsl.Ast) (image : MemImage κ) (small : κ < 64)
    (map : Dsl.FrameMap) (env : Dsl.Env) (fp : K) (name : String) (offset line bound : Nat)
    (represented : map.Represents env image.read fp)
    (located : map.lookup name = some ⟨none, .scalar offset⟩) (space : bound ≤ 2 ^ κ)
    (assertion : Dsl.Statement ast image.read env
      (.assertLt line (.var name) (.const bound)) (.next env)) :
    ∃ count, count < bound ∧
      (Memory.mk (imageBytes image) κ).cellAt (ofK fp) offset = .ok (ofK (gpow count)) ∧
      (Memory.mk (imageBytes image) κ).count (ofK (gpow count)) bound = .ok count := by
  have found : Dsl.lookup env name = some
      ((⟨none, .scalar offset⟩ : Dsl.Compiler.FrameBinding).total image.read fp) := by
    rw [represented name, located]
    rfl
  cases assertion with
  | assertLt evaluated less =>
      rename_i count
      have same := variable_value ast image.read env name _ _ found evaluated
      have accessed : image.read (fp * gpow offset) = some (ofK (gpow count)) := by
        cases actual : image.read (fp * gpow offset) with
        | none =>
            simp only [Dsl.Compiler.FrameBinding.total, Dsl.Compiler.Location.eval, actual,
              Option.map_none, Dsl.Compiler.Location.defaultValue, Option.getD_none,
              Dsl.Value.scalar.injEq] at same
            have impossible := congrArg (fun value : E => value.limb 0) same
            simp only [limb_ofK, Fin.val_zero, ↓reduceIte, limb_zero] at impossible
            exact (gpow_ne_zero _ impossible).elim
        | some value =>
            simp only [Dsl.Compiler.FrameBinding.total, Dsl.Compiler.Location.eval, actual,
              Option.map_some, Option.getD_some, Dsl.Value.scalar.injEq] at same
            exact congrArg some same.symm
      refine ⟨_, less, memory_cellAt_of_read image small fp offset _ accessed, ?_⟩
      rw [Memory.count, Memory.log_of_power (Memory.mk (imageBytes image) κ) small
        ⟨_, Nat.lt_of_lt_of_le less space⟩]
      simp only [less, ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-- Every claim-count source check decodes in the semantic memory domain fixed by the execution. -/
theorem source_meta_count (ast : Dsl.Ast) (read : K → Option E) (env : Dsl.Env) (name : String)
    (binding : Dsl.Binding) (value : E) (line : Nat) (memory : Memory)
    (small : memory.logSize < 64) (minimum : 2 ^ minLogMem ≤ memory.size)
    (found : Dsl.lookup env name = some binding) (scalar : binding.value = .scalar value)
    (assertion : Dsl.Statement ast read env
      (.assertLt line (.var name) (.const GuestLayout.maxClaims)) (.next env)) :
    ∃ count, count < GuestLayout.maxClaims ∧ value = ofK (gpow count) ∧
      memory.count value GuestLayout.maxClaims = .ok count := by
  exact source_count ast read env name binding value line GuestLayout.maxClaims memory
    small minimum found scalar assertion

end LeanVmSecurity.Recursion.GuestReader

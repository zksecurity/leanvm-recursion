/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractCalls

/-! Exact lexical-map agreement compares all visible descriptors while retaining harmless shadowed bindings. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- An absent lexical name has no compiler descriptor, including in maps with shadowing. -/
theorem FrameMap.lookup_none_of_absent (map : FrameMap) (name : String)
    (absent : name ∉ map.map Prod.fst) : map.lookup name = none := by
  induction map with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨other, binding⟩
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    have different : (other == name) = false := by simpa only [beq_eq_false_iff_ne] using Ne.symm absent.1
    simpa only [FrameMap.lookup, List.find?_cons, different, Bool.false_eq_true, ↓reduceIte] using ih absent.2

/-- Exact visible descriptors must agree for every lexical name in either map. -/
def FrameMap.agrees (left right : FrameMap) : Bool :=
  ((left ++ right).map Prod.fst).all fun name => decide (left.lookup name = right.lookup name)

/-- Finite map agreement proves equality of every lookup, including names absent from both maps. -/
theorem FrameMap.agrees_lookup (left right : FrameMap) (checked : left.agrees right = true)
    (name : String) : left.lookup name = right.lookup name := by
  by_cases member : name ∈ (left ++ right).map Prod.fst
  · exact of_decide_eq_true (List.all_eq_true.mp checked name member)
  · simp only [List.map_append, List.mem_append, not_or] at member
    rw [lookup_none_of_absent left name member.1, lookup_none_of_absent right name member.2]

/-- Map agreement preserves the original environment's exact values, physical buffer bases and integer readings. -/
theorem FrameMap.agrees_represents (left right : FrameMap) (checked : left.agrees right = true)
    (env : Env) (read : K → Option E) (fp : K) (represented : left.Represents env read fp) :
    right.Represents env read fp := by
  intro name
  rw [represented name, left.agrees_lookup right checked name]

end LeanVmSecurity.Recursion.Translation.Dsl

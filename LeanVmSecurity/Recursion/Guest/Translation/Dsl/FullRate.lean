/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Duplex

/-! Full-rate overwrite duplexes bind all eight rate words and all five capacity words. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.FullRate
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- An explicit four-word tail fills every rate cell without an omitted-zero premise. -/
theorem sound (read : K → Option E) (a b tail out cap : Value) (inputs outputs : Fin 13 → E)
    (left : words read a = some [inputs 0, inputs 1])
    (right : words read b = some [inputs 2, inputs 3])
    (tailWords : words read tail = some [inputs 4, inputs 5, inputs 6, inputs 7])
    (capacity : suffixWords read cap 5 = some [inputs 8, inputs 9, inputs 10, inputs 11, inputs 12])
    (size : RunSize cap 5 ∨ RunSize cap 13)
    (output : Output read out outputs)
    (relation : KeccakCells false false inputs outputs) :
    KeccakCall read "keccak" [a, b, out, .keyword "tail" tail, .keyword "cap" cap] := by
  simp only [KeccakCall, ↓reduceIte]
  refine ⟨a, b, out, [.keyword "tail" tail, .keyword "cap" cap], [inputs 0, inputs 1], [inputs 2, inputs 3],
    some tail, none, some cap, rfl, left, rfl, right, rfl, rfl, rfl, rfl,
    [inputs 4, inputs 5, inputs 6, inputs 7], ⟨tailWords, rfl⟩, ?_, ?_⟩
  · intro x member
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact relation.1 0
    · exact relation.1 1
    · exact relation.1 2
    · exact relation.1 3
    · exact relation.1 4
    · exact relation.1 5
    · exact relation.1 6
    · exact relation.1 7
  · refine ⟨[inputs 8, inputs 9, inputs 10, inputs 11, inputs 12], rfl, capacity, size, ?_, ?_⟩
    · intro x member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · exact relation.1 8
      · exact relation.1 9
      · exact relation.1 10
      · exact relation.1 11
      · exact relation.1 12
    · have assembled : (fun i : Fin 13 =>
          ([inputs 0, inputs 1] ++ [inputs 2, inputs 3] ++ [inputs 4, inputs 5, inputs 6, inputs 7] ++
            List.replicate (8 - ([inputs 0, inputs 1] ++ [inputs 2, inputs 3] ++ [inputs 4, inputs 5, inputs 6, inputs 7]).length) 0 ++ [inputs 8, inputs 9, inputs 10, inputs 11, inputs 12])[i.val]?.getD 0) = inputs := by
        funext i
        fin_cases i <;> rfl
      change Output read out (stateToCells false (keccakState (cellsToState false _)))
      rw [assembled, ← funext relation.2]
      exact output

end LeanVmSecurity.Recursion.Translation.Dsl.FullRate

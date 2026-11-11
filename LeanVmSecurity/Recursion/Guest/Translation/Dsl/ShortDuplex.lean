/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.KeccakFacts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Semantics

/-! Four-word source duplex calls agree with an actual Keccak instruction only with all omitted rate cells proved zero. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ShortDuplex
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The actual permutation relation and exact source operand reads establish the complete short overwrite-duplex intrinsic. -/
theorem sound (read : K → Option E) (a b out cap : Value) (inputs outputs : Fin 13 → E)
    (left : words read a = some [inputs 0, inputs 1])
    (right : words read b = some [inputs 2, inputs 3])
    (capacity : suffixWords read cap 5 = some [inputs 8, inputs 9, inputs 10, inputs 11, inputs 12])
    (size : RunSize cap 5 ∨ RunSize cap 13)
    (output : Output read out outputs)
    (relation : KeccakCells false false inputs outputs)
    (zeroTail : ∀ i : Fin 4, inputs ⟨4 + i.val, by omega⟩ = 0) :
    KeccakCall read "keccak" [a, b, out, .keyword "cap" cap] := by
  simp only [KeccakCall, ↓reduceIte]
  refine ⟨a, b, out, [.keyword "cap" cap], [inputs 0, inputs 1], [inputs 2, inputs 3], none, none, some cap,
    rfl, left, rfl, right, rfl, rfl, rfl, rfl, [], rfl, ?_, ?_⟩
  · intro x member
    simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact relation.1 0
    · exact relation.1 1
    · exact relation.1 2
    · exact relation.1 3
  · refine ⟨[inputs 8, inputs 9, inputs 10, inputs 11, inputs 12], rfl, capacity, size, ?_, ?_⟩
    · intro x member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · exact relation.1 8
      · exact relation.1 9
      · exact relation.1 10
      · exact relation.1 11
      · exact relation.1 12
    · change Output read out (stateToCells false (keccakState (cellsToState false (KeccakFacts.shortDuplexInputs inputs))))
      rw [← KeccakFacts.shortDuplex_permutation inputs outputs relation zeroTail]
      exact output

end LeanVmSecurity.Recursion.Translation.Dsl.ShortDuplex

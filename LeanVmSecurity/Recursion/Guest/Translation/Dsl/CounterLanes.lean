/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CounterStream
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeLanes

/-! Symbolic partial-counter lanes retain each complete cell and the exact padding within the terminal cell. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.CounterLanes
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Full cells precede the counter's four low bytes and its exact domain and final padding bits. -/
def message (count : Nat) (terms : Fin (count + 1) → Term) (index : Nat) : Term :=
  if early : index < 2 * count then .limb (terms ⟨index / 2, by omega⟩) ⟨index % 2, by omega⟩
  else .add
    (if index = 2 * count then .add (.limb (terms (Fin.last count)) 0)
      (.constant (SpongeLanes.value 0x100000000)) else .constant 0)
    (.constant (SpongeLanes.value (if index + 1 = 17 * (2 * count / 17 + 1) then 0x8000000000000000 else 0)))

/-- Every checked symbolic lane equals the source's exact truncated byte stream. -/
theorem message_sound (count : Nat) (terms : Fin (count + 1) → Term) (cells : Fin (count + 1) → E)
    (read : K → Option E) (fp : K) (accessed : ∀ i, (terms i).eval read fp = some (cells i))
    (within : ByteBound.Within32 (cells (Fin.last count))) (index : Nat)
    (bound : index < 17 * (2 * count / 17 + 1)) :
    (message count terms index).eval read fp = some (SpongeLanes.value
      (messageLane (CounterStream.bytes (List.ofFn fun i : Fin count => cells i.castSucc) (cells (Fin.last count))) (8 * index))) := by
  have lane := CounterStream.lane (List.ofFn fun i : Fin count => cells i.castSucc)
    (cells (Fin.last count)) within index (by simpa only [List.length_ofFn] using bound)
  simp only [List.length_ofFn, List.getElem_ofFn] at lane
  rw [lane]
  unfold message
  split
  · simp only [Term.eval, accessed, Option.map_some, SpongeLanes.value, wordLane_laneWord]
    rfl
  · by_cases first : index = 2 * count
    · simp only [first, ↓reduceIte, Term.eval, accessed, Option.map_some]
      rw [SpongeLanes.value_xor, SpongeLanes.value_xor]
      rfl
    · simp only [first, ↓reduceIte, Term.eval]
      rw [SpongeLanes.value_xor]
      change some (0 + _) = some (_ + _)
      rfl

end LeanVmSecurity.Recursion.Translation.Dsl.CounterLanes

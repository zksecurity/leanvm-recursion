/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeChain
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeWords
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeStream

/-! Symbolic sponge lanes retain their exact coefficient, block offset and ordinary byte padding. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SpongeLanes
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The exact field representation of a single 64-bit permutation lane. -/
def value (lane : UInt64) : E := ofK (wordLane lane)

/-- Lane values preserve XOR as extension-field addition. -/
theorem value_xor (left right : UInt64) : value (left ^^^ right) = value left + value right := by
  change ofK (wordLane left + wordLane right) = _
  exact ofK_add _ _

/-- Physical lane selection follows both the rate alignment and the capacity boundary. -/
def physical (odd : Bool) (terms : Fin 13 → Term) (lane : Fin 25) : Term :=
  let shifted := if odd || decide (17 ≤ lane.val) then lane.val + 1 else lane.val
  .limb (terms ⟨shifted / 2, by dsimp [shifted]; split <;> omega⟩) ⟨shifted % 2, by omega⟩

/-- The selected physical coefficient has exactly the lane bits unpacked by the VM semantics. -/
theorem physical_sound (odd : Bool) (terms : Fin 13 → Term) (cells : Fin 13 → E)
    (read : K → Option E) (fp : K) (accessed : ∀ i, (terms i).eval read fp = some (cells i)) (lane : Fin 25) :
    (physical odd terms lane).eval read fp = some (value (cellsToState odd cells lane)) := by
  simp only [physical, Term.eval, accessed, Option.map_some, value, cellsToState, wordLane_laneWord]

/-- A source lane retains either its original word coefficient or its exact ordinary padding bits. -/
def message (finalize : Bool) (count : Nat) (terms : Fin count → Term) (index : Nat) : Term :=
  if early : index < 2 * count then .limb (terms ⟨index / 2, by omega⟩) ⟨index % 2, by omega⟩
  else .constant (value (if finalize then ((if index = 2 * count then 1 else 0) ^^^
    (if index + 1 = 17 * SpongeStream.blocks finalize count then 0x8000000000000000 else 0)) else 0))

/-- Exact source coefficients and literal padding reconstruct every selected rate lane of the complete stream. -/
theorem message_sound (finalize : Bool) (count : Nat) (terms : Fin count → Term) (cells : Fin count → E)
    (read : K → Option E) (fp : K) (accessed : ∀ i, (terms i).eval read fp = some (cells i))
    (index : Nat) (bound : index < 17 * SpongeStream.blocks finalize count) :
    (message finalize count terms index).eval read fp =
      some (value (messageLane (SpongeStream.bytes finalize (List.ofFn cells)) (8 * index))) := by
  have lane := SpongeStream.lane finalize (List.ofFn cells) index (by simpa only [List.length_ofFn] using bound)
  simp only [List.length_ofFn] at lane
  rw [lane]
  unfold message
  split
  · simp only [Term.eval, accessed, Option.map_some, List.getElem_ofFn, value, wordLane_laneWord]
  · simp only [Term.eval]

/-- A checked physical-lane equality identifies the corresponding exact 64-bit source value. -/
theorem equality_sound (premises : List Equation) (left right : Term) (proof : EqualityProof)
    (checked : checkTermEq premises left right proof = true)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (actual expected : UInt64) (leftEval : left.eval read fp = some (value actual))
    (rightEval : right.eval read fp = some (value expected)) : actual = expected := by
  obtain ⟨x, first, second⟩ := checkTermEq_sound premises left right proof read fp valid checked
  have equal : value actual = value expected := Option.some.inj (leftEval.symm.trans (first.trans (second.symm.trans rightEval)))
  have words := ofK_injective equal
  exact (congrArg laneWord words).trans (laneWord_wordLane expected)

end LeanVmSecurity.Recursion.Translation.Dsl.SpongeLanes

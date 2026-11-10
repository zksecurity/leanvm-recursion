/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Constraints
public import LeanVmSecurity.Recursion.Guest.Translation.VC

/-! Keccak lowering retains all actual cell reads and requires explicit zero tails for omitted source rate cells. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.KeccakFacts
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Successful consecutive reading supplies each exact exponent-addressed cell. -/
theorem readCells_read (read : K → Option E) (fp base : K) (n : Nat) (cells : Fin n → E)
    (accessed : readCells read fp base n = some cells) (i : Fin n) :
    read (fp * (base * gpow i.val)) = some (cells i) := by
  induction n generalizing base with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨head, first, rest⟩ := Option.bind_eq_some_iff.mp accessed
    obtain ⟨tail, tailRead, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.val_zero, Fin.cases_zero, pow_zero, mul_one] using first
    · have next := ih (g * base) tail tailRead j
      simpa only [Fin.val_succ, Fin.cases_succ, gpow_succ, mul_assoc, mul_left_comm g base] using next

/-- Each input cell retains its actual independent or consecutive instruction offset. -/
def inputOffset (om : Fin 4 → K) (tail b8 cap : K) (i : Fin 13) : K :=
  if h : i.val < 4 then om ⟨i.val, h⟩
  else if i.val < 8 then tail * gpow (i.val - 4)
  else if i.val = 8 then b8 else cap * gpow (i.val - 9)

/-- Successful Keccak input decoding supplies all thirteen exact demanded cells. -/
theorem readKeccakInputs_read (read : K → Option E) (fp : K) (om : Fin 4 → K) (tail b8 cap : K)
    (inputs : Fin 13 → E) (accessed : readKeccakInputs read fp om tail b8 cap = some inputs) :
    ∀ i, read (fp * inputOffset om tail b8 cap i) = some (inputs i) := by
  obtain ⟨m0, h0, rest⟩ := Option.bind_eq_some_iff.mp accessed
  obtain ⟨m1, h1, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨m2, h2, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨m3, h3, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨tails, ht, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨last, hl, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨caps, hc, same⟩ := Option.bind_eq_some_iff.mp rest
  cases same
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact readCells_read read fp tail 4 tails ht 0
  · exact readCells_read read fp tail 4 tails ht 1
  · exact readCells_read read fp tail 4 tails ht 2
  · exact readCells_read read fp tail 4 tails ht 3
  · exact hl
  · exact readCells_read read fp cap 4 caps hc 0
  · exact readCells_read read fp cap 4 caps hc 1
  · exact readCells_read read fp cap 4 caps hc 2
  · exact readCells_read read fp cap 4 caps hc 3


/-- Every executed Keccak instruction establishes its exact input reads, canonicality, output reads and full permutation relation. -/
theorem instruction_sound (read : K → Option E) (regs next : Regs K) (om : Fin 4 → K)
    (tail b8 cap out : K) (oddIn oddOut : Bool)
    (executed : executeWith read regs (.keccak om tail b8 cap out oddIn oddOut) = some next) :
    ∃ inputs outputs : Fin 13 → E,
      (∀ i, read (regs.fp * inputOffset om tail b8 cap i) = some (inputs i)) ∧
      (∀ i, read (regs.fp * (out * gpow i.val)) = some (outputs i)) ∧
      KeccakCells oddIn oddOut inputs outputs ∧ next = regs.next := by
  have vc : instructionVC read regs (.keccak om tail b8 cap out oddIn oddOut) (fun result =>
      ∃ inputs outputs : Fin 13 → E,
        (∀ i, read (regs.fp * inputOffset om tail b8 cap i) = some (inputs i)) ∧
        (∀ i, read (regs.fp * (out * gpow i.val)) = some (outputs i)) ∧
        KeccakCells oddIn oddOut inputs outputs ∧ result = regs.next) := by
    intro inputs inputRead outputs outputRead relation
    exact ⟨inputs, outputs, readKeccakInputs_read read regs.fp om tail b8 cap inputs inputRead,
      readCells_read read regs.fp out 13 outputs outputRead, relation, rfl⟩
  exact (instructionVC_iff _ _ _ _).mp vc next executed

/-- Four explicit source rate cells leave exactly four omitted cells before the five-cell capacity suffix. -/
def shortDuplexInputs (inputs : Fin 13 → E) : Fin 13 → E := fun i =>
  [inputs 0, inputs 1, inputs 2, inputs 3, 0, 0, 0, 0,
    inputs 8, inputs 9, inputs 10, inputs 11, inputs 12][i.val]?.getD 0


/-- Replacing omitted rate cells by source zeros requires a proved zero for every actual omitted cell. -/
theorem shortDuplexInputs_eq (inputs : Fin 13 → E)
    (zeroTail : ∀ i : Fin 4, inputs ⟨4 + i.val, by omega⟩ = 0) :
    shortDuplexInputs inputs = inputs := by
  funext i
  fin_cases i <;> try rfl
  · exact (zeroTail 0).symm
  · exact (zeroTail 1).symm
  · exact (zeroTail 2).symm
  · exact (zeroTail 3).symm


/-- The short overwrite-duplex permutation agrees with the VM only after all four omitted rate cells are proved zero. -/
theorem shortDuplex_permutation (inputs outputs : Fin 13 → E)
    (relation : KeccakCells false false inputs outputs)
    (zeroTail : ∀ i : Fin 4, inputs ⟨4 + i.val, by omega⟩ = 0) :
    outputs = stateToCells false (keccakState (cellsToState false (shortDuplexInputs inputs))) := by
  rw [shortDuplexInputs_eq inputs zeroTail]
  funext i
  exact relation.2 i

end LeanVmSecurity.Recursion.Translation.Dsl.KeccakFacts

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Keccak
public import LeanVmSecurity.Instance.Claims

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 400000

/-! The two-segment GKR chain implies the VM's full Keccak row relation. -/

@[expose] public section

namespace LeanVmSecurity.Instance

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol

noncomputable section

/-- The input or committed-middle wire state in the packed physical region. -/
def slotState (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (b : Fin (2 ^ (packs layout + 4))) (segment : Fin 2) : KeccakState :=
  fun lane => laneWord (slotWord prog layout q b ⟨25 * segment.val + lane.val, by omega⟩)

/-- GKR starts each segment with the bits of the physical slot state. -/
theorem startState_bits (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (b : Fin (2 ^ (packs layout + 4))) (segment : Fin 2) :
    Keccak.Gkr.startState (bits prog layout q) b segment = stateBits (slotState prog layout q b segment) := by
  funext position
  simp only [Keccak.Gkr.startState, bits, stateBits, wireBit, slotState, wordLane_laneWord]

/-- Packing one wire state's binary lane returns its polynomial-basis word. -/
theorem laneValue_stateBits (state : KeccakState) (lane : Fin 25) :
    Keccak.Gkr.laneValue g (fun bit => stateBits state ⟨64 * lane.val + bit.val, by omega⟩) =
      wordLane (state lane) := by
  have h : (fun bit : Fin 64 => stateBits state ⟨64 * lane.val + bit.val, by omega⟩) =
      wordBits (wordLane (state lane)) := funext fun bit => stateBits_mk state lane.val bit.val lane.isLt bit.isLt
  rw [h]
  exact wordBits_pack _

/-- Packing a segment's final bits recovers the corresponding wire output word. -/
theorem segmentLane_word (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (b : Fin (2 ^ (packs layout + 4))) (segment : Fin 2) (lane : Fin 25) :
    Keccak.Gkr.segmentLane g (bits prog layout q) b segment lane =
      wordLane (wordRounds (12 * segment.val) 12 (by omega) (slotState prog layout q b segment) lane) := by
  have h := segmentState_bits (bits prog layout q) b segment (slotState prog layout q b segment)
    (startState_bits prog layout q b segment) 12 (by decide)
  exact (congrArg (fun state : Fin 1600 → ZMod 2 =>
    Keccak.Gkr.laneValue g (fun bit => state ⟨64 * lane.val + bit.val, by omega⟩)) h).trans
      (laneValue_stateBits _ lane)

/-- The GKR chain identifies the physical middle state with the first twelve wire rounds. -/
theorem middle_chain (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (b : Fin (2 ^ (packs layout + 4)))
    (chain : ∀ j, Keccak.Gkr.segmentState (bits prog layout q) b 0 12 (by decide) j =
      Keccak.Gkr.startState (bits prog layout q) b 1 j) :
    slotState prog layout q b 1 = wordRounds 0 12 (by decide) (slotState prog layout q b 0) := by
  apply stateBits_injective
  have h := funext chain
  rw [segmentState_bits _ _ _ _ (startState_bits prog layout q b 0), startState_bits] at h
  exact h.symm

/-- Flattening a Keccak row places its input lanes at columns 40 through 64. -/
theorem elements_input (r : KeccakRow K) (lane : Fin 25) :
    ((toElements r).toList[40 + lane.val]?).getD 0 = r.input[lane.val] := by
  rw [ProvableStruct.toList_toElements]
  simp only [ProvableStruct.componentsToList, toComponents, components, toElements,
    Vector.toList_mk, List.cons_append, List.nil_append]
  rw [Nat.add_comm 40 lane.val]
  simp (disch := omega) only [List.getElem?_cons_succ, List.getElem?_append,
    Vector.length_toList, (show size (fields 4) = 4 from rfl),
    (show size (fields 27) = 27 from rfl), (show size (fields 25) = 25 from rfl),
    Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero]
  simp only [(show ¬ lane.val + 38 < 4 by omega),
    (show ¬ lane.val + 27 < 27 by omega), lane.isLt, ↓reduceIte]
  rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; change lane.val < 25; exact lane.isLt),
    Option.getD_some, Vector.getElem_toList]
  rfl

/-- Clean's input lane field reads the corresponding logical column. -/
theorem decoded_input (prog : Program) (w : Witness prog) (row : Array K) (lane : Fin 25) :
    (valueFromOffset KeccakRow 0 (w.environment .keccak row)).input[lane.val] = row[40 + lane.val]?.getD 0 := by
  have h : toElements (valueFromOffset KeccakRow 0 (w.environment .keccak row)) =
      Vector.mapRange (size KeccakRow) (fun i => (w.environment .keccak row).get (0 + i)) :=
    ProvableType.toElements_fromElements _
  have equal := congrArg (fun v : Vector K (size KeccakRow) => (v.toList[40 + lane.val]?).getD 0) h
  rw [elements_input] at equal
  rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; change 40 + lane.val < 115; omega),
    Option.getD_some, Vector.getElem_toList, Vector.getElem_mapRange] at equal
  simpa only [Witness.environment, reduceCtorEq, ↓reduceIte, Environment.fromArray, Nat.zero_add] using equal

/-- Flattening a Keccak row places its middle lanes at columns 65 through 89. -/
theorem elements_middle (r : KeccakRow K) (lane : Fin 25) :
    ((toElements r).toList[65 + lane.val]?).getD 0 = r.middle[lane.val] := by
  rw [ProvableStruct.toList_toElements]
  simp only [ProvableStruct.componentsToList, toComponents, components, toElements,
    Vector.toList_mk, List.cons_append, List.nil_append]
  rw [Nat.add_comm 65 lane.val]
  simp (disch := omega) only [List.getElem?_cons_succ, List.getElem?_append,
    Vector.length_toList, (show size (fields 4) = 4 from rfl),
    (show size (fields 27) = 27 from rfl), (show size (fields 25) = 25 from rfl),
    Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero]
  simp only [(show ¬ lane.val + 63 < 4 by omega),
    (show ¬ lane.val + 52 < 27 by omega),
    (show ¬ lane.val + 25 < 25 by omega), lane.isLt, ↓reduceIte]
  rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; change lane.val < 25; exact lane.isLt),
    Option.getD_some, Vector.getElem_toList]
  rfl

/-- Clean's middle lane field reads the corresponding logical column. -/
theorem decoded_middle (prog : Program) (w : Witness prog) (row : Array K) (lane : Fin 25) :
    (valueFromOffset KeccakRow 0 (w.environment .keccak row)).middle[lane.val] = row[65 + lane.val]?.getD 0 := by
  have h : toElements (valueFromOffset KeccakRow 0 (w.environment .keccak row)) =
      Vector.mapRange (size KeccakRow) (fun i => (w.environment .keccak row).get (0 + i)) :=
    ProvableType.toElements_fromElements _
  have equal := congrArg (fun v : Vector K (size KeccakRow) => (v.toList[65 + lane.val]?).getD 0) h
  rw [elements_middle] at equal
  rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; change 65 + lane.val < 115; omega),
    Option.getD_some, Vector.getElem_toList, Vector.getElem_mapRange] at equal
  simpa only [Witness.environment, reduceCtorEq, ↓reduceIte, Environment.fromArray, Nat.zero_add] using equal

/-- Flattening a Keccak row places its output lanes at columns 90 through 114. -/
theorem elements_output (r : KeccakRow K) (lane : Fin 25) :
    ((toElements r).toList[90 + lane.val]?).getD 0 = r.output[lane.val] := by
  rw [ProvableStruct.toList_toElements]
  simp only [ProvableStruct.componentsToList, toComponents, components, toElements,
    Vector.toList_mk, List.cons_append, List.nil_append]
  rw [Nat.add_comm 90 lane.val]
  simp (disch := omega) only [List.getElem?_cons_succ, List.getElem?_append,
    Vector.length_toList, (show size (fields 4) = 4 from rfl),
    (show size (fields 27) = 27 from rfl), (show size (fields 25) = 25 from rfl),
    Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero]
  simp only [(show ¬ lane.val + 88 < 4 by omega),
    (show ¬ lane.val + 77 < 27 by omega),
    (show ¬ lane.val + 50 < 25 by omega),
    (show ¬ lane.val + 25 < 25 by omega), lane.isLt, ↓reduceIte]
  rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; change lane.val < 25; exact lane.isLt),
    Option.getD_some, Vector.getElem_toList]
  rfl

/-- Clean's output lane field reads the corresponding logical column. -/
theorem decoded_output (prog : Program) (w : Witness prog) (row : Array K) (lane : Fin 25) :
    (valueFromOffset KeccakRow 0 (w.environment .keccak row)).output[lane.val] = row[90 + lane.val]?.getD 0 := by
  have h : toElements (valueFromOffset KeccakRow 0 (w.environment .keccak row)) =
      Vector.mapRange (size KeccakRow) (fun i => (w.environment .keccak row).get (0 + i)) :=
    ProvableType.toElements_fromElements _
  have equal := congrArg (fun v : Vector K (size KeccakRow) => (v.toList[90 + lane.val]?).getD 0) h
  rw [elements_output] at equal
  rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; change 90 + lane.val < 115; omega),
    Option.getD_some, Vector.getElem_toList, Vector.getElem_mapRange] at equal
  simpa only [Witness.environment, reduceCtorEq, ↓reduceIte, Environment.fromArray, Nat.zero_add] using equal

/-- Decode one complete padded Keccak row into Clean's structured row type. -/
def keccakRow (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (row : Fin (2 ^ layout.height 5)) : KeccakRow K :=
  valueFromOffset KeccakRow 0 ((interpret prog layout q).execution.environment .keccak
    (Array.ofFn fun column : Fin 115 => logicalCell prog layout q 5 row column.val))

/-- A packed input or middle lane is read from its exact physical slot. -/
theorem logicalCell_slot (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (row : Fin (2 ^ layout.height 5)) (slot : Fin 50) :
    logicalCell prog layout q 5 row (40 + slot.val) =
      slotWord prog layout q (keccakIndex layout 5 row rfl) ⟨slot.val, by omega⟩ := by
  have h : packedColumn 5 (40 + slot.val) :=
    ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  rw [logicalCell, dite_eq_left h]
  simp only [keccakSlot, show ¬40 + slot.val < 14 by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- The decoded input state is the first physical twenty-five-slot state. -/
theorem keccakRow_input (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (row : Fin (2 ^ layout.height 5)) :
    keccakLaneState (keccakRow prog layout q row).input =
      slotState prog layout q (keccakIndex layout 5 row rfl) 0 := by
  funext lane
  unfold keccakLaneState keccakRow
  rw [decoded_input]
  have hc : 40 + lane.val < 115 := by omega
  simp only [Array.getElem?_ofFn, hc, ↓reduceDIte, Option.getD_some]
  rw [logicalCell_slot prog layout q row ⟨lane.val, by omega⟩]
  simp only [slotState, Fin.val_zero, Nat.mul_zero, Nat.zero_add]

/-- The decoded middle state is the second physical twenty-five-slot state. -/
theorem keccakRow_middle (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (row : Fin (2 ^ layout.height 5)) :
    keccakLaneState (keccakRow prog layout q row).middle =
      slotState prog layout q (keccakIndex layout 5 row rfl) 1 := by
  funext lane
  unfold keccakLaneState keccakRow
  rw [decoded_middle]
  have hc : 65 + lane.val < 115 := by omega
  simp only [Array.getElem?_ofFn, hc, ↓reduceDIte, Option.getD_some]
  rw [show 65 + lane.val = 40 + (25 + lane.val) by omega,
    logicalCell_slot prog layout q row ⟨25 + lane.val, by omega⟩]
  rfl

/-- The decoded virtual state is the last twelve wire rounds from the physical middle state. -/
theorem keccakRow_output (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (row : Fin (2 ^ layout.height 5)) :
    keccakLaneState (keccakRow prog layout q row).output =
      wordRounds 12 12 (by decide) (slotState prog layout q (keccakIndex layout 5 row rfl) 1) := by
  funext lane
  unfold keccakLaneState keccakRow
  rw [decoded_output]
  have hc : 90 + lane.val < 115 := by omega
  simp only [Array.getElem?_ofFn, hc, ↓reduceDIte, Option.getD_some]
  have hs : ¬ packedColumn 5 (90 + lane.val) := by
    dsimp [packedColumn]; omega
  have hv : (5 : Fin 6).val = 5 ∧ 90 ≤ 90 + lane.val ∧ 90 + lane.val < 115 := by
    change 5 = 5 ∧ _ ∧ _
    omega
  rw [logicalCell, dite_eq_right hs, dite_eq_left hv]
  simp only [Nat.add_sub_cancel_left]
  change laneWord (Keccak.Gkr.segmentLane g (bits prog layout q)
    (keccakIndex layout 5 row rfl) 1 lane) = _
  rw [segmentLane_word, laneWord_wordLane]
  rfl

/-- The two-segment relation supplies Keccak's full row semantics for every executed row. -/
theorem keccak_semantics (prog : Program) (layout : Layout) (q : Whir.Table K (stackVars prog layout))
    (relation : Keccak.Gkr.InputRelation (ofK g)
      (fun b lane => ofK ((((interpret prog layout q).rows 5)[b.val]?.getD #[])[90 + lane.val]?.getD 0))
      (bits prog layout q)) : (interpret prog layout q).execution.KeccakRowsValid := by
  intro row member
  change row ∈ (logicalRows prog layout q 5).take (layout.executed 5) at member
  have mem := List.mem_of_mem_take member
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
  change KeccakRelation (keccakRow prog layout q i)
  unfold KeccakRelation
  rw [keccakRow_input, keccakRow_middle, keccakRow_output]
  have chain := middle_chain prog layout q (keccakIndex layout 5 i rfl)
    (relation.1 (keccakIndex layout 5 i rfl))
  constructor
  · exact chain.trans (wordRounds_middle _)
  · rw [chain, wordRounds_full]

end
end LeanVmSecurity.Instance

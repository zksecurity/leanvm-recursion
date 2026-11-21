/-
  Recursion.ErasureTree.ShiftFixed

  Encodings without closures are left as they are by the shift.
-/

module

public import Recursion.Salted.Decode
public import LeanVM.Cost.FastLib

/-!
# Encodings the shift leaves as they are

`ShiftFixed α`: the shift of function indices (`MachineValue.shift`) leaves every encoding of an
`α` as it is, an encoding holding no closure. The instances cover the inputs and outputs a shifted
program is run on in the tree extractor program: the node extractor's input (a seed, a digest,
leanVM's preimage index, a proof) and output (an execution, if any), and the guest decoder's input
(the guest program and an execution).
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Extraction.Fast Recursion.Salted

@[expose] public section

/-- **The shift leaves every encoding of an `α` as it is.** -/
class ShiftFixed (α : Type) [MachineEncoding α] : Prop where
  fixed : ∀ (k : ℕ) (a : α), MachineValue.shift k (encodeValue a) = encodeValue a

theorem shift_list_fixed {α : Type} [MachineEncoding α] (hf : ∀ (k : ℕ) (a : α),
    MachineValue.shift k (encodeValue a) = encodeValue a) (k : ℕ) (l : List α) :
    (l.map encodeValue).map (MachineValue.shift k) = l.map encodeValue := by
  rw [List.map_map]
  exact List.map_congr_left fun a _ ↦ hf k a

theorem shift_array_map_fixed {α : Type} [MachineEncoding α] (hf : ∀ (k : ℕ) (a : α),
    MachineValue.shift k (encodeValue a) = encodeValue a) (k : ℕ) (xs : Array α) :
    MachineValue.shift k (.array (xs.map encodeValue)) = .array (xs.map encodeValue) := by
  rw [shift_array]
  congr 1
  apply Array.ext'
  simp only [Array.toList_map, List.map_map]
  exact List.map_congr_left fun a _ ↦ hf k a

instance : ShiftFixed ℕ := ⟨fun _ _ ↦ rfl⟩
instance : ShiftFixed UInt64 := ⟨fun _ _ ↦ rfl⟩
instance : ShiftFixed UInt8 := ⟨fun _ _ ↦ rfl⟩
instance : ShiftFixed K := ⟨fun _ _ ↦ rfl⟩
instance {n : ℕ} : ShiftFixed (Fin n) := ⟨fun _ _ ↦ rfl⟩
instance {w : ℕ} : ShiftFixed (BitVec w) := ⟨fun _ _ ↦ rfl⟩
instance : ShiftFixed Bool := ⟨fun k b ↦ shift_ofBool k b⟩
instance : ShiftFixed E := ⟨fun _ _ ↦ rfl⟩

instance {α : Type} [MachineEncoding α] [ShiftFixed α] : ShiftFixed (List α) :=
  ⟨fun k l ↦ by
    show MachineValue.shift k (MachineValue.ofList (l.map encodeValue)) = _
    rw [shift_ofList, shift_list_fixed ShiftFixed.fixed]
    rfl⟩

instance {α : Type} [MachineEncoding α] [ShiftFixed α] : ShiftFixed (Option α) :=
  ⟨fun k o ↦ by
    cases o with
    | none => rfl
    | some a =>
      show MachineValue.shift k (.constructor 1 [encodeValue a]) = _
      rw [shift_constructor, List.map_cons, List.map_nil, ShiftFixed.fixed]
      rfl⟩

instance {α β : Type} [MachineEncoding α] [ShiftFixed α] [MachineEncoding β] [ShiftFixed β] :
    ShiftFixed (α × β) :=
  ⟨fun k p ↦ by
    show MachineValue.shift k (.constructor 0 [encodeValue p.1, encodeValue p.2]) = _
    rw [shift_constructor, List.map_cons, List.map_cons, List.map_nil, ShiftFixed.fixed,
      ShiftFixed.fixed]
    rfl⟩

instance {α : Type} [MachineEncoding α] [ShiftFixed α] : ShiftFixed (Array α) :=
  ⟨fun k xs ↦ shift_array_map_fixed ShiftFixed.fixed k xs⟩

instance {α : Type} [MachineEncoding α] [ShiftFixed α] {n : ℕ} : ShiftFixed (Vector α n) :=
  ⟨fun k v ↦ shift_array_map_fixed ShiftFixed.fixed k v.toArray⟩

theorem shift_encodeFiniteFunction {α : Type} [MachineEncoding α] [ShiftFixed α] {n : ℕ}
    (k : ℕ) (f : Fin n → α) :
    MachineValue.shift k (encodeFiniteFunction f) = encodeFiniteFunction f := by
  unfold encodeFiniteFunction
  rw [shift_array]
  congr 1
  apply Array.ext'
  simp only [Array.toList_map, Array.toList_ofFn, List.map_ofFn, Function.comp_def,
    ShiftFixed.fixed]

instance {α : Type} [MachineEncoding α] [ShiftFixed α] {n : ℕ} : ShiftFixed (Fin n → α) :=
  ⟨fun k f ↦ shift_encodeFiniteFunction k f⟩

instance : ShiftFixed Hits := ⟨fun k h ↦ by
  cases h with
  | none => rfl
  | one x =>
    show MachineValue.shift k (.constructor 1 [encodeValue x]) = _
    rw [shift_constructor, List.map_cons, List.map_nil, ShiftFixed.fixed]
    rfl
  | many => rfl⟩

instance {α β : Type} [Ord α] [MachineEncoding α] [ShiftFixed α] [MachineEncoding β]
    [ShiftFixed β] : ShiftFixed (Level α β) := ⟨fun k l ↦ by
  show MachineValue.shift k (.constructor 0 [encodeValue l.weight, encodeValue l.entries]) = _
  rw [shift_constructor, List.map_cons, List.map_cons, List.map_nil, ShiftFixed.fixed,
    ShiftFixed.fixed]
  rfl⟩

instance {α β : Type} [Ord α] [MachineEncoding α] [ShiftFixed α] [MachineEncoding β]
    [ShiftFixed β] : ShiftFixed (SortedMap α β) := ⟨fun k m ↦ by
  show MachineValue.shift k (.constructor 0 [encodeValue m.levels]) = _
  rw [shift_constructor, List.map_cons, List.map_nil, ShiftFixed.fixed]
  rfl⟩

instance : ShiftFixed Opening := ⟨fun k o ↦ by
  show MachineValue.shift k (.constructor 0 [encodeValue o.leafIndex, encodeValue o.leaf,
    encodeValue o.path]) = _
  rw [shift_constructor]
  simp only [List.map_cons, List.map_nil, ShiftFixed.fixed]
  rfl⟩

instance : ShiftFixed Proof := ⟨fun k π ↦ by
  show MachineValue.shift k (.constructor 0 [encodeValue π.stream, encodeValue π.openings]) = _
  rw [shift_constructor]
  simp only [List.map_cons, List.map_nil, ShiftFixed.fixed]
  rfl⟩

instance {prog : LeanIsaProgram} : ShiftFixed (Execution prog) := ⟨fun k t ↦ by
  show MachineValue.shift k (.constructor 0 [encodeValue t.logMemorySize,
    encodeFiniteFunction t.memory, encodeValue t.stepCount]) = _
  rw [shift_constructor]
  simp only [List.map_cons, List.map_nil, ShiftFixed.fixed, shift_encodeFiniteFunction]
  rfl⟩

instance : ShiftFixed DerefMode := ⟨fun k m ↦ by cases m <;> rfl⟩

instance : ShiftFixed KeccakOutputCells := ⟨fun k m ↦ by cases m <;> rfl⟩

instance : ShiftFixed LeanIsaInstruction := ⟨fun k i ↦ by
  cases i <;>
  · show MachineValue.shift k (.constructor _ _) = _
    rw [shift_constructor]
    simp only [List.map_cons, List.map_nil, ShiftFixed.fixed, shift_encodeFiniteFunction]
    rfl⟩

instance : ShiftFixed LeanIsaProgram := ⟨fun k p ↦ by
  show MachineValue.shift k (.constructor 0 [encodeValue p.logSize,
    encodeFiniteFunction p.instructions]) = _
  rw [shift_constructor]
  simp only [List.map_cons, List.map_nil, ShiftFixed.fixed, shift_encodeFiniteFunction]
  rfl⟩

end

end Recursion.ErasureTree

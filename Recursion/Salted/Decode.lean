/-
  Recursion.Salted.Decode

  The parses of a tree output and of a tree do not read closures' indices: a shifted value parses
  as the value.
-/

module

public import Recursion.Salted.Shift

/-!
# Parses ignore the shift

`DecodeShift α`: the parse of `α` of a shifted value is the parse of the value. leanVM's parses read
numbers, constructors and arrays and refuse a closure, so each holds it; the instances below cover
every type a tree output and a tree node contain.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-- **The parse of `α` ignores the shift.** -/
class DecodeShift (α : Type) [MachineDecoding α] : Prop where
  decode_shift : ∀ k v, decodeValue (α := α) (MachineValue.shift k v) = decodeValue v

/-- The case split of a parse by constructors, the parse `inst` unfolded at the matching one. -/
macro "decode_shift_tac" inst:ident : tactic => `(tactic| (
  intro k v
  rcases v with n | ⟨t, fs⟩ | xs | ⟨f, us⟩
  · rfl
  · rcases t with _ | _ | t <;>
      rcases fs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, fs⟩⟩⟩⟩⟩⟩ <;>
      simp only [shift_constructor, List.map_cons, List.map_nil] <;>
      (try rfl) <;> (unfold decodeValue; unfold $inst:ident; simp only [DecodeShift.decode_shift])
  · rw [shift_array]; rfl
  · rw [shift_closure]; rfl))

instance : DecodeShift ℕ := ⟨by decode_shift_tac instMachineDecodingNat⟩
instance : DecodeShift UInt64 := ⟨by decode_shift_tac instMachineDecodingUInt64⟩
instance : DecodeShift UInt8 := ⟨by decode_shift_tac instMachineDecodingUInt8_recursionStatement⟩
instance {n : ℕ} : DecodeShift (Fin n) := ⟨by decode_shift_tac instMachineDecodingFin⟩
instance {w : ℕ} : DecodeShift (BitVec w) := ⟨by decode_shift_tac instMachineDecodingBitVec⟩
instance : DecodeShift K := ⟨by decode_shift_tac instMachineDecodingK⟩
instance : DecodeShift Bool := ⟨by decode_shift_tac instMachineDecodingBool⟩

instance : DecodeShift E := ⟨fun k v ↦ by
  rcases v with n | ⟨t, fs⟩ | xs | ⟨f, us⟩
  · rfl
  · rcases t with _ | t <;> rcases fs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, fs⟩⟩⟩⟩ <;>
      (try cases a) <;> (try cases b) <;> (try cases c) <;> rfl
  · rw [shift_array]; rfl
  · rw [shift_closure]; rfl⟩

theorem mapM_shift {α : Type} [MachineDecoding α] [DecodeShift α] (k : ℕ) :
    ∀ l : List MachineValue,
      (l.map (MachineValue.shift k)).mapM (decodeValue (α := α)) = l.mapM decodeValue
  | [] => rfl
  | v :: vs => by simp [List.mapM_cons, mapM_shift k vs, DecodeShift.decode_shift]

instance {α : Type} [MachineDecoding α] [DecodeShift α] : DecodeShift (List α) := ⟨fun k v ↦ by
  show (MachineValue.toList? _).bind _ = (MachineValue.toList? _).bind _
  rw [toList?_shift]
  cases v.toList? <;> simp only [Option.map_some, Option.map_none, Option.bind_some,
    Option.bind_none, mapM_shift]⟩

instance {α : Type} [MachineDecoding α] [DecodeShift α] : DecodeShift (Option α) :=
  ⟨by decode_shift_tac instMachineDecodingOption⟩

instance {α β : Type} [MachineDecoding α] [DecodeShift α] [MachineDecoding β] [DecodeShift β] :
    DecodeShift (α × β) :=
  ⟨by decode_shift_tac instMachineDecodingProd⟩

instance {α : Type} [MachineDecoding α] [DecodeShift α] {n : ℕ} : DecodeShift (Vector α n) :=
  ⟨fun k v ↦ by
    rcases v with n | ⟨t, fs⟩ | xs | ⟨f, us⟩
    · rfl
    · rw [shift_constructor]; rfl
    · rw [shift_array]
      unfold decodeValue
      unfold instMachineDecodingVector
      simp only [Array.toList_map, mapM_shift]
    · rw [shift_closure]; rfl⟩

instance {α : Type} [MachineDecoding α] [DecodeShift α] {n : ℕ} : DecodeShift (Fin n → α) :=
  ⟨fun k v ↦ by
    rcases v with n | ⟨t, fs⟩ | xs | ⟨f, us⟩
    · rfl
    · rw [shift_constructor]; rfl
    · rw [shift_array]
      unfold decodeValue
      unfold instMachineDecodingForallFin
      simp only [decodeFiniteFunction, Array.toList_map, mapM_shift]
    · rw [shift_closure]; rfl⟩

instance : DecodeShift Opening := ⟨by decode_shift_tac instMachineDecodingOpening⟩
instance : DecodeShift Proof := ⟨by decode_shift_tac instMachineDecodingProof⟩
instance : DecodeShift HashSig.PublicKey := ⟨by decode_shift_tac instMachineDecodingPublicKey⟩
instance : DecodeShift Sphincs.PublicKey := ⟨by decode_shift_tac instMachineDecodingPublicKey_1⟩
instance : DecodeShift LeanXmss.LayerSignature :=
  ⟨by decode_shift_tac instMachineDecodingLayerSignature⟩
instance : DecodeShift LeanXmss.Signature := ⟨by decode_shift_tac instMachineDecodingSignature⟩
instance : DecodeShift Sphincs.ForsTreeOpening :=
  ⟨by decode_shift_tac instMachineDecodingForsTreeOpening⟩
instance (layer : Sphincs.Layer) : DecodeShift (Sphincs.LayerSignature layer) :=
  ⟨by decode_shift_tac instMachineDecodingLayerSignature_1⟩

instance : DecodeShift Sphincs.Signature := ⟨fun k v ↦ by
  rcases v with n | ⟨t, fs⟩ | xs | ⟨f, us⟩
  · rfl
  · rcases t with _ | t <;> rcases fs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, fs⟩⟩⟩⟩ <;>
      simp only [shift_constructor, List.map_cons, List.map_nil] <;> (try rfl)
    all_goals rcases c with n | ⟨t, fs'⟩ | ls | ⟨f, us⟩
    all_goals first
      | rfl
      | (rw [shift_array]
         unfold decodeValue
         unfold instMachineDecodingSignature_1
         simp only [Array.toList_map]
         rcases ls.toList with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, ls'⟩⟩⟩⟩ <;>
           simp only [List.map_cons, List.map_nil, DecodeShift.decode_shift])
  · rw [shift_array]; rfl
  · rw [shift_closure]; rfl⟩

instance : DecodeShift BytecodeClaim := ⟨by decode_shift_tac instMachineDecodingBytecodeClaim⟩
instance : DecodeShift DaClaim := ⟨by decode_shift_tac instMachineDecodingDaClaim⟩
instance : DecodeShift Da.MatrixWitness := ⟨by decode_shift_tac instMachineDecodingMatrixWitness⟩
instance : DecodeShift NodeClaims := ⟨by decode_shift_tac instMachineDecodingNodeClaims⟩
instance : DecodeShift NodeStatement := ⟨by decode_shift_tac instMachineDecodingNodeStatement⟩
instance : DecodeShift Child := ⟨by decode_shift_tac instMachineDecodingChild⟩
instance : DecodeShift BatchingHints := ⟨by decode_shift_tac instMachineDecodingBatchingHints⟩
instance : DecodeShift NodeWitness := ⟨by decode_shift_tac instMachineDecodingNodeWitness⟩
instance : DecodeShift SeedStatementAndWitness :=
  ⟨by decode_shift_tac instMachineDecodingSeedStatementAndWitness⟩
instance : DecodeShift TreeOutput := ⟨by decode_shift_tac instMachineDecodingTreeOutput⟩
instance : DecodeShift TreeNode := ⟨by decode_shift_tac instMachineDecodingTreeNode⟩

end
end Recursion.Salted

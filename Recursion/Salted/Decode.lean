/-
  Recursion.Salted.Decode

  A value that parses as a tree output or a tree holds no closure: the shift leaves it as it is.
-/

module

public import Recursion.Salted.Shift

/-!
# Parsed values hold no closure

`DecodeFixed α`: a value that parses as an `α` is left as it is by the shift. leanVM's parses read
every part of a value as a number, a constructor or an array and refuse a closure, so a value they
accept holds no closure; the instances below cover every type a tree output and a tree node
contain. So the adversary's output, the extractor's input and its output are the same values in
the reduction program as in the programs alone.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **A value that parses as an `α` is left as it is by the shift.** -/
class DecodeFixed (α : Type) [MachineDecoding α] : Prop where
  fixed : ∀ (k : ℕ) {v : MachineValue} {a : α}, decodeValue v = some a → MachineValue.shift k v = v

/-- The proof for a parse `inst` by cases of a constructor: each field of the matching constructor
parses, so is fixed. -/
macro "decode_fixed_tac" inst:ident : tactic => `(tactic| (
  intro k v x h
  unfold decodeValue at h
  unfold $inst:ident at h
  dsimp only at h
  split at h
  all_goals first
    | (simp at h; done)
    | rfl
    | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, Option.map_eq_some_iff] at h
       rw [shift_constructor]
       simp only [List.map_cons, List.map_nil]
       repeat (obtain ⟨_, hh, h⟩ := h; rw [DecodeFixed.fixed k hh]))))

instance : DecodeFixed ℕ := ⟨by decode_fixed_tac instMachineDecodingNat⟩
instance : DecodeFixed UInt64 := ⟨by decode_fixed_tac instMachineDecodingUInt64⟩
instance : DecodeFixed UInt8 := ⟨by decode_fixed_tac instMachineDecodingUInt8_recursionStatement⟩

instance : LawfulMachineDecoding UInt8 := ⟨fun b ↦ by
  show some b.toNat.toUInt8 = some b
  simp⟩
instance {n : ℕ} : DecodeFixed (Fin n) := ⟨by decode_fixed_tac instMachineDecodingFin⟩
instance {w : ℕ} : DecodeFixed (BitVec w) := ⟨by decode_fixed_tac instMachineDecodingBitVec⟩
instance : DecodeFixed K := ⟨by decode_fixed_tac instMachineDecodingK⟩
instance : DecodeFixed Bool := ⟨by decode_fixed_tac instMachineDecodingBool⟩

instance : DecodeFixed E := ⟨fun k v x h ↦ by
  unfold decodeValue at h
  unfold instMachineDecodingE at h
  dsimp only at h
  unfold decodeExtensionElement at h
  split at h
  · rfl
  · simp at h⟩

theorem mapM_fixed {α : Type} [MachineDecoding α] [DecodeFixed α] (k : ℕ) :
    ∀ {l : List MachineValue} {xs : List α}, l.mapM decodeValue = some xs →
      l.map (MachineValue.shift k) = l
  | [], _, _ => rfl
  | v :: vs, xs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, l', hl, -⟩ := h
    rw [List.map_cons, DecodeFixed.fixed k ha, mapM_fixed k hl]

theorem shift_ofList_fixed {α : Type} [MachineDecoding α] [DecodeFixed α] (k : ℕ)
    {ys : List MachineValue} {xs : List α} (h : ys.mapM decodeValue = some xs) :
    MachineValue.shift k (MachineValue.ofList ys) = MachineValue.ofList ys := by
  rw [shift_ofList, mapM_fixed k h]

theorem eq_ofList_of_toList? :
    ∀ {v : MachineValue} {ys : List MachineValue}, v.toList? = some ys → v = MachineValue.ofList ys
  | .constructor 0 [], ys, h => by
    simp only [MachineValue.toList?, Option.some.injEq] at h
    subst h
    rfl
  | .constructor 1 [x, xs], ys, h => by
    simp only [MachineValue.toList?, Option.map_eq_some_iff] at h
    obtain ⟨zs, hzs, rfl⟩ := h
    rw [eq_ofList_of_toList? hzs]
    rfl
  | .nat _, _, h | .array _, _, h | .closure _ _, _, h => by simp [MachineValue.toList?] at h
  | .constructor 0 (_ :: _), _, h => by simp [MachineValue.toList?] at h
  | .constructor 1 [], _, h | .constructor 1 [_], _, h => by simp [MachineValue.toList?] at h
  | .constructor 1 (_ :: _ :: _ :: _), _, h => by simp [MachineValue.toList?] at h
  | .constructor (_ + 2) _, _, h => by simp [MachineValue.toList?] at h

instance {α : Type} [MachineDecoding α] [DecodeFixed α] : DecodeFixed (List α) := ⟨fun k v x h ↦ by
  change (MachineValue.toList? v).bind (·.mapM decodeValue) = some x at h
  obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
  rw [eq_ofList_of_toList? hys]
  exact shift_ofList_fixed k h⟩

instance {α : Type} [MachineDecoding α] [DecodeFixed α] : DecodeFixed (Option α) :=
  ⟨by decode_fixed_tac instMachineDecodingOption⟩

instance {α β : Type} [MachineDecoding α] [DecodeFixed α] [MachineDecoding β] [DecodeFixed β] :
    DecodeFixed (α × β) :=
  ⟨by decode_fixed_tac instMachineDecodingProd⟩

theorem shift_array_fixed {α : Type} [MachineDecoding α] [DecodeFixed α] (k : ℕ)
    {xs : Array MachineValue} {ys : List α} (h : xs.toList.mapM decodeValue = some ys) :
    MachineValue.shift k (.array xs) = .array xs := by
  rw [shift_array]
  congr 1
  exact Array.ext' (by rw [Array.toList_map, mapM_fixed k h])

instance {α : Type} [MachineDecoding α] [DecodeFixed α] {n : ℕ} : DecodeFixed (Vector α n) :=
  ⟨fun k v x h ↦ by
    unfold decodeValue at h
    unfold instMachineDecodingVector at h
    dsimp only at h
    split at h
    · split at h
      · exact shift_array_fixed k (by assumption)
      · simp at h
    · simp at h⟩

instance {α : Type} [MachineDecoding α] [DecodeFixed α] {n : ℕ} : DecodeFixed (Fin n → α) :=
  ⟨fun k v x h ↦ by
    unfold decodeValue at h
    unfold instMachineDecodingForallFin at h
    dsimp only at h
    unfold decodeFiniteFunction at h
    split at h
    · split at h
      · exact shift_array_fixed k (by assumption)
      · simp at h
    · simp at h⟩

instance : DecodeFixed Opening := ⟨by decode_fixed_tac instMachineDecodingOpening⟩
instance : DecodeFixed Proof := ⟨by decode_fixed_tac instMachineDecodingProof⟩
instance : DecodeFixed HashSig.PublicKey := ⟨by decode_fixed_tac instMachineDecodingPublicKey⟩
instance : DecodeFixed Sphincs.PublicKey := ⟨by decode_fixed_tac instMachineDecodingPublicKey_1⟩
instance : DecodeFixed LeanXmss.LayerSignature :=
  ⟨by decode_fixed_tac instMachineDecodingLayerSignature⟩
instance : DecodeFixed LeanXmss.Signature := ⟨by decode_fixed_tac instMachineDecodingSignature⟩
instance : DecodeFixed Sphincs.ForsTreeOpening :=
  ⟨by decode_fixed_tac instMachineDecodingForsTreeOpening⟩
instance (layer : Sphincs.Layer) : DecodeFixed (Sphincs.LayerSignature layer) :=
  ⟨by decode_fixed_tac instMachineDecodingLayerSignature_1⟩

instance : DecodeFixed Sphincs.Signature := ⟨fun k v x h ↦ by
  unfold decodeValue at h
  unfold instMachineDecodingSignature_1 at h
  dsimp only at h
  split at h
  · rename_i r f ls
    split at h
    · rename_i l0 l1 l2 hls
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨_, hr, _, hf, _, h0, _, h1, _, h2, -⟩ := h
      rw [shift_constructor]
      simp only [List.map_cons, List.map_nil, DecodeFixed.fixed k hr, DecodeFixed.fixed k hf]
      rw [shift_array]
      congr
      refine Array.ext' ?_
      rw [Array.toList_map, hls]
      simp only [List.map_cons, List.map_nil, DecodeFixed.fixed k h0, DecodeFixed.fixed k h1,
        DecodeFixed.fixed k h2]
    · simp at h
  · simp at h⟩

instance : DecodeFixed BytecodeClaim := ⟨by decode_fixed_tac instMachineDecodingBytecodeClaim⟩
instance : DecodeFixed DaClaim := ⟨by decode_fixed_tac instMachineDecodingDaClaim⟩
instance : DecodeFixed Da.MatrixWitness := ⟨by decode_fixed_tac instMachineDecodingMatrixWitness⟩
instance : DecodeFixed NodeClaims := ⟨by decode_fixed_tac instMachineDecodingNodeClaims⟩
instance : DecodeFixed NodeStatement := ⟨by decode_fixed_tac instMachineDecodingNodeStatement⟩
instance : DecodeFixed Child := ⟨by decode_fixed_tac instMachineDecodingChild⟩
instance : DecodeFixed BatchingHints := ⟨by decode_fixed_tac instMachineDecodingBatchingHints⟩
instance : DecodeFixed NodeWitness := ⟨by decode_fixed_tac instMachineDecodingNodeWitness⟩
instance : DecodeFixed SeedStatementAndWitness :=
  ⟨by decode_fixed_tac instMachineDecodingSeedStatementAndWitness⟩
instance : DecodeFixed TreeOutput := ⟨by decode_fixed_tac instMachineDecodingTreeOutput⟩
instance : DecodeFixed RootOutput := ⟨by decode_fixed_tac instMachineDecodingRootOutput⟩
instance : DecodeFixed TreeNode := ⟨by decode_fixed_tac instMachineDecodingTreeNode⟩

end
end Recursion.Salted

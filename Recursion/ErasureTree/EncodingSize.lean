/-
  Recursion.ErasureTree.EncodingSize

  The sizes of the encodings of statements, proofs and their parts.
-/

module

public import Recursion.ErasureTree.Setup
public import Recursion.ErasureTree.KeyedCost

/-!
# The sizes of the encodings

The size (`MachineValue.size`) of a value's encoding, `sz`, part by part: a list's is its
elements' sizes, one a cell and one for the end; a pair's, a statement's, an opening's and a
proof's are their parts' sizes and one a constructor. Every encoding has size at least `1`.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node

public section

/-- The size of an encoding. -/
abbrev sz {α : Type} [MachineEncoding α] (a : α) : ℕ := (encodeValue a).size

theorem one_le_size : ∀ v : MachineValue, 1 ≤ v.size
  | .nat n => by simp [MachineValue.size, one_le_limbs]
  | .constructor _ _ => by simp [MachineValue.size]
  | .array _ => by simp [MachineValue.size]
  | .closure _ _ => by simp [MachineValue.size]

theorem one_le_sz {α : Type} [MachineEncoding α] (a : α) : 1 ≤ sz a := one_le_size _

theorem sz_cons {α : Type} [MachineEncoding α] (a : α) (l : List α) :
    sz (a :: l) = sz a + sz l + 1 := by
  show (MachineValue.constructor 1 [encodeValue a, encodeValue l]).size = _
  simp [MachineValue.size, MachineValue.sizeList]

theorem sz_pair {α β : Type} [MachineEncoding α] [MachineEncoding β] (a : α) (b : β) :
    sz (a, b) = sz a + sz b + 1 := by
  show (MachineValue.constructor 0 [encodeValue a, encodeValue b]).size = _
  simp [MachineValue.size, MachineValue.sizeList]

theorem length_le_sz {α : Type} [MachineEncoding α] : ∀ l : List α, l.length ≤ sz l
  | [] => by simp
  | a :: l => by rw [sz_cons, List.length_cons]; have := length_le_sz l; omega

theorem sz_xmssKey (k : HashSig.PublicKey) :
    sz k = limbCount k.root.toNat + limbCount k.parameter.toNat + 1 := by
  show (MachineValue.constructor 0 [encodeValue k.root, encodeValue k.parameter]).size = _
  simp [MachineValue.size, MachineValue.sizeList]; rfl

theorem sz_sphincsKey (k : Sphincs.PublicKey) :
    sz k = limbCount k.publicSeed.toNat + limbCount k.root.toNat + 1 := by
  show (MachineValue.constructor 0 [encodeValue k.publicSeed, encodeValue k.root]).size = _
  simp [MachineValue.size, MachineValue.sizeList]; rfl

theorem sz_bitVec {w : ℕ} (v : BitVec w) : sz v = limbCount v.toNat := rfl

theorem sz_opening (o : Opening) : sz o = limbCount o.leafIndex + sz o.leaf + sz o.path + 1 := by
  show (MachineValue.constructor 0 [encodeValue o.leafIndex, encodeValue o.leaf,
    encodeValue o.path]).size = _
  have : (encodeValue o.leafIndex).size = limbCount o.leafIndex := rfl
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

theorem sz_proof (π : Proof) : sz π = sz π.stream + sz π.openings + 1 := by
  show (MachineValue.constructor 0 [encodeValue π.stream, encodeValue π.openings]).size = _
  simp [MachineValue.size, MachineValue.sizeList]

theorem sz_statement (s : NodeStatement) :
    sz s = sz s.claims.xmss + sz s.claims.sphincs + sz s.claims.daDigest +
      sz s.deferredClaim.bytecodePoint + sz s.deferredClaim.bytecodeValue + 3 := by
  show (MachineValue.constructor 0 [.constructor 0 [encodeValue s.claims.xmss,
    encodeValue s.claims.sphincs, encodeValue s.claims.daDigest],
    .constructor 0 [encodeValue s.deferredClaim.bytecodePoint,
      encodeValue s.deferredClaim.bytecodeValue]]).size = _
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

end

end Recursion.ErasureTree

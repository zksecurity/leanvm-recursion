/-
  Recursion.NodeExtractor.Accepted

  The size of a proof the verifier with a second public digest accepts, deferring or not: at most
  `acceptedProofSize = 706579`, from the scalars and the openings its run consumes.
-/

module

public import Recursion.NodeExtractor.Extractor
public import Recursion.SecondDigest.Shape
public import Recursion.ErasureTree.Sizes

/-!
# The size of an accepted proof

An accepted proof has the accepted shape (`AcceptedShape`, `Recursion/SecondDigest/Shape.lean`): at
most `8192` scalars and at most `wireMaxPhases = 8` phases of at most `wireMaxQueries = 256`
openings, each with a leaf of at most `wireMaxLeafWords = 64` words, a path of at most
`wireMaxHeight = 32` siblings and a position below `2^32`.

* **The size** (`acceptedProofSize = 706579`): `5` per scalar, `openingSize + 1` per opening
  (`2 · 64 + 6 · 32 + 4`), and the lists' nodes (`size_le_of_acceptedShape`).
* **`acceptedWithin`**: every proof the deferring verifier with a second public digest accepts
  under a seed's keyed hash has size at most `acceptedProofSize`, so `AcceptedWithin G
  acceptedProofSize` for every salted guest; `acceptedProofSize ≤ 2^20` (`acceptedProofSize_le`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Child LeanVM.Wire
open Recursion.Salted Recursion.SecondDigest

@[expose] public section

/-! ## The size of a proof of the accepted shape -/

/-- The size of an opening within the wire bounds: `2` per leaf word, `6` per sibling, `4`. -/
def openingSize : ℕ := 2 * wireMaxLeafWords + 6 * wireMaxHeight + 4

/-- **The size of a proof of the accepted shape**: `5` per scalar, `openingSize + 1` per opening,
and the lists' nodes. -/
def acceptedProofSize : ℕ :=
  (5 * LeanVM.Guest.Coverage.childStreamCap + 1) +
    ((wireMaxQueries * (openingSize + 1) + 2) * wireMaxPhases + 1) + 1

theorem acceptedProofSize_eq : acceptedProofSize = 706579 := by decide

/-- **The size of a proof of the accepted shape is at most `2^20`.** -/
theorem acceptedProofSize_le : acceptedProofSize ≤ 2 ^ 20 := by decide

theorem sz_list_le_of_mem {α : Type} [MachineEncoding α] (b : ℕ) :
    ∀ l : List α, (∀ a ∈ l, ErasureTree.sz a ≤ b) → ErasureTree.sz l ≤ (b + 1) * l.length + 1
  | [], _ => by simp [ErasureTree.sz]; rfl
  | a :: l, h => by
    rw [ErasureTree.sz_cons, List.length_cons]
    have := h a (List.mem_cons_self ..)
    have := sz_list_le_of_mem b l fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    nlinarith

theorem sz_list_le_of_length {α : Type} [MachineEncoding α] (b L : ℕ) (l : List α)
    (h : ∀ a ∈ l, ErasureTree.sz a ≤ b) (hl : l.length ≤ L) :
    ErasureTree.sz l ≤ (b + 1) * L + 1 :=
  (sz_list_le_of_mem b l h).trans (by gcongr)

theorem sz_opening_le (o : Opening) (hl : o.leaf.length ≤ wireMaxLeafWords)
    (hp : o.path.length ≤ wireMaxHeight) (hi : o.leafIndex < 2 ^ wireMaxHeight) :
    ErasureTree.sz o ≤ openingSize := by
  show (MachineValue.constructor 0 [encodeValue o.leafIndex, encodeValue o.leaf,
    encodeValue o.path]).size ≤ _
  simp only [MachineValue.size, MachineValue.sizeList]
  have hi' : limbCount o.leafIndex = 1 :=
    LeanVM.Cost.limbs_of_lt (lt_of_lt_of_le hi (by unfold wireMaxHeight; norm_num))
  have h1 : (encodeValue o.leafIndex).size = 1 := hi'
  have h2 := sz_list_le_of_length 1 wireMaxLeafWords o.leaf
    (fun k _ ↦ (ErasureTree.sz_K k).le) hl
  have h3 := sz_list_le_of_length 5 wireMaxHeight o.path
    (fun d _ ↦ (ErasureTree.sz_digest d).le) hp
  unfold ErasureTree.sz at h2 h3
  unfold openingSize
  omega

/-- **A proof of the accepted shape has size at most `acceptedProofSize`.** -/
theorem size_le_of_acceptedShape {π : Proof} (h : AcceptedShape π) :
    (encodeValue π).size ≤ acceptedProofSize := by
  show (MachineValue.constructor 0 [encodeValue π.stream, encodeValue π.openings]).size ≤ _
  simp only [MachineValue.size, MachineValue.sizeList]
  have hs := sz_list_le_of_length 4 _ π.stream (fun e _ ↦ (ErasureTree.sz_E e).le) h.stream_le
  have ho := sz_list_le_of_length (wireMaxQueries * (openingSize + 1) + 1) wireMaxPhases
    π.openings (fun ph hph ↦ by
      obtain ⟨hl, hall⟩ := h.phases ph hph
      have := sz_list_le_of_length openingSize wireMaxQueries ph
        (fun o ho ↦ sz_opening_le o (hall o ho).1 (hall o ho).2.1 (hall o ho).2.2) hl
      rw [Nat.mul_comm] at this
      exact this) h.phases_le
  unfold ErasureTree.sz at hs ho
  simp only [acceptedProofSize, openingSize, wireMaxQueries, wireMaxPhases, wireMaxLeafWords,
    wireMaxHeight, LeanVM.Guest.Coverage.childStreamCap] at hs ho ⊢
  omega

/-- **Every proof the deferring verifier with a second public digest accepts under a seed's keyed
hash has size at most `acceptedProofSize`.** -/
theorem acceptedWithin (G : SaltedGuest) : AcceptedWithin G acceptedProofSize :=
  fun seed d claim π h ↦ size_le_of_acceptedShape (deferred₂_shape (keyedHash seed) keccakF1600
    claim G.bytecode d seed (keccakF1600 (seedInput₂ seed d seed)) π h)

end
end Recursion.NodeExtractor

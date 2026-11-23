/-
  Recursion.ErasureTree.TopLayout

  The salted tree extractor's program holds its bodies and the two shifted programs.
-/

module

public import Recursion.ErasureTree.Top
public import Recursion.Salted.Shift
public import LeanVM.Cost.ExtractorProgram

/-!
# The program's layout

* `treeParts_indices`: the compiled functions' indices increase from `0` and stay below
  `decodeIdx` (kernel evaluation over the indices alone);
* `treeProgram_includes`, `treeProgram_entry`, `treeProgram_decode`: the program holds the
  compiled functions, the entry at `0` and the node's decoding at `decodeIdx`;
* `treeProgram_holdsNodeExtractor`, `treeProgram_holdsDecoder`: it holds the node extractor's
  program shifted to `nodeExtractorIdx` and the guest decoder's shifted to `decoderIdx`.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Recursion.Salted

public section

/-- The compiled functions' indices increase from `0`. -/
theorem treeParts_increasing : increasingFrom 0 (treePartsC.costDeps.map (·.1)) = true := by
  decide +kernel

/-- The compiled functions' indices are below `decodeIdx`. -/
theorem treeParts_lt : (treePartsC.costDeps.map (·.1)).all (· < decodeIdx) = true := by
  decide +kernel

theorem foldr_max_lt {l : List ℕ} {n a : ℕ} (ha : a < n) (h : ∀ x ∈ l, x < n) :
    l.foldr max a < n := by
  induction l with
  | nil => exact ha
  | cons x l ih =>
    rw [List.foldr_cons]
    exact max_lt (h x (by simp)) (ih fun y hy ↦ h y (by simp [hy]))

theorem le_foldr_max {l : List ℕ} {a x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max a := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

theorem size_ofList (l : List (ℕ × Term)) :
    Array.size (MachineProgram.ofList l) = (l.map (·.1)).foldr max 0 + 1 := by
  unfold MachineProgram.ofList
  have : ∀ (l : List (ℕ × Term)) (A : MachineProgram),
      Array.size (l.foldl (fun P p ↦ P.setIfInBounds p.1 p.2) A) = Array.size A := by
    intro l
    induction l with
    | nil => intro A; rfl
    | cons p l ih => intro A; rw [List.foldl_cons, ih, Array.size_setIfInBounds]
  rw [this, Array.size_replicate]

variable (G : SaltedGuest) (X : NodeExtractor)

theorem treeBodies_indices :
    (treeBodies G X).map (·.1) = 0 :: decodeIdx :: decodeAtIdx :: treePartsC.costDeps.map (·.1) :=
  rfl

theorem treeParts_mem_lt {i : ℕ} (hi : i ∈ treePartsC.costDeps.map (·.1)) : i < decodeIdx :=
  of_decide_eq_true (List.all_eq_true.1 treeParts_lt i hi)

theorem treeBodies_nodup : ((treeBodies G X).map (·.1)).Nodup := by
  rw [treeBodies_indices]
  obtain ⟨hpos, hnd⟩ := nodup_of_increasingFrom 0 _ treeParts_increasing
  refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨fun h ↦ ?_,
    List.nodup_cons.2 ⟨fun h ↦ ?_, hnd⟩⟩⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨by decide, by decide, fun h ↦ lt_irrefl 0 (hpos 0 h)⟩
  · simp only [List.mem_cons] at h
    rcases h with h | h
    · exact absurd h (by decide)
    · exact lt_irrefl _ (treeParts_mem_lt h)
  · have := treeParts_mem_lt h
    unfold decodeAtIdx at h this
    omega

/-- The bodies' program has `decodeAtIdx + 1` functions. -/
theorem size_ofList_treeBodies :
    Array.size (MachineProgram.ofList (treeBodies G X)) = nodeExtractorIdx := by
  rw [size_ofList, treeBodies_indices, List.foldr_cons, List.foldr_cons, List.foldr_cons]
  have h1 : (treePartsC.costDeps.map (·.1)).foldr max 0 < decodeIdx :=
    foldr_max_lt (by decide) fun x hx ↦ treeParts_mem_lt hx
  unfold nodeExtractorIdx decodeAtIdx
  omega

theorem treeProgram_getElem?_left {i : ℕ} (hi : i < nodeExtractorIdx) :
    (treeProgramOf G X)[i]? = (MachineProgram.ofList (treeBodies G X))[i]? := by
  unfold treeProgramOf
  rw [Array.getElem?_append_left (by simp [size_ofList_treeBodies, MachineProgram.shift]; omega),
    Array.getElem?_append_left (by rw [size_ofList_treeBodies]; exact hi)]

theorem treeProgram_includes_bodies : Includes (treeProgramOf G X) (treeBodies G X) := by
  intro p hp
  have hlt : p.1 < nodeExtractorIdx := by
    rw [← size_ofList_treeBodies G X, size_ofList]
    exact Nat.lt_succ_of_le (le_foldr_max (List.mem_map_of_mem hp))
  rw [treeProgram_getElem?_left G X hlt]
  exact includes_ofList _ (treeBodies_nodup G X) p hp

/-- **The program holds the compiled functions.** -/
theorem treeProgram_includes : Includes (treeProgramOf G X) treePartsC.costDeps :=
  (treeProgram_includes_bodies G X).mono fun _ hp ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))

/-- **Its function `0` is the entry.** -/
theorem treeProgram_entry : (treeProgramOf G X)[0]? = some entryBody :=
  (treeProgram_includes_bodies G X).get List.mem_cons_self

/-- **Its function `decodeIdx` is a node's decoding.** -/
theorem treeProgram_decode : (treeProgramOf G X)[decodeIdx]? = some (decodeBody decodeAtIdx) :=
  (treeProgram_includes_bodies G X).get (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **Its function `decodeAtIdx` is the decoding at a digest.** -/
theorem treeProgram_decodeAt :
    (treeProgramOf G X)[decodeAtIdx]? =
      some (decodeAtBody nodeExtractorIdx (decoderIdx X) (encodeValue G.program)) :=
  (treeProgram_includes_bodies G X).get
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- **It holds the node extractor's program at `nodeExtractorIdx`.** -/
theorem treeProgram_holdsNodeExtractor : HoldsShifted nodeExtractorIdx X.program (treeProgramOf G X) := by
  intro f b hb
  have hf : f < Array.size X.program := (Array.getElem?_eq_some_iff.mp hb).1
  unfold treeProgramOf MachineProgram.shift
  rw [Array.getElem?_append_left (by simp [size_ofList_treeBodies]; omega),
    Array.getElem?_append_right (by rw [size_ofList_treeBodies]; omega)]
  rw [size_ofList_treeBodies, Array.getElem?_map, Nat.add_sub_cancel, hb]
  rfl

/-- **It holds the guest decoder's program at `decoderIdx`.** -/
theorem treeProgram_holdsDecoder : HoldsShifted (decoderIdx X) G.decoder (treeProgramOf G X) := by
  intro f b hb
  unfold treeProgramOf MachineProgram.shift
  rw [Array.getElem?_append_right (by simp [size_ofList_treeBodies, decoderIdx])]
  simp only [Array.size_append, Array.size_map, size_ofList_treeBodies, Array.getElem?_map]
  rw [show f + decoderIdx X - (nodeExtractorIdx + Array.size X.program) = f by
    unfold decoderIdx; omega, hb]
  rfl

end

end Recursion.ErasureTree

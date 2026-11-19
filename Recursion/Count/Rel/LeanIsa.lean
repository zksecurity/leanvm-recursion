/-
  Recursion.Count.Rel.LeanIsa

  The counted leanISA reader reads the stack, the counted boundary blocks are leanISA's, and the
  counted `M3Holds` on a leanISA stack decides it.
-/

module

public import RecursionStatement.Count.Rel.LeanIsa
public import Recursion.Count.Rel.M3
public import LeanVM.Protocol.LeanIsa.Read

/-!
# The leanISA stack, counted: values

`leanIsaCellC` at the stack order reads the stack (`leanIsaCellC_readsAs`, by leanVM's reading
lemmas `column_committed`, `column_inCol_stack`, `column_spare`, `column_outCol`), `boundaryC`
builds `boundary` (`boundaryC_val`), and `m3HoldsLeanIsaC` decides `M3Holds`
(`m3HoldsLeanIsaC_val`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.LeanIsa CPoly CompPoly Recursion.Counted

@[expose] public section

variable (prog : LeanIsaProgram) (s : Sizes)

theorem offsetC_val (b : ℕ) :
    (offsetC prog s (stackOrder prog s) b).val = (blocks prog s).offsetNat b := by
  simp only [offsetC, sumRange_val, Blocks.offsetNat]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split
  · rename_i h
    rw [dite_eq_left (show c < (blocks prog s).n from h)]
    simp only [bind_val, pow_val]
    rfl
  · rename_i h
    rw [dite_eq_right (show ¬ c < (blocks prog s).n from h)]
    rfl

theorem getD_toArray_eq {n : ℕ} (v : Vector K n) (i : ℕ) (h : i < n) :
    v.toArray.getD i 0 = v[i] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using h), Option.getD_some]
  rfl

variable (q : Column (leanIsaμ prog s))

theorem outLane_val (so : List Col) (c : Col) (x : Fin (2 ^ kappa prog s c)) (hO : IsOut c) :
    (do
    let kb ← blockIdxC so keccakCol
    let off ← offsetC prog s so kb
    let st ← ofFn 25 fun l ↦
      priced 5 (q.values.toArray.getD (x.val + 2 ^ s.τ 5 * (25 + l.val) + off) 0).lane
    let seg ← keccakSegmentC 1 st
    step (stateLanes seg ⟨c.2.val - 40, by have := hO.2.2; omega⟩)).val =
      stateLanes (keccakSegment 1 (Vector.ofFn fun l : Fin 25 ↦ (q.values.toArray.getD
        (x.val + 2 ^ s.τ 5 * (25 + l.val) + (offsetC prog s so (so.idxOf keccakCol)).val) 0).lane))
        ⟨c.2.val - 40, by have := hO.2.2; omega⟩ := rfl

theorem offsetC_keccak :
    (offsetC prog s (stackOrder prog s) ((stackOrder prog s).idxOf keccakCol)).val =
      (blocks prog s).offset (keccakBlock prog s) := by
  rw [offsetC_val]; rfl

theorem outState_eq (x : Fin (2 ^ s.τ 5)) :
    (Vector.ofFn fun l' : Fin 25 ↦ (q.values.toArray.getD
      (x.val + 2 ^ s.τ 5 * (25 + l'.val) + (blocks prog s).offset (keccakBlock prog s)) 0).lane) =
      (keccakRegion prog s).state ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q)
        25 x := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, KeccakRegion.state, laneState]
  rw [word_keccakColumn prog s q (25 + i) (by omega) x, getD_toArray_eq]

theorem offsetC_block (c : Col) (h : ¬ IsVirtual c) :
    (offsetC prog s (stackOrder prog s) ((stackOrder prog s).idxOf c)).val =
      (blocks prog s).offset (blockOf c h) := by
  rw [offsetC_val]; rfl

theorem leanIsaCellC_val (c : Col) (x : Fin (2 ^ kappa prog s c)) :
    (leanIsaCellC prog s (stackOrder prog s) q c x).val =
      ((leanIsaInstance prog s).column q c).values.get x := by
  unfold leanIsaCellC
  rw [bind_val]
  split
  · rename_i hO
    rw [outLane_val prog s q _ c x hO]
    obtain ⟨l, rfl⟩ : ∃ l : Fin 25, c = outCol l := by
      obtain ⟨j, i⟩ := c
      obtain ⟨hj, h1, h2⟩ := hO
      simp only at hj h1 h2
      subst hj
      exact ⟨⟨i.val - 40, by omega⟩, by simp only [outCol]; congr; ext; simp; omega⟩
    have hl : (⟨(outCol l).2.val - 40, by have := hO.2.2; omega⟩ : Fin 25) = l := by
      ext; simp [outCol]
    rw [offsetC_keccak, column_outCol prog s q l x, hl]
    exact congrArg (fun st ↦ stateLanes (keccakSegment 1 st) l) (outState_eq prog s q x)
  · rename_i hO
    split
    · rename_i hV
      simp only [bind_val, blockIdxC, priced_val]
      rw [offsetC_keccak]
      by_cases hS : IsSpare c
      · have hk := kappa_of_isVirtual prog s hV
        have h1 := column_spare prog s q c hS (Fin.cast (congrArg (2 ^ ·) hk) x)
        rw [word_keccakColumn prog s q _ (qSlot c).isLt] at h1
        rw [show ((leanIsaInstance prog s).column q c).values.get x =
          ((leanIsaInstance prog s).column q c).values.get
            (Fin.cast (congrArg (2 ^ ·) (kappa_of_isVirtual prog s hS.isVirtual).symm)
              (Fin.cast (congrArg (2 ^ ·) hk) x)) from rfl, h1]
        exact getD_toArray_eq _ _ _
      · obtain ⟨l, rfl⟩ : ∃ l : Fin 25, c = inCol l := by
          obtain ⟨j, i⟩ := c
          obtain ⟨hj, h1, h2⟩ := hV
          simp only [IsSpare, IsOut, not_and, not_lt] at hS hO hj h1 h2
          subst hj
          have := hS rfl
          have := hO rfl
          exact ⟨⟨i.val - 15, by omega⟩, by simp only [inCol]; congr; ext; simp; omega⟩
        rw [column_inCol_stack prog s q l x, qSlot_inCol]
        exact getD_toArray_eq _ _ _
    · rename_i hV
      simp only [bind_val, blockIdxC, priced_val]
      rw [offsetC_block prog s c hV, column_committed prog s q c hV x]
      exact getD_toArray_eq _ _ _

theorem leanIsaCellC_readsAs :
    ReadsAs (leanIsaInstance prog s) (leanIsaCellC prog s (stackOrder prog s) q) q :=
  fun c x ↦ leanIsaCellC_val prog s q c x

theorem idxColumnC_val (κ : ℕ) : (idxColumnC κ).val = idxColumn κ := by
  simp only [idxColumnC, bind_val, ofFn_val, pow_val, step_val]
  rfl

theorem boundaryC_val : (boundaryC prog s).val = boundary prog s := by
  simp only [boundaryC, bind_val, priced_val, idxColumnC_val, ofFn_val]
  have : (Vector.ofFn fun k ↦ (entryColumnC prog k).val).get = entryColumn prog := by
    funext k
    rw [Vector.get_ofFn]
    rfl
  rw [this]
  rfl

theorem m3HoldsLeanIsaC_val (input : PublicInput) :
    (m3HoldsLeanIsaC prog s input q).val = decide (M3Holds (leanIsaInstance prog s) input q) := by
  simp only [m3HoldsLeanIsaC, bind_val, stackOrderC, priced_val, boundaryC_val]
  exact m3HoldsC_val (leanIsaCellC_readsAs prog s q) input

end
end Recursion.Steps

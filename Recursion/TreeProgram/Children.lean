/-
  Recursion.TreeProgram.Children

  The children of a decoded witness: at most `16`, each statement of at most `2^30` claims and
  `24` deferred cells.
-/

module

public import Recursion.TreeProgram.Tree
public import LeanVM.Cost.Bounds.Guest.Valid

/-!
# The children of a decoded witness

On a valid execution of the guest, the decoder's top (`decodeExecution`, leanVM's `End.decode` by
`decTop_eq`) gives at most `16` children (`guest_knowledge`), and each child's statement
(`kidStmt`) has its claims in slots of the two regions of `main`'s coverage table, at most
`lxSlots + lsSlots ≤ 2^κ ≤ 2^30` (`valid_counts`), and a deferred claim of `24` cells read off the
memory (`deferOfCells`).
-/

namespace Recursion.TreeProgram

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Node LeanVM.Guest.B1.Main
open LeanVM.Cost LeanVM.Cost.Decoder LeanVM.Cost.Bounds.Guest

public section

theorem length_kidSlots_le (rd : LeanVM.Guest.Core.Reader) (σ : LeanVM.Guest.Core.Val)
    (lo len a b : ℕ) : (kidSlots rd σ lo len a b).length ≤ len := by
  unfold kidSlots
  split
  · exact (List.length_filter_le _ _).trans (List.length_range).le
  · rw [List.length_map, List.length_range]
    unfold segCount
    exact (List.length_filter_le _ _).trans (List.length_range).le

theorem length_deferOfCells_cells_le (cs : List E) : (deferOfCells cs).cells.length ≤ 24 := by
  unfold deferOfCells DeferredClaim.cells
  simp only [List.length_append, List.length_take, List.length_singleton, bytecodeVars]
  omega

/-- **A child's statement read off `main`'s coverage table**: at most the two regions' slots of
claims, `24` deferred cells. -/
theorem kidStmt_bounds (rd : LeanVM.Guest.Core.Reader) (σ : LeanVM.Guest.Core.Val) (c : ℕ) :
    (kidStmt rd σ c).claims.xmss.length + (kidStmt rd σ c).claims.sphincs.length ≤
        lxSlots σ + lsSlots σ ∧ (kidStmt rd σ c).deferredClaim.cells.length ≤ 24 := by
  unfold kidStmt
  simp only [List.length_map]
  exact ⟨Nat.add_le_add (length_kidSlots_le _ _ _ _ _ _) (length_kidSlots_le _ _ _ _ _ _),
    length_deferOfCells_cells_le _⟩

theorem decodeExecution_eq_decode (t : Execution Guest.guestProgram) :
    decodeExecution Guest.guestProgram t = Guest.End.decode t.memory :=
  decTop_eq t.memory

/-- **The children of a decoded witness**: on a valid execution of the guest, at most `16`, each
statement of at most `2^30` claims and `24` deferred cells. -/
theorem children_bounds {input : PublicInput} {t : Execution Guest.guestProgram}
    (hv : ValidExecution Guest.guestProgram input t) :
    (decodeExecution Guest.guestProgram t).witness.children.length ≤ 16 ∧
      ∀ c ∈ (decodeExecution Guest.guestProgram t).witness.children,
        c.statement.claims.xmss.length + c.statement.claims.sphincs.length ≤ 2 ^ 30 ∧
          c.statement.deferredClaim.cells.length ≤ 24 := by
  rw [decodeExecution_eq_decode]
  refine ⟨(Guest.End.guest_knowledge input t hv).2.2, fun c hc ↦ ?_⟩
  have hκ : t.logMemorySize ≤ 30 := hv.1.2.1
  rw [Guest.End.decode_eq (by omega)] at hc
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
  have hs := (valid_counts hv).slots
  rw [mainVal_valid hv, lxSlotsD_tables, lsSlotsD_tables] at hs
  have hp : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  unfold decKid
  exact ⟨(kidStmt_bounds _ _ k).1.trans (hs.trans hp), (kidStmt_bounds _ _ k).2⟩

end

end Recursion.TreeProgram

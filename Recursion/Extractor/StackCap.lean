/-
  Recursion.Extractor.StackCap

  The step cap of a layout the verifier builds is at most its stack's size.
-/

module

public import LeanVM.Protocol.Extraction.Halting
public import LeanVM.Protocol.EndToEnd.Front.LayoutSizes

/-!
# The step cap and the stack

The step cap (`Extraction.stepCap`) counts the rows of the six opcode tables, the memory's words
and the bytecode's slots. Each of these eight tables has a committed column (leanVM's `capCol`),
hence a block of the stack of its height, so the cap is at most the stack's size.

* **`stepCap_verifierLayout_le`**: the step cap of `verifierLayout prog s` is at most `2` to its
  `stackLog`, at every size vector `s`;
* **`stepCap_le_of_buildLayout`**: every layout `buildLayout` builds for a program's bytecode has a
  step cap of at most `2 ^ stackLog`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front

@[expose] public section

/-- **The step cap of the verifier's layout is at most its stack's size**: the eight tables it
counts have distinct committed columns, hence distinct blocks of the stack of their heights. -/
theorem stepCap_verifierLayout_le (prog : LeanIsaProgram) (s : Sizes) :
    Extraction.stepCap (verifierLayout prog s) ≤ 2 ^ (verifierLayout prog s).stackLog := by
  rw [Halting.stepCap_verifierLayout, ← Halting.sum_kappa_capCol, stackLog_verifierLayout]
  let g : Fin 8 → Fin (blocks prog s).n := fun i ↦ blockOf (Halting.capCol i)
    (Halting.not_isVirtual_capCol i)
  have hg : ∀ i, kappa prog s (Halting.capCol i) = (blocks prog s).size (g i) := fun i ↦ by
    show _ = kappa prog s (stackOrder prog s)[(g i : ℕ)]
    rw [stackOrder_blockOf]
  have hinj : Function.Injective g := fun a b hab ↦ by
    have ha := stackOrder_blockOf prog s (Halting.capCol a) (Halting.not_isVirtual_capCol a)
    have hb := stackOrder_blockOf prog s (Halting.capCol b) (Halting.not_isVirtual_capCol b)
    have : Halting.capCol a = Halting.capCol b := by
      rw [← ha, ← hb]
      exact congrArg (fun x : Fin (blocks prog s).n ↦ (stackOrder prog s)[(x : ℕ)]) hab
    exact Halting.capCol_injective this
  calc ∑ i, 2 ^ kappa prog s (Halting.capCol i)
      = ∑ i, 2 ^ (blocks prog s).size (g i) := by simp only [hg]
    _ = ∑ b ∈ Finset.univ.image g, 2 ^ (blocks prog s).size b :=
        (Finset.sum_image (f := fun b ↦ 2 ^ (blocks prog s).size b) (s := Finset.univ)
          fun a _ b _ hab ↦ hinj hab).symm
    _ ≤ ∑ b, 2 ^ (blocks prog s).size b := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = (blocks prog s).total := (Blocks.total_eq_sum _).symm
    _ ≤ 2 ^ leanIsaμ prog s := blocks_fits prog s

/-- Six rows, read as a function of `Fin 6`, give back the list. -/
theorem ofFn_getD_six (rows : List ℕ) (h : rows.length = 6) :
    List.ofFn (fun j : Fin 6 ↦ rows.getD j 0) = rows := by
  match rows, h with
  | [_, _, _, _, _, _], _ => rfl

/-- **A layout built for a program's bytecode has a step cap of at most its stack's size.** -/
theorem stepCap_le_of_buildLayout (prog : LeanIsaProgram) {lm : ℕ} {rows : List ℕ} {L : Layout}
    (h : buildLayout (bytecodeWords prog) lm rows = some L) :
    Extraction.stepCap L ≤ 2 ^ L.stackLog := by
  have hlm := logMem_of_buildLayout h
  have hlen : rows.length = 6 := by
    unfold buildLayout at h
    split at h
    · cases h
    · split_ifs at h with hc
      exact hc.2.2.2.2.2
  let s : Sizes := ⟨lm, hlm, fun j ↦ rows.getD j 0⟩
  have hrows : tableRows s = rows := ofFn_getD_six rows hlen
  have hb := buildLayout_eq prog s
  rw [show s.logMem = lm from rfl, hrows, h] at hb
  split_ifs at hb
  obtain rfl := (Option.some.inj hb)
  exact stepCap_verifierLayout_le prog s

end

end Recursion

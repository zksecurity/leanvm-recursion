/-
  Recursion.TreeProgram.Size

  The tree extractor's program: its indices and its size, by evaluation.
-/

module

public import Recursion.TreeProgram.Program
public import LeanVM.Cost.DecoderSize

/-!
# The tree extractor's program: its indices and its size, by evaluation

A firewall, as leanVM's `Cost/DecoderSize.lean`: the kernel evaluations over the program's bodies,
in a module of their own that imports only the program's definition.

* `treeProgram_indices_increasing`: the bodies' indices increase from the entry's `0`;
* **`treeProgram_size_le_measured`**: the program's size is at most `473982`, its exact size: the
  bodies' sizes (`473868`: the guest decoder's frame cells' literal, `415546`, leanVM's
  `guestLocsTable_size`, and the others', `58322`, the entry's among them) and two per index
  without a body (`57` of the `1102` indices).
-/

namespace Recursion.TreeProgram

open LeanVM.Cost LeanVM.Cost.Decoder

public section

/-- The bodies' indices increase from the entry's `0`. -/
theorem treeProgram_indices_increasing :
    increasingFrom 0 (treeExtractorTopC.costDeps.map (·.1)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The frame cells' literal is the bodies' one at its index (by unfolding: no body is
evaluated). -/
theorem treeProgramBodies_filter_locs :
    treeProgramBodies.filter (fun p ↦ p.1 == guestLocsTableC.costIdx) =
      [(guestLocsTableC.costIdx, guestLocsTableC.costBody)] := by
  rfl

/-- **The program's size**, evaluated: the bodies' sizes, the frame cells' literal
(`guestLocsTable_size`) and the others (`decide`, which reads the literal's index alone), and two
per index without a body. -/
theorem treeProgram_size_le_measured : treeExtractorProgram.size ≤ 473982 := by
  have h := size_ofList_add_length treeProgramBodies (by
    rw [treeProgramBodies_eq, List.map_cons]
    exact nodup_of_increasing treeProgram_indices_increasing)
  have hb := bodies_size_bound_of_split treeProgramBodies guestLocsTableC.costIdx 1101 415546 58322
    473868 1044 _ treeProgramBodies_filter_locs guestLocsTable_size (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel)
  have hl : treeProgramBodies.length = 1045 := by decide +kernel
  unfold treeExtractorProgram
  omega

end

end Recursion.TreeProgram

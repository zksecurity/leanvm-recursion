/-
  Recursion.TreeProgram.Run

  The tree extractor's program outputs the tree within its size bound and budget.
-/

module

public import Recursion.TreeProgram.Size
public import Recursion.TreeProgram.TreeCost

/-!
# The tree extractor's program, run

* `runsBody_treeEntry`: the entry runs the compiled top on the input's five fields, at `13` more;
* `decodeTree_encodeValue`: the parse of a tree's encoding is the tree;
* **`treeExtractorRunningTime_of`**: `TreeExtractorRunningTime treeExtractorProgram`: the
  program's size is within the bound (`treeProgram_size_le_measured`), its run within the budget
  (`treeExtractorTop_cost`), and its output, parsed, is `extractTree compiledGuestWitnessDecoder L d
  s π` (`treeExtractorTop_eq`).
-/

namespace Recursion.TreeProgram

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node LeanVM.Cost LeanVM.Cost.Bounds

public section

/-! ## The program -/

/-- The program holds its bodies: their indices are distinct (`Size.lean`). -/
theorem treeProgram_includes_all : Includes treeExtractorProgram treeProgramBodies := by
  refine includes_ofList _ ?_
  rw [treeProgramBodies_eq, List.map_cons]
  exact nodup_of_increasing treeProgram_indices_increasing

/-- The program holds the compiled tree extractor's bodies. -/
theorem treeProgram_includes : Includes treeExtractorProgram treeExtractorTopC.costDeps :=
  treeProgram_includes_all.mono fun _ hp ↦ by
    rw [treeProgramBodies_eq]; exact List.mem_cons_of_mem _ hp

/-- Its function `0` is the entry. -/
theorem treeProgram_entry :
    treeExtractorProgram[0]? = some (treeEntryBody treeExtractorTopC.costIdx) :=
  treeProgram_includes_all.get (by rw [treeProgramBodies_eq]; exact List.mem_cons_self)

/-- **The program's size is within `treeExtractorSizeBound`**. -/
theorem treeProgram_size_le : treeExtractorProgram.size ≤ treeExtractorSizeBound :=
  treeProgram_size_le_measured.trans (by decide)

/-- **The entry runs the top** on the input's five fields: at `13` more than the call. -/
theorem runsBody_treeEntry {P : MachineProgram} {j : ℕ} (hentry : P[0]? = some (treeEntryBody j))
    (L : List Bytes) (d : ℕ) (s : NodeStatement) (π : Proof) {v : MachineValue} {e : ℕ}
    (h : RunsBody P j [encodeValue Guest.guestProgram, encodeValue L, encodeValue d, encodeValue s,
      encodeValue π] v e) :
    RunsBody P 0 [encodeTreeExtractorInput L d s π] v (e + 13) := by
  let x := encodeTreeExtractorInput L d s π
  let env : List MachineValue := [encodeValue Guest.guestProgram, encodeValue L, encodeValue d,
    encodeValue s, encodeValue π, x]
  have hargs : RunsList P env [.position 0, .position 1, .position 2, .position 3, .position 4]
      [encodeValue Guest.guestProgram, encodeValue L, encodeValue d, encodeValue s, encodeValue π] 5 :=
    RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
      (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil))))
  have hcall := Runs.call hargs h
  have hx : Runs P [x] (.position 0) (.constructor 0 [encodeValue Guest.guestProgram, encodeValue L,
      encodeValue d, encodeValue s, encodeValue π]) 1 := Runs.var rfl
  have hcase := Runs.case (alts := [.call j [.position 0, .position 1, .position 2, .position 3,
    .position 4]]) hx rfl hcall
  exact RunsBody.intro hentry (hcase.cost_eq (by simp only [List.length_cons, List.length_nil]; omega))

/-! ## The parse -/

instance : LawfulMachineDecoding TreeNode := ⟨fun ⟨l, s, p, d⟩ ↦ by
  show (do pure ⟨← decodeValue (encodeValue l), ← decodeValue (encodeValue s),
    ← decodeValue (encodeValue p), ← decodeValue (encodeValue d)⟩ : Option TreeNode) = _
  simp only [decodeValue_encodeValue, Option.pure_def, Option.bind_eq_bind, Option.bind_some]⟩

/-- **A tree's encoding parses as the tree.** -/
theorem decodeTree_encodeValue (nodes : List TreeNode) : decodeTree (encodeValue nodes) = some nodes :=
  decodeValue_encodeValue nodes

/-! ## The running time -/

set_option maxRecDepth 100000 in
/-- **The tree extractor as one program**: its output within `treeExtractorSizeBound` and
`treeExtractorBudget`, parsed, is the tree. -/
theorem treeExtractorRunningTime_of : TreeExtractorRunningTime treeExtractorProgram := by
  intro L d s π
  have hspec := treeExtractorTopC.costSpec treeExtractorProgram treeProgram_includes
    Guest.guestProgram L d s π
  have hrun := runsBody_treeEntry treeProgram_entry L d s π hspec
  have hb := treeExtractorTop_cost treeExtractorProgram treeProgram_includes L d s π
  rw [outputWithin_of_runs treeProgram_size_le hrun hb, Option.bind_some, decodeTree_encodeValue,
    treeExtractorTop_eq]

end

end Recursion.TreeProgram

/-
  Recursion.Count.Rel.LeanIsaTables

  The leanISA instance's tables, decided by the kernel: their widths, constraints, flushes and
  count columns.
-/

module

public import LeanVM.Protocol.LeanIsa

/-!
# The leanISA tables, decided

The numbers `RecursionStatement/Count/Rel/LeanIsa.lean`'s prices are stated at, each a kernel
evaluation of leanVM's definitions: `9` tables of at most `92` columns, `165` columns in all; per
table at most `2` constraints, `56` flushes and `27` count columns; every table has a committed
column. The module imports only the definitions it evaluates.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Protocol LeanVM.Protocol.LeanIsa

@[expose] public section

set_option maxRecDepth 100000 in
theorem leanIsa_tables : ∀ j : Fin 9, width j ≤ 92 ∧ (constraints j).length ≤ 2 ∧
    (flushes j).length ≤ 56 ∧ (counts j).length ≤ 27 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem leanIsa_columns_length : columns.length = 165 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem leanIsa_committed : ∀ j : Fin 9, ∃ i : Fin (width j), ¬ IsVirtual ⟨j, i⟩ := by
  decide +kernel

end
end Recursion.Steps

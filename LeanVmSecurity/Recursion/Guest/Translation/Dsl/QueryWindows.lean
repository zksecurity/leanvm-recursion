/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PreconditionSynthesis

/-! Query contracts retain each original configuration and every consumed occurrence's exact decoded windows. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.QueryWindows
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Every query-count candidate comes from an exact matching source configuration; callers independently prove its value. -/
def counts (ast : Ast) (map : FrameMap) : List Nat := Id.run do
  let mut result := []
  for candidate in List.range 28 do
    for level in List.range 6 do
      let query : Option Nat := do
        let n ← map.integer ast (.index (.var "LIG_N_LEVELS") (.lit candidate))
        guard (level < n)
        let tableIndex := candidate * 6 + level
        let base := if level == 0 then 1 else 0
        let queries ← map.integer ast (.index (.var "LIG_QUERIES") (.lit tableIndex))
        guard ((← map.integer ast (.var "base")) == base)
        guard ((← map.integer ast (.var "odd")) == queries % 2 * base)
        for (formal, table) in [("depth", "LIG_TREE_DEPTH"), ("cap_depth", "LIG_CAP_DEPTH"),
            ("interleave", "LIG_INTERLEAVE"), ("leaf_cells", "LIG_LEAF_CELLS")] do
          guard ((← map.integer ast (.var formal)) == (← map.integer ast (.index (.var table) (.lit tableIndex))))
        pure (queries / (1 + base))
      if let some query := query then
        if !result.contains query then result := result ++ [query]
  return result

/-- The actual runtime count and every consumed window require independent exact caller derivations. -/
def equations (ast : Ast) (map : FrameMap) (count : Nat) : Option (List Equation) := do
  let stop ← PreconditionSynthesis.scalar ast map "n_iters_g"
  let output ← PreconditionSynthesis.scalar ast map "query_win_ptrs"
  let depth ← map.integer ast (.var "depth")
  let capDepth ← map.integer ast (.var "cap_depth")
  let base ← map.integer ast (.var "base")
  let odd ← map.integer ast (.var "odd")
  let path := depth - capDepth
  let windows := (path + 5) / 6
  pure (⟨stop, .constant (ofK (gpow count))⟩ ::
    (List.range (count * (1 + base) + odd)).flatMap fun j =>
      (List.range windows).map fun i =>
        ⟨FiniteRoots.term (.load (.load output (gpow j)) (gpow i)) 0
          (2 ^ min 6 (path - 6 * i)), .constant 0⟩)

/-- Each squeeze exports only the windows of occurrences decoded in its established prefix. -/
def decodedPrefix (ast : Ast) (map : FrameMap) (squeezes : Nat) : Option (List Equation) := do
  let depth ← map.integer ast (.index (.var "LIG_TREE_DEPTH") (.var "ml"))
  let capDepth ← map.integer ast (.index (.var "LIG_CAP_DEPTH") (.var "ml"))
  let offset ← map.integer ast (.index (.var "LIG_POSITIONS_OFF") (.var "ml"))
  let output ← PreconditionSynthesis.scalar ast map "query_win_ptrs"
  let path := depth - capDepth
  let windows := (path + 5) / 6
  pure ((List.range (squeezes * (192 / depth))).flatMap fun j =>
    (List.range (windows + 2)).map fun i =>
      let width := if i == windows then 1 else
        if i == windows + 1 then capDepth - 1 else min 6 (path - 6 * i)
      ⟨FiniteRoots.term (.load (.load output (gpow (offset + j))) (gpow i)) 0
        (2 ^ width), .constant 0⟩)

end LeanVmSecurity.Recursion.Translation.Dsl.QueryWindows

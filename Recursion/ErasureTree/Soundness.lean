/-
  Recursion.ErasureTree.Soundness

  Soundness of salted aggregation with the salted tree extractor program.
-/

module

public import Recursion.ErasureTree.Extracts
public import Recursion.Salted.Soundness

/-!
# Soundness of salted aggregation with the salted tree extractor program

`saltedAggregationSoundnessOfNodeExtractor` proves `SaltedAggregationSoundnessOfNodeExtractor`:
the program is `treeProgramOf G X`, the tree extractor `saltedTreeExtractor G X B C` extracts
(`saltedTreeExtractor_extracts`), and `saltedAggregationSoundness` at it is the statement, the
reduction's budget being `saltedReductionBudget` by definition.
-/

namespace Recursion.ErasureTree

open Recursion.Salted

public section

/-- **Soundness of salted aggregation with the salted tree extractor program.** -/
theorem saltedAggregationSoundnessOfNodeExtractor : SaltedAggregationSoundnessOfNodeExtractor := by
  intro G hG B C hdec X hX
  exact ⟨treeProgramOf G X, fun keccakCost hKeccak A depth nodes budget ↦
    saltedAggregationSoundness G hG (saltedTreeExtractor G X B C)
      (saltedTreeExtractor_extracts G X hG hdec hX) keccakCost hKeccak A depth nodes budget⟩

end

end Recursion.ErasureTree

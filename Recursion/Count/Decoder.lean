/-
  Recursion.Count.Decoder

  The stack decoder's price in the counting model is leanVM's proved bound for its compiled
  decoder.
-/

module

public import RecursionStatement.Count.Doom.Pub
public import LeanVM.Cost.Bounds.PMLane.Decode

/-!
# The stack decoder's price

`decodePrice_compiled`: the counting model's price of the stack's list decoder (`decodePrice`) is
the bound proved for leanVM's compiled decoder (`decodeStacksPMC`, the compiled
`decodeStacksDistinctPM`, `decodeStacksPMC_cost_worst`), which is `decodeStacks` at admissible
shapes (`decodeStacksDistinctPM_eq_decodeStacks`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Cost

@[expose] public section

/-- **The stack decoder's price**: leanVM's compiled decoder, in any program holding it, runs
within `decodePrice μ Lw` on a word read in at most `64` steps a column with rows of at most `Lw`
words, at an admissible shape, where it computes `decodeStacks`. -/
theorem decodePrice_compiled (P : MachineProgram)
    (hP : Includes P Extractor.decodeStacksPMC.costDeps) {μ R : ℕ} (hadm : Whir.Admissible μ R)
    (W : ℕ → List K) (WVal : MachineValue)
    (hW : ∀ a, RunsApp P WVal [encodeValue a] (encodeValue (W a))) {Lw : ℕ}
    (hBW : ∀ v : ℕ, v < 2 ^ 64 → appCost P WVal [encodeValue v] ≤ 64)
    (hLw : ∀ v, (W v).length ≤ Lw) :
    machineCost P Extractor.decodeStacksPMC.costIdx [encodeValue μ, encodeValue R, WVal] ≤
        Steps.decodePrice μ Lw ∧
      Extraction.Fast.decodeStacksDistinctPM μ R W = Extraction.decodeStacks μ R W :=
  ⟨Bounds.PMLane.decodeStacksPMC_cost_worst P hP hadm W WVal hW hBW hLw,
    Extraction.Fast.decodeStacksDistinctPM_eq_decodeStacks hadm W⟩

end
end Recursion

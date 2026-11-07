/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.SourceRefinement
/-! Source fingerprints and identity padding of the native product-tree leaves. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Honest table padding agrees with the protocol correction on every transmitted coordinate. -/
theorem paddingRow_used (t : Fin 6) (c : Nat) (used : tableValueUsed t c) :
    ofK ((Prover.paddingRow (tableOpcode t))[c]?.getD 0) = Protocol.paddingRow t c := by
  rcases used with ⟨width, middle⟩
  by_cases keccak : t.val = 5
  · have same : t = 5 := Fin.ext keccak
    subst t
    change c < 115 at width
    have outside : ¬ (65 ≤ c ∧ c < 90) := fun h => middle ⟨rfl, h⟩
    change ofK ((Prover.paddingRow .keccak)[c]?.getD 0) = Protocol.paddingRow 5 c
    by_cases output : 90 ≤ c
    · simp only [Prover.paddingRow, ↓reduceIte]
      rw [Array.getElem?_append_right (by
        simp only [Array.size_append, Array.size_replicate, Array.size_ofFn]; omega)]
      simp only [Array.size_append, Array.size_replicate, Array.size_ofFn]
      rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; omega)]
      simp only [Option.getD_some, Array.getElem_ofFn, Protocol.paddingRow,
        show (5 : Fin 6).val = 5 from rfl, output, width, and_self, ↓reduceDIte]
    · have low : c < 65 := by omega
      simp only [Prover.paddingRow, ↓reduceIte, Array.getElem?_append,
        Array.size_append, Array.size_replicate, Array.size_ofFn,
        show c < 65 + 25 by omega, low, Array.getElem?_replicate, ↓reduceIte,
        Option.getD_some, Protocol.paddingRow, show (5 : Fin 6).val = 5 from rfl,
        output, false_and, and_false, ↓reduceDIte, show ofK 0 = (0 : E) from rfl]
  · have op : tableOpcode t ≠ .keccak := by
      fin_cases t <;> first | exact False.elim (keccak rfl) | decide
    simp only [Prover.paddingRow, op, ↓reduceIte, Array.getElem?_replicate, width,
      Option.getD_some, Protocol.paddingRow, keccak, false_and, ↓reduceDIte, show ofK 0 = (0 : E) from rfl]

/-- Each table source form depends only on the table phase's transmitted coordinates. -/
theorem tableSourceForm_congr (alpha : Fin 4 → E) (beta : E) (t : Fin 6)
    (f : AbstractInteraction K) (flush : f ∈ flushes t) (v w : Nat → E)
    (agree : ∀ c, tableValueUsed t c → v c = w c) :
    Protocol.Bus.form alpha beta (.table t f) v = Protocol.Bus.form alpha beta (.table t f) w := by
  have tuple : flushTuple t f v = flushTuple t f w := by
    funext i
    unfold flushTuple
    split_ifs
    · rfl
    · exact rowPolynomial_eval_congr t _
        (Protocol.Bus.flush_transmitted t f flush ⟨i.val - 1, by omega⟩) v w agree
  simp only [Protocol.Bus.form, tuple]

end
end LeanVmSecurity.Prover.Bus

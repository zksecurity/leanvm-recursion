/-
  Recursion.KeccakPrice.Price

  Keccak-f[1600] on leanVM's cost machine: the program computes it, and its price is at most
  `13196` on every state.
-/

module

public import Recursion.KeccakPrice.Runs
public import Recursion.ErasureTree.ShiftFixed

/-!
# The price of Keccak-f[1600] on the cost machine

`keccakFProgram` (`Recursion/KeccakPrice/Program.lean`) computes `keccakF1600` on every state
(`keccakFProgram_computes`), and its run costs at most `13196` steps of the machine on every state
(`keccakFProgram_price`); together, the program's output within its size and the budget `13196` is
the permuted state (`keccakFProgram_outputWithin`), also in every program that holds it shifted
(`keccakFProgram_shifted`).

**Where the steps go** (`Runs.lean`): the entry, `103`: `4` to read each lane, `2` for the one
lane complemented at the start, the call. Each of the `24` rounds: `θ`, at most `402`: the five
parities `C`, `10` each with their `let`; the five values `D`, `12` each (the rotation by one
`9`); lane `0` of `B`, `3`; each of the other `24` lanes of `B`, at most `12`
(the XOR with `D` `3`, the rotation at most `9`); the call. `χ`: `5` a lane, `2` for each literal
(a complement or `ι`'s constant, `160` in all over the `24` rounds), the call, and in the last round
the list and the array (`3` a cell, `1` and `26`). So `12876 + 2 · 160 = 13196`.

The bound is reached when every lane entering a rotation by `r > 0` is at least `2^(64 - r)`; the
price is lower by one for each such lane below `2^(64 - r)` and by one more for each that is `0`,
as the shift and the mask of `rotT` then read one limb fewer.
-/

namespace Recursion.KeccakPrice

open LeanVM.Cost LeanVM.Semantics Recursion.ErasureTree Recursion.Salted

public section

/-- **The program computes Keccak-f[1600]**: on the encoding of every state, function `0` of
`keccakFProgram` returns the encoding of the permuted state. -/
theorem keccakFProgram_computes (a : KeccakState) :
    ∃ c, RunsBody keccakFProgram 0 [encodeValue a] (encodeValue (keccakF1600 a)) c :=
  let ⟨c, _, h⟩ := runs_keccakF a
  ⟨c, h⟩

/-- **Its price is at most `13196`** on every state. -/
theorem keccakFProgram_price (a : KeccakState) {v : MachineValue} {c : ℕ}
    (h : RunsBody keccakFProgram 0 [encodeValue a] v c) : c ≤ 13196 := by
  obtain ⟨c', hc', h'⟩ := runs_keccakF a
  rw [(RunsBody.unique h h').2, ← keccakFPriceBound_eq]
  exact hc'

/-- **Within its size and the budget `13196`**, the program outputs the permuted state. -/
theorem keccakFProgram_outputWithin (a : KeccakState) :
    outputWithin keccakFProgram (MachineProgram.size keccakFProgram) 13196 (encodeValue a) =
      some (encodeValue (keccakF1600 a)) := by
  obtain ⟨c, hc, h⟩ := runs_keccakF a
  exact outputWithin_of_runs le_rfl h (keccakFPriceBound_eq ▸ hc)

/-- **In a program that holds it shifted by `o`**, function `o` computes Keccak-f[1600] within
`13196`. -/
theorem keccakFProgram_shifted {Q : MachineProgram} {o : ℕ} (hQ : HoldsShifted o keccakFProgram Q)
    (a : KeccakState) :
    ∃ c ≤ 13196, RunsBody Q o [encodeValue a] (encodeValue (keccakF1600 a)) c := by
  obtain ⟨c, hc, h⟩ := runs_keccakF a
  have := runsBody_shift hQ h
  simp only [List.map_cons, List.map_nil, ShiftFixed.fixed, Nat.zero_add] at this
  exact ⟨c, keccakFPriceBound_eq ▸ hc, this⟩

end

end Recursion.KeccakPrice

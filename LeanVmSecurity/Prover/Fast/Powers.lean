/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.Kernels

/-! Checked reusable exponent-address powers. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast
open LeanVmSecurity.Field

/-- Consecutive powers with multiplication performed by the word kernel. -/
def powersFrom : Nat → K → List K → List K
  | 0, _, acc => acc.reverse
  | n + 1, power, acc => powersFrom n (nextPower power) (power :: acc)

/-- The word loop preserves every consecutive power and accumulator element. -/
theorem powersFrom_eq (n : Nat) (power : K) (acc : List K) :
    powersFrom n power acc = Prover.powersFrom n power acc := by
  induction n generalizing power acc with
  | zero => rfl
  | succ n ih => simp only [powersFrom, Prover.powersFrom, nextPower_eq, ih]

/-- A finite cache whose stored entries are all checked by the kernel proof. -/
structure Powers where
  /-- Consecutive powers in exponent order. -/
  values : Array K
  /-- Every stored coordinate denotes its index's exponent address. -/
  correct : ∀ i (h : i < values.size), values[i] = gpow i

/-- Build a reusable consecutive-power cache inside the measured execution or builder. -/
def Powers.build (n : Nat) : Powers where
  values := (powersFrom n 1 []).toArray
  correct := by
    intro i hi
    have hvalues : (powersFrom n 1 []).toArray = powerTable n := by
      rw [powersFrom_eq]; rfl
    simp only [hvalues] at hi ⊢
    have hsize : (powerTable n).size = n := by
      have spec := Prover.powersFrom_spec n 0 []
      simp only [pow_zero, List.reverse_nil, List.nil_append, Nat.zero_add] at spec
      simp only [powerTable, spec, List.size_toArray, List.length_ofFn]
    have hn : i < n := hsize ▸ hi
    have he := powerTable_get n ⟨i, hn⟩
    simpa only [Array.getElem?_eq_getElem hi, Option.getD_some] using he

/-- Read a cached power, computing powers beyond its finite prefix with the same word kernel. -/
@[inline] def Powers.get (cache : Powers) (i : Nat) : K :=
  if h : i < cache.values.size then cache.values[i] else powK g i

/-- Cached and uncached exponent addressing agree at every natural index. -/
@[simp] theorem Powers.get_eq (cache : Powers) (i : Nat) : cache.get i = gpow i := by
  unfold get
  split
  · exact cache.correct _ _
  · exact powK_eq g i

end LeanVmSecurity.Prover.Fast

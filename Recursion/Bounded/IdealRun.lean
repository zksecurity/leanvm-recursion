/-
  Recursion.Bounded.IdealRun

  An oracle program's run as a computation with queries to the permutation: at most its time
  divided by the call price and one in queries, and against a permutation the program's run.
-/

module

public import Recursion.Bounded.Simulation
public import RecursionStatement.Salted.Comparison
public import Recursion.QueryCost

/-!
# An oracle program's run with oracle queries

`continueComp P c time fuel rounds s` is the rest of an oracle program's run (`continueRun`), a
call at `c` steps, as a computation that asks its calls of the permutation's oracle, and stops (with
nothing) at a call that would take the run beyond `time` steps.

* `continueComp_then`: run within `time - c · S` steps, from `s` steps its queries and a last
  charge are together at most `max ((time - s) / c) S`, where the last charge is at most `S` on
  every output and at most `(time - s') / c` on a result at `s'` steps; a call costs the run at
  least `c + 1` steps (a round's price is at least one, `price_pos`), and a call is asked only where
  at least `c + 1` steps are left before `time - c · S`.
* `simulateQ_continueComp`: against a permutation `π`, where the program's run continues to `out`
  within `time` steps, it returns `out`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics Common
open OracleComp OracleSpec

@[expose] public section

/-- **The rest of an oracle program's run with oracle queries**, a call at `callPrice` steps, at
most `time` steps in all: on a result, the result and the steps; on a call that leaves at least
`callPrice + 1` steps, the query asked of the permutation's oracle and the next round on its
answer; nothing otherwise. -/
noncomputable def continueComp (P : OracleProgram) (callPrice time fuel : ℕ) :
    ℕ → MachineValue × ℕ →
      OracleComp (permutationOracleSpec KeccakState) (Option (MachineValue × ℕ))
  | 0, _ => pure none
  | rounds + 1, (value, steps) =>
    match value with
    | .constructor 0 [result] => pure (some (result, steps))
    | .constructor 1 [query, .closure function captured] =>
      match (decodeValue query : Option (PermutationQuery KeccakState)) with
      | none => pure none
      | some q =>
        if steps + callPrice + 1 ≤ time then
          liftM ((permutationOracleSpec KeccakState).query q) >>= fun answer ↦
            match evaluateFunctionBody P (fuel + 1) function (captured ++ [encodeValue answer]) with
            | none => pure none
            | some (value', price) =>
              continueComp P callPrice time fuel rounds
                (value', steps + price + captured.length + callPrice)
        else pure none
    | _ => pure none

/-- **The run's queries and a last charge together**: run within `time - c · S` steps, from `s`
steps, the queries and `final` of the output are together at most `max ((time - s) / c) S`, where
`final` is at most `S` on every output and at most `(time - s') / c` on a result at `s'` steps. -/
theorem continueComp_then (P : OracleProgram) {c : ℕ} (hc : 1 ≤ c) (time S fuel : ℕ)
    (final : Option (MachineValue × ℕ) → ℕ) (hnone : ∀ o, final o ≤ S ∨ ∃ result steps,
      o = some (result, steps) ∧ final o ≤ (time - steps) / c) :
    ∀ rounds (s : MachineValue × ℕ),
      QueryCostThenAtMost (continueComp P c (time - c * S) fuel rounds s) (fun _ ↦ 1) final
        (max ((time - s.2) / c) S)
  | 0, _ => by
    rcases hnone none with h | ⟨_, _, h, -⟩
    · exact h.trans (le_max_right _ _)
    · cases h
  | rounds + 1, (value, steps) => by
    have hn : final none ≤ S := by
      rcases hnone none with h | ⟨_, _, h, -⟩
      · exact h
      · cases h
    unfold continueComp
    split
    · show final (some _) ≤ _
      rcases hnone (some (_, steps)) with h | ⟨_, _, h, h'⟩
      · exact h.trans (le_max_right _ _)
      · cases h
        exact h'.trans (le_max_left _ _)
    · split
      · exact hn.trans (le_max_right _ _)
      · split
        · rename_i hs
          rw [queryCostThen_query_bind_iff]
          -- at least `c · S + c + 1` steps are left, so at least `S + 1` evaluations
          have h1 : c * (S + 1) ≤ time - steps := by
            rw [Nat.mul_add, Nat.mul_one]
            have := Nat.le_sub_of_add_le hs
            omega
          have hS : S + 1 ≤ (time - steps) / c := (Nat.le_div_iff_mul_le hc).mpr (by
            rw [Nat.mul_comm]; exact h1)
          have hmax : max ((time - steps) / c) S = (time - steps) / c := max_eq_left (by omega)
          rw [hmax]
          refine ⟨by omega, fun u ↦ ?_⟩
          split
          · exact hn.trans (by omega)
          · rename_i value' price he
            have hp := (price_pos P).2.2 _ _ _ _ _ he
            refine (continueComp_then P hc time S fuel final hnone rounds _).mono ?_
            simp only
            -- the next round starts at least `c + 1` steps later
            have key : ∀ n, steps + c + 1 ≤ n → (time - n) / c + 1 ≤ (time - steps) / c :=
              fun n hn ↦ by
                have h3 : time - n + c ≤ time - steps := by omega
                calc (time - n) / c + 1 = (time - n + c) / c := by
                      rw [Nat.add_div_right _ (by omega)]
                  _ ≤ (time - steps) / c := Nat.div_le_div_right h3
            refine max_le (Nat.le_sub_of_add_le (key _ (by omega))) (by omega)
        · exact hn.trans (le_max_right _ _)
    · exact hn.trans (le_max_right _ _)

/-- **A permutation's answer** to a query of the program is its oracle's answer. -/
theorem permutationAnswer_coe (π : Equiv.Perm KeccakState) (q : PermutationQuery KeccakState) :
    permutationAnswer (⇑π) q = permutationImpl π q := by
  cases q with
  | forward x => rfl
  | inverse y =>
    show Function.invFun (⇑π) y = π.symm y
    apply π.injective
    rw [Function.invFun_eq (f := ⇑π) ⟨π.symm y, π.apply_symm_apply y⟩, π.apply_symm_apply]

/-- **Against a permutation, the run with queries is the program's run**, where that run continues
to `out` within `time` steps. -/
theorem simulateQ_continueComp (π : Equiv.Perm KeccakState) {P : OracleProgram} {c : ℕ}
    {s out : MachineValue × ℕ} (h : Continues P c (⇑π) s out) :
    ∀ time fuel rounds, out.2 ≤ time → out.2 ≤ fuel → out.2 - s.2 < rounds →
      simulateQ (permutationImpl π) (continueComp P c time fuel rounds s) =
        (pure (some out) : Id _) := by
  induction h with
  | done result steps =>
    intro time fuel rounds _ _ hr
    obtain ⟨r, rfl⟩ : ∃ r, rounds = r + 1 := ⟨rounds - 1, by omega⟩
    simp [continueComp]
  | @call query function captured q value price steps out hq hb h ih =>
    intro time fuel rounds ht hf hr
    obtain ⟨r, rfl⟩ : ∃ r, rounds = r + 1 := ⟨rounds - 1, by omega⟩
    have hle := h.le
    simp only at hle hr ht hf
    have hp := runsBody_price_pos hb
    obtain ⟨n, hn⟩ := hb
    have h1 := (eval_fuel P).2.2 _ _ _ _ _ hn
    have h2 := evalBody_le (show price + 1 ≤ fuel + 1 by omega) h1
    rw [permutationAnswer_coe] at h2
    have hs : steps + c + 1 ≤ time := by omega
    simp only [continueComp, hq, hs, ↓reduceIte, simulateQ_bind, simulateQ_spec_query]
    show simulateQ (permutationImpl π) (match evaluateFunctionBody P (fuel + 1) function
      (captured ++ [encodeValue (permutationImpl π q)]) with
      | none => pure none
      | some (value', price) =>
        continueComp P c time fuel r (value', steps + price + captured.length + c)) = _
    rw [h2]
    exact ih time fuel r ht hf (by simp only; omega)

end
end Recursion.Salted

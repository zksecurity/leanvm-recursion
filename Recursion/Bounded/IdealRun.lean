/-
  Recursion.Bounded.IdealRun

  An oracle program's run as a computation with queries to the permutation: at most its time
  divided by the call price and one in queries, and against a permutation the program's run.
-/

module

public import Recursion.Bounded.Simulation
public import RecursionStatement.Salted.Comparison

/-!
# An oracle program's run with oracle queries

`continueComp P c time fuel rounds s` is the rest of an oracle program's run (`continueRun`), a
call at `c` steps, as a computation that asks its calls of the permutation's oracle, and stops (with
nothing) at a call that would take the run beyond `time` steps.

* `continueComp_cost`: from `s` steps it asks at most `(time - s) / (c + 1)` queries, a call
  costing the run at least `c + 1` steps (a round's price is at least one, `price_pos`).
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

/-- **The run asks at most `(time - steps) / (c + 1)` queries.** -/
theorem continueComp_cost (P : OracleProgram) (c time fuel : ℕ) :
    ∀ rounds (s : MachineValue × ℕ),
      QueryCostAtMost (continueComp P c time fuel rounds s) (fun _ ↦ 1) ((time - s.2) / (c + 1))
  | 0, _ => trivial
  | rounds + 1, (value, steps) => by
    unfold continueComp
    split
    · trivial
    · split
      · trivial
      · split
        · rename_i hs
          rw [isWeightBound_query_bind_iff]
          have hq : time - steps = (time - steps - (c + 1)) + (c + 1) := by omega
          have hd : (time - steps) / (c + 1) = (time - steps - (c + 1)) / (c + 1) + 1 := by
            rw [hq, Nat.add_div_right _ (Nat.succ_pos c), Nat.add_sub_cancel]
          refine ⟨by simp only; rw [hd]; exact Nat.le_add_left _ _, fun u ↦ ?_⟩
          split
          · trivial
          · rename_i value' price he
            have hp := (price_pos P).2.2 _ _ _ _ _ he
            refine (continueComp_cost P c time fuel rounds _).mono ?_
            simp only
            rw [hd, Nat.add_sub_cancel]
            exact Nat.div_le_div_right (by omega)
        · trivial
    · trivial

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

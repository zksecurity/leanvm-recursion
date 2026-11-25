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

`continueCompWith P ask price time fuel rounds s` is the rest of an oracle program's run with an
oracle (`continueRunWith`), its queries `Q` at `price q` steps, as a computation that asks each
query by `ask`, and stops (with nothing) at a query that would take the run beyond `time` steps.
`continueComp P c time fuel rounds s` is the rest of the run against a permutation, a call at `c`
steps, asked of the permutation's oracle.

* `continueCompWith_then`: where asking `q` costs at most `w q` and `c · w q ≤ u · (price q + 1)`,
  run within `time - c · S` steps, from `s` steps its queries and a last charge are together at
  most `max (u · (time - s) / c) S`, where the last charge is at most `S` on every output and at
  most `u · (time - s') / c` on a result at `s'` steps; a query costs the run at least its price and
  one step (a round's price is at least one, `price_pos`), and a query is asked only where at least
  that many steps are left before `time - c · S`. `continueComp_then` is the case of a permutation,
  `u = 1` and a call costing one.
* `simulateQ_continueCompWith`: where the oracle's implementation answers every query as `answer`
  does, and the program's run with `answer` continues to `out` within `time` steps, the run with
  queries returns `out`; `simulateQ_continueComp` is the case of a permutation `π`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics Common
open OracleComp OracleSpec

@[expose] public section

section
variable {Q : Type} [MachineDecoding Q] {ι : Type} {spec : OracleSpec ι}

/-- **The rest of an oracle program's run with oracle queries**, its queries `Q` asked by `ask`, a
query `q` at `price q` steps, at most `time` steps in all: on a result, the result and the steps;
on a call whose query leaves at least its price and one step, the query asked and the next round
on its answer; nothing otherwise. -/
noncomputable def continueCompWith (P : OracleProgram) (ask : Q → OracleComp spec KeccakState)
    (price : Q → ℕ) (time fuel : ℕ) :
    ℕ → MachineValue × ℕ → OracleComp spec (Option (MachineValue × ℕ))
  | 0, _ => pure none
  | rounds + 1, (value, steps) =>
    match value with
    | .constructor 0 [result] => pure (some (result, steps))
    | .constructor 1 [query, .closure function captured] =>
      match (decodeValue query : Option Q) with
      | none => pure none
      | some q =>
        if steps + price q + 1 ≤ time then
          ask q >>= fun answer ↦
            match evaluateFunctionBody P (fuel + 1) function (captured ++ [encodeValue answer]) with
            | none => pure none
            | some (value', cost) =>
              continueCompWith P ask price time fuel rounds
                (value', steps + cost + captured.length + price q)
        else pure none
    | _ => pure none

/-- A query of price `p` costing `w` units, `c · w ≤ u · (p + 1)`, asked at `steps` where it leaves
`p + 1` steps before `time`, leaves `w` units fewer after the next round. -/
theorem step_budget {c u time steps n p w : ℕ} (hc : 1 ≤ c) (hw : c * w ≤ u * (p + 1))
    (hs : steps + p + 1 ≤ time) (hn : steps + p + 1 ≤ n) :
    u * (time - n) / c + w ≤ u * (time - steps) / c := by
  refine (Nat.le_div_iff_mul_le hc).mpr ?_
  have h1 : u * (time - n) + u * (p + 1) ≤ u * (time - steps) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h2 := Nat.div_mul_le_self (u * (time - n)) c
  rw [Nat.add_mul, Nat.mul_comm w]
  omega

/-- **The run's queries and a last charge together**: where asking `q` costs at most `w q` and
`c · w q ≤ u · (price q + 1)`, run within `time - c · S` steps, from `s` steps, the queries and
`final` of the output are together at most `max (u · (time - s) / c) S`, where `final` is at most
`S` on every output and at most `u · (time - s') / c` on a result at `s'` steps. -/
theorem continueCompWith_then (P : OracleProgram) (ask : Q → OracleComp spec KeccakState)
    (price : Q → ℕ) (cost : ι → ℕ) (w : Q → ℕ) (hask : ∀ q, QueryCostAtMost (ask q) cost (w q))
    {c u : ℕ} (hc : 1 ≤ c) (hu : 1 ≤ u) (hw : ∀ q, c * w q ≤ u * (price q + 1)) (time S fuel : ℕ)
    (final : Option (MachineValue × ℕ) → ℕ) (hnone : ∀ o, final o ≤ S ∨ ∃ result steps,
      o = some (result, steps) ∧ final o ≤ u * (time - steps) / c) :
    ∀ rounds (s : MachineValue × ℕ),
      QueryCostThenAtMost (continueCompWith P ask price (time - c * S) fuel rounds s) cost final
        (max (u * (time - s.2) / c) S)
  | 0, _ => by
    rcases hnone none with h | ⟨_, _, h, -⟩
    · exact h.trans (le_max_right _ _)
    · cases h
  | rounds + 1, (value, steps) => by
    have hn : final none ≤ S := by
      rcases hnone none with h | ⟨_, _, h, -⟩
      · exact h
      · cases h
    unfold continueCompWith
    split
    · show final (some _) ≤ _
      rcases hnone (some (_, steps)) with h | ⟨_, _, h, h'⟩
      · exact h.trans (le_max_right _ _)
      · cases h
        exact h'.trans (le_max_left _ _)
    · split
      · exact hn.trans (le_max_right _ _)
      · split
        · rename_i q _ hs
          -- at least `c · S + price q + 1` steps are left, so at least `S + w q` units
          have h1 : c * (S + w q) ≤ u * (time - steps) := by
            have := hw q
            have h2 : c * S + (price q + 1) ≤ time - steps := by
              have := Nat.le_sub_of_add_le hs
              omega
            calc c * (S + w q) = c * S + c * w q := Nat.mul_add _ _ _
              _ ≤ u * (c * S) + u * (price q + 1) := by
                  have := Nat.le_mul_of_pos_left (c * S) hu
                  omega
              _ = u * (c * S + (price q + 1)) := (Nat.mul_add _ _ _).symm
              _ ≤ u * (time - steps) := Nat.mul_le_mul_left _ h2
          have hS : S + w q ≤ u * (time - steps) / c := (Nat.le_div_iff_mul_le hc).mpr (by
            rw [Nat.mul_comm]; exact h1)
          have hmax : max (u * (time - steps) / c) S = u * (time - steps) / c :=
            max_eq_left (by omega)
          rw [hmax]
          refine (QueryCostThenAtMost.bind_left (b := u * (time - steps) / c - w q) (hask q)
            fun a ↦ ?_).mono (by omega)
          split
          · exact hn.trans (by omega)
          · rename_i value' cost' he
            have hp := (price_pos P).2.2 _ _ _ _ _ he
            refine (continueCompWith_then P ask price cost w hask hc hu hw time S fuel final
              hnone rounds _).mono ?_
            simp only
            -- the next round starts at least `price q + 1` steps later
            refine max_le (Nat.le_sub_of_add_le (step_budget hc (hw q) (by omega) (by omega)))
              (by omega)
        · exact hn.trans (le_max_right _ _)
    · exact hn.trans (le_max_right _ _)

/-- **Where the oracle answers as `answer`, the run with queries is the program's run with
`answer`**, where that run continues to `out` within `time` steps. -/
theorem simulateQ_continueCompWith {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec m) {P : OracleProgram} {ask : Q → OracleComp spec KeccakState}
    {answer : Q → KeccakState} {price : Q → ℕ}
    (hask : ∀ q, simulateQ impl (ask q) = (pure (answer q) : m KeccakState))
    {s out : MachineValue × ℕ} (h : ContinuesWith P answer price s out) :
    ∀ time fuel rounds, out.2 ≤ time → out.2 ≤ fuel → out.2 - s.2 < rounds →
      simulateQ impl (continueCompWith P ask price time fuel rounds s) = pure (some out) := by
  induction h with
  | done result steps =>
    intro time fuel rounds _ _ hr
    obtain ⟨r, rfl⟩ : ∃ r, rounds = r + 1 := ⟨rounds - 1, by omega⟩
    simp [continueCompWith]
  | @call query function captured q value cost steps out hq hb h ih =>
    intro time fuel rounds ht hf hr
    obtain ⟨r, rfl⟩ : ∃ r, rounds = r + 1 := ⟨rounds - 1, by omega⟩
    have hle := h.le
    simp only at hle hr ht hf
    have hp := runsBody_price_pos hb
    obtain ⟨n, hn⟩ := hb
    have h1 := (eval_fuel P).2.2 _ _ _ _ _ hn
    have h2 := evalBody_le (show cost + 1 ≤ fuel + 1 by omega) h1
    have hs : steps + price q + 1 ≤ time := by omega
    simp only [continueCompWith, hq, hs, ↓reduceIte, simulateQ_bind, hask, pure_bind]
    show simulateQ impl (match evaluateFunctionBody P (fuel + 1) function
      (captured ++ [encodeValue (answer q)]) with
      | none => pure none
      | some (value', cost') =>
        continueCompWith P ask price time fuel r
          (value', steps + cost' + captured.length + price q)) = _
    rw [h2]
    exact ih time fuel r ht hf (by simp only; omega)

end

/-- **The rest of an oracle program's run with oracle queries** against a permutation, a call at
`callPrice` steps asked of the permutation's oracle. -/
noncomputable abbrev continueComp (P : OracleProgram) (callPrice time fuel : ℕ) :
    ℕ → MachineValue × ℕ →
      OracleComp (permutationOracleSpec KeccakState) (Option (MachineValue × ℕ)) :=
  continueCompWith P (Q := PermutationQuery KeccakState)
    (fun q ↦ liftM ((permutationOracleSpec KeccakState).query q)) (fun _ ↦ callPrice) time fuel

/-- **The run's queries and a last charge together**, against a permutation: run within
`time - c · S` steps, from `s` steps, the queries and `final` of the output are together at most
`max ((time - s) / c) S`, where `final` is at most `S` on every output and at most
`(time - s') / c` on a result at `s'` steps. -/
theorem continueComp_then (P : OracleProgram) {c : ℕ} (hc : 1 ≤ c) (time S fuel : ℕ)
    (final : Option (MachineValue × ℕ) → ℕ) (hnone : ∀ o, final o ≤ S ∨ ∃ result steps,
      o = some (result, steps) ∧ final o ≤ (time - steps) / c) (rounds : ℕ)
    (s : MachineValue × ℕ) :
    QueryCostThenAtMost (continueComp P c (time - c * S) fuel rounds s) (fun _ ↦ 1) final
      (max ((time - s.2) / c) S) := by
  have hask : ∀ q : PermutationQuery KeccakState,
      QueryCostAtMost (liftM ((permutationOracleSpec KeccakState).query q) :
        OracleComp (permutationOracleSpec KeccakState) KeccakState) (fun _ ↦ 1) 1 := by
    intro q
    rw [← bind_pure (liftM ((permutationOracleSpec KeccakState).query q) :
      OracleComp (permutationOracleSpec KeccakState) KeccakState), isWeightBound_query_bind_iff]
    exact ⟨le_rfl, fun _ ↦ by simp [isWeightBound_pure]⟩
  have h := continueCompWith_then P (Q := PermutationQuery KeccakState)
    (fun q ↦ liftM ((permutationOracleSpec KeccakState).query q)) (fun _ ↦ c) (fun _ ↦ 1)
    (fun _ ↦ 1) hask hc le_rfl (fun _ ↦ by omega) time S fuel final
    (fun o ↦ by simpa only [Nat.one_mul] using hnone o) rounds s
  simpa only [Nat.one_mul] using h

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
    {s out : MachineValue × ℕ} (h : Continues P c (⇑π) s out) (time fuel rounds : ℕ)
    (ht : out.2 ≤ time) (hf : out.2 ≤ fuel) (hr : out.2 - s.2 < rounds) :
    simulateQ (permutationImpl π) (continueComp P c time fuel rounds s) =
      (pure (some out) : Id _) := by
  refine simulateQ_continueCompWith (permutationImpl π) (fun q ↦ ?_) h time fuel rounds ht hf hr
  rw [permutationAnswer_coe]
  simp only [simulateQ_spec_query]
  rfl

end
end Recursion.Salted

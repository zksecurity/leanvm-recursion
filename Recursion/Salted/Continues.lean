/-
  Recursion.Salted.Continues

  The rest of an oracle program's run without fuel, and runs that start in a function's body.
-/

module

public import RecursionStatement.Salted.OracleProgram
public import Recursion.Salted.Reduction

/-!
# The rest of a run

* `price_pos`: every run of the machine has price at least `1`.
* `ContinuesWith P answer price s out`: the rest of an oracle program's run with an oracle from
  the value a round ends with and the steps so far, without fuel; `continuesWith_of_runWith` and
  `runWith_of_continuesWith` relate it to `OracleProgram.runWith` at a time at least the run's
  steps. `Continues P c f` is the rest of the run against `f`, a call at `c` steps.
* `ContinuesWith.shift`: the rest of a run from more steps; `ContinuesWith.map`: the rest of a run
  with another oracle that reads the same queries and answers them alike.
* `BodyContinues P callPrice f i args out c`: function `i` on `args` ends a round with a value
  whose rest, a call at `callPrice` steps, reaches `out`, at `c` steps from the body's start.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics Common

@[expose] public section

/-! ## Prices are positive -/

theorem apply_nil (o : PrimitiveOperation) : o.apply [] = none := by
  cases o <;> rfl

/-- **Every run of the machine has price at least `1`**, and a list of terms at least its
length. -/
theorem price_pos (P : MachineProgram) :
    (∀ n env t v c, evaluateTerm P n env t = some (v, c) → 1 ≤ c) ∧
    (∀ n env ts vs c, evaluateTerms P n env ts = some (vs, c) →
      ts.length ≤ c ∧ vs.length = ts.length) ∧
    (∀ n f vs v c, evaluateFunctionBody P n f vs = some (v, c) → 1 ≤ c) := by
  have h := evaluateTerm.mutual_induct P
    (fun n env t ↦ ∀ v c, evaluateTerm P n env t = some (v, c) → 1 ≤ c)
    (fun n f vs ↦ ∀ v c, evaluateFunctionBody P n f vs = some (v, c) → 1 ≤ c)
    (fun n env ts ↦ ∀ vs c, evaluateTerms P n env ts = some (vs, c) →
      ts.length ≤ c ∧ vs.length = ts.length)
    (fun _ env i v c h ↦ by
      simp only [evaluateTerm, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, -, -, rfl⟩ := h
      exact le_rfl)
    (fun _ _ _ v c h ↦ by
      simp only [evaluateTerm, Option.some.injEq, Prod.mk.injEq] at h
      omega)
    (fun n env o ts ih v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, w, d, ho, -, rfl⟩ := h
      obtain ⟨h1, h2⟩ := ih _ _ hl
      rcases vs with _ | ⟨x, xs⟩
      · rw [apply_nil] at ho; cases ho
      · simp only [List.length_cons] at h2
        omega)
    (fun n env k ts ih v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, -, rfl⟩ := h
      omega)
    (fun n env i t ih v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨u, c₁, hu, h⟩ := h
      cases u with
      | constructor _ fs =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨_, -, -, rfl⟩ := h
        omega
      | _ => simp at h)
    (fun n env t alts ih iha v c h ↦ by
      rw [evaluateTerm_case] at h
      obtain ⟨⟨u, c₁⟩, hu, h⟩ := Option.bind_eq_some_iff.1 h
      cases u with
      | constructor k fs =>
        simp only at h
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨w, d⟩, hb, h⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at h
        omega
      | _ => simp at h)
    (fun n env t b ih ihb v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨u, c₁, hu, w, d, hb, -, rfl⟩ := h
      omega)
    (fun n env f ts ih ihb v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, w, d, hb, -, rfl⟩ := h
      omega)
    (fun n env f ts ih v c h ↦ by
      rcases hl : evaluateTerms P n env ts with _ | ⟨vs, c₁⟩
      · simp [evaluateTerm, hl] at h
      · simp [evaluateTerm, hl] at h
        obtain ⟨-, rfl⟩ := h
        omega)
    (fun n env t ts ih ihl ihb v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨g, c₁, hg, vs, d, hl, h⟩ := h
      cases g with
      | closure f us =>
        simp only [Option.bind_eq_some_iff, Prod.exists, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨w, e, hb, -, rfl⟩ := h
        omega
      | _ => simp at h)
    (fun _ _ v c h ↦ by simp [evaluateFunctionBody] at h)
    (fun n f vs b hb ih v c h ↦ by
      simp only [evaluateFunctionBody, hb] at h
      exact ih _ _ h)
    (fun n f vs hb v c h ↦ by simp [evaluateFunctionBody, hb] at h)
    (fun _ _ vs c h ↦ by
      simp only [evaluateTerms, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp)
    (fun n env t ts ih ihl vs c h ↦ by
      simp only [evaluateTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, c₁, hv, ws, d, hl, rfl, rfl⟩ := h
      have := ih _ _ hv
      obtain ⟨h1, h2⟩ := ihl _ _ hl
      simp only [List.length_cons]
      omega)
  exact ⟨h.1, h.2.2, h.2.1⟩

theorem runsBody_price_pos {P : MachineProgram} {f : ℕ} {vs : List MachineValue} {v : MachineValue}
    {c : ℕ} (h : RunsBody P f vs v c) : 1 ≤ c := by
  obtain ⟨n, h⟩ := h
  exact (Salted.price_pos P).2.2 _ _ _ _ _ h

/-! ## The rest of a run, without fuel -/

section
variable {Q : Type} [MachineDecoding Q]

/-- **The rest of an oracle program's run** with an oracle, its queries `Q` answered by `answer`, a
query `q` at `price q` steps, from the value a round ends with and the steps so far, to the result
and the steps in all: on a result, the result; on a call, the oracle's answer, the next round on
the continuation's captured values and the answer, and the rest from the value it ends with, the
round's price, one step a captured value and the query's price added. -/
inductive ContinuesWith (P : OracleProgram) (answer : Q → KeccakState) (price : Q → ℕ) :
    MachineValue × ℕ → MachineValue × ℕ → Prop
  | done (result : MachineValue) (steps : ℕ) :
      ContinuesWith P answer price (.constructor 0 [result], steps) (result, steps)
  | call {query : MachineValue} {function : ℕ} {captured : List MachineValue}
      {q : Q} {value : MachineValue} {cost steps : ℕ}
      {out : MachineValue × ℕ} (hq : decodeValue query = some q)
      (hb : RunsBody P function (captured ++ [encodeValue (answer q)]) value cost)
      (h : ContinuesWith P answer price (value, steps + cost + captured.length + price q) out) :
      ContinuesWith P answer price (.constructor 1 [query, .closure function captured], steps) out

theorem ContinuesWith.le {P : OracleProgram} {answer : Q → KeccakState} {price : Q → ℕ}
    {s out : MachineValue × ℕ} (h : ContinuesWith P answer price s out) : s.2 ≤ out.2 := by
  induction h with
  | done => exact le_rfl
  | call _ _ _ ih => simp only at ih ⊢; omega

theorem continuesWith_of_continueRunWith (P : OracleProgram) (answer : Q → KeccakState)
    (price : Q → ℕ) (fuel : ℕ) :
    ∀ (rounds : ℕ) (s out : MachineValue × ℕ),
      P.continueRunWith answer price fuel rounds s = some out → ContinuesWith P answer price s out
  | 0, _, _, h => by simp [OracleProgram.continueRunWith] at h
  | rounds + 1, (value, steps), out, h => by
    unfold OracleProgram.continueRunWith at h
    split at h
    · cases h; exact .done _ _
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨q, hq, ⟨v, p⟩, hb, h⟩ := h
      exact .call hq ⟨_, hb⟩ (continuesWith_of_continueRunWith P answer price fuel rounds _ _ h)
    · cases h

theorem continueRunWith_of_continuesWith {P : OracleProgram} {answer : Q → KeccakState}
    {price : Q → ℕ} {s out : MachineValue × ℕ} (h : ContinuesWith P answer price s out) :
    ∀ fuel rounds, out.2 ≤ fuel → out.2 - s.2 < rounds →
      P.continueRunWith answer price fuel rounds s = some out := by
  induction h with
  | done result steps =>
    intro fuel rounds _ hr
    obtain ⟨r, rfl⟩ : ∃ r, rounds = r + 1 := ⟨rounds - 1, by omega⟩
    simp [OracleProgram.continueRunWith]
  | @call query function captured q value cost steps out hq hb h ih =>
    intro fuel rounds hf hr
    obtain ⟨r, rfl⟩ : ∃ r, rounds = r + 1 := ⟨rounds - 1, by omega⟩
    have hle := h.le
    have hp := runsBody_price_pos hb
    simp only at hle hr
    obtain ⟨n, hn⟩ := hb
    have h1 := (eval_fuel P).2.2 _ _ _ _ _ hn
    have h2 := evalBody_le (show cost + 1 ≤ fuel + 1 by omega) h1
    simp only [OracleProgram.continueRunWith, hq, Option.bind_eq_bind, Option.bind_some, h2]
    exact ih fuel r hf (by simp only; omega)

/-- **An oracle program's run with an oracle, without fuel**: its first round and the rest. -/
theorem continuesWith_of_runWith {P : OracleProgram} {answer : Q → KeccakState}
    {price : Q → ℕ} {time : ℕ} {x : MachineValue} {out : MachineValue × ℕ}
    (h : P.runWith answer price time x = some out) :
    ∃ v₀ p₀, RunsBody P 0 [x] v₀ p₀ ∧ ContinuesWith P answer price (v₀, p₀) out := by
  unfold OracleProgram.runWith runMachineProgram at h
  obtain ⟨⟨v₀, p₀⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨v₀, p₀, ⟨_, h0⟩, continuesWith_of_continueRunWith P answer price time _ _ _ h⟩

theorem runWith_of_continuesWith {P : OracleProgram} {answer : Q → KeccakState}
    {price : Q → ℕ} {x : MachineValue} {v₀ : MachineValue} {p₀ : ℕ} {out : MachineValue × ℕ}
    (h0 : RunsBody P 0 [x] v₀ p₀) (h : ContinuesWith P answer price (v₀, p₀) out) {time : ℕ}
    (ht : out.2 ≤ time) : P.runWith answer price time x = some out := by
  have hle := h.le
  simp only at hle
  obtain ⟨n, hn⟩ := h0
  have h1 := (eval_fuel P).2.2 _ _ _ _ _ hn
  have h2 := evalBody_le (show p₀ + 1 ≤ time + 1 by omega) h1
  unfold OracleProgram.runWith runMachineProgram
  rw [h2]
  exact continueRunWith_of_continuesWith h time (time + 1) ht (by simp only; omega)

/-- **The rest of a run from more steps** reaches the same value, the steps raised alike. -/
theorem ContinuesWith.shift {P : OracleProgram} {answer : Q → KeccakState} {price : Q → ℕ}
    {v o : MachineValue} {s t : ℕ} (h : ContinuesWith P answer price (v, s) (o, t)) (d : ℕ) :
    ContinuesWith P answer price (v, s + d) (o, t + d) := by
  generalize hs : (v, s) = st at h
  generalize ho : (o, t) = ot at h
  induction h generalizing v s with
  | done result steps =>
    cases hs
    cases ho
    exact .done _ _
  | @call query function captured q value cost steps out hq hb h ih =>
    cases hs
    refine .call hq hb ?_
    have := ih (v := value) (s := steps + cost + captured.length + price q) rfl ho
    rwa [show steps + d + cost + captured.length + price q =
      steps + cost + captured.length + price q + d by omega]

/-- **The rest of a run with another oracle**: where every query the first oracle reads off a
value, the second reads its image under `ι`, answered alike at the same price, the rest of the run
with the second oracle reaches the same result at the same steps. -/
theorem ContinuesWith.map {Q' : Type} [MachineDecoding Q'] {P : OracleProgram}
    {answer : Q → KeccakState} {price : Q → ℕ} {answer' : Q' → KeccakState} {price' : Q' → ℕ}
    (ι : Q → Q') (hdec : ∀ (v : MachineValue) q, decodeValue v = some q →
      decodeValue v = some (ι q)) (hans : ∀ q, answer' (ι q) = answer q)
    (hprice : ∀ q, price' (ι q) = price q) {s out : MachineValue × ℕ}
    (h : ContinuesWith P answer price s out) : ContinuesWith P answer' price' s out := by
  induction h with
  | done result steps => exact .done _ _
  | call hq hb _ ih =>
    refine .call (hdec _ _ hq) (by rwa [hans]) ?_
    rwa [hprice]

end

/-- **The rest of an oracle program's run** against `f`, a call at `callPrice` steps: the rest of
its run with the queries forward or backward at a state answered by `f`, each at `callPrice`
steps. -/
abbrev Continues (P : OracleProgram) (callPrice : ℕ) (f : Permutation) :
    MachineValue × ℕ → MachineValue × ℕ → Prop :=
  ContinuesWith (Q := PermutationQuery KeccakState) P (permutationAnswer f) (fun _ ↦ callPrice)

theorem continues_of_continueRun (P : OracleProgram) (c : ℕ) (f : Permutation) (fuel : ℕ)
    (rounds : ℕ) (s out : MachineValue × ℕ) (h : P.continueRun c f fuel rounds s = some out) :
    Continues P c f s out :=
  continuesWith_of_continueRunWith P _ _ fuel rounds s out h

/-- **An oracle program's run, without fuel**: its first round and the rest. -/
theorem continues_of_run {P : OracleProgram} {c : ℕ} {f : Permutation} {time : ℕ}
    {x : MachineValue} {out : MachineValue × ℕ} (h : P.run c f time x = some out) :
    ∃ v₀ p₀, RunsBody P 0 [x] v₀ p₀ ∧ Continues P c f (v₀, p₀) out :=
  continuesWith_of_runWith h

theorem run_of_continues {P : OracleProgram} {c : ℕ} {f : Permutation} {x : MachineValue}
    {v₀ : MachineValue} {p₀ : ℕ} {out : MachineValue × ℕ} (h0 : RunsBody P 0 [x] v₀ p₀)
    (h : Continues P c f (v₀, p₀) out) {time : ℕ} (ht : out.2 ≤ time) :
    P.run c f time x = some out :=
  runWith_of_continuesWith h0 h ht

/-! ## Runs from a function's body -/

/-- **Function `i` on `args` continues to `out` within `c` steps**, a call at `callPrice` steps:
its body ends a round with a value at some price, and the rest of the run from that value reaches
`out` at `c` steps in all. -/
def BodyContinues (P : OracleProgram) (callPrice : ℕ) (f : Permutation) (i : ℕ)
    (args : List MachineValue) (out : MachineValue) (c : ℕ) : Prop :=
  ∃ v p, RunsBody P i args v p ∧ Continues P callPrice f (v, p) (out, c)

/-- **A run from the entry**: function `0` on the input continuing to `out` within `c ≤ time` steps
is the program's run. -/
theorem run_of_bodyContinues {P : OracleProgram} {callPrice : ℕ} {f : Permutation}
    {x out : MachineValue} {c : ℕ} (h : BodyContinues P callPrice f 0 [x] out c) {time : ℕ}
    (ht : c ≤ time) : P.run callPrice f time x = some (out, c) := by
  obtain ⟨v, p, hv, hc⟩ := h
  exact run_of_continues hv hc ht

end
end Recursion.Salted

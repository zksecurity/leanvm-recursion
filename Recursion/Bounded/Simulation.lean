/-
  Recursion.Bounded.Simulation

  The oracle reduction's run forwards the adversary's: the same calls for the permutation, then
  the finish, at most `17` more steps a call.
-/

module

public import Recursion.Bounded.Forward
public import RecursionStatement.Salted.OracleProgram

/-!
# The oracle reduction forwards the adversary's run

* `price_pos`: every run of the machine has price at least `1`.
* `Continues P c f s out`: the rest of an oracle program's run from the value a round ends with
  and the steps so far, a call at `c` steps, without fuel; `continues_of_continueRun` and
  `continueRun_of_continues` relate it to `OracleProgram.continueRun` at a fuel and a number of
  rounds at least the run's steps.
* **`forward_run`**: where the adversary `A` runs on an input against `f` to a result within
  `tA` steps and the finish on that result returns `w` at price `cF`, the oracle reduction runs on
  the input against `f` to `w` within `tR` steps, `(c + 1) · tR ≤ (c + 18) · tA + (c + 1) ·
  (cF + 26)`. The reduction makes the adversary's calls; each costs it `17` steps more than the
  adversary, whose call costs at least `c + 1`; the entry and the finish cost `cF + 26` more.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics Common

@[expose] public section

attribute [local irreducible] instFintypeDigest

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

/-- **The rest of an oracle program's run** against `f`, a call at `callPrice` steps, from the value
a round ends with and the steps so far, to the result and the steps in all: on a result, the result;
on a call, the permutation's answer, the next round on the continuation's captured values and the
answer, and the rest from the value it ends with, the round's price, one step a captured value and
`callPrice` steps for the call added. -/
inductive Continues (P : OracleProgram) (callPrice : ℕ) (f : Permutation) :
    MachineValue × ℕ → MachineValue × ℕ → Prop
  | done (result : MachineValue) (steps : ℕ) :
      Continues P callPrice f (.constructor 0 [result], steps) (result, steps)
  | call {query : MachineValue} {function : ℕ} {captured : List MachineValue}
      {q : PermutationQuery KeccakState} {value : MachineValue} {price steps : ℕ}
      {out : MachineValue × ℕ} (hq : decodeValue query = some q)
      (hb : RunsBody P function (captured ++ [encodeValue (permutationAnswer f q)]) value price)
      (h : Continues P callPrice f (value, steps + price + captured.length + callPrice) out) :
      Continues P callPrice f (.constructor 1 [query, .closure function captured], steps) out

theorem Continues.le {P : OracleProgram} {c : ℕ} {f : Permutation} {s out : MachineValue × ℕ}
    (h : Continues P c f s out) : s.2 ≤ out.2 := by
  induction h with
  | done => exact le_rfl
  | call _ _ _ ih => simp only at ih ⊢; omega

theorem continues_of_continueRun (P : OracleProgram) (c : ℕ) (f : Permutation) (fuel : ℕ) :
    ∀ (rounds : ℕ) (s out : MachineValue × ℕ), P.continueRun c f fuel rounds s = some out →
      Continues P c f s out
  | 0, _, _, h => by simp [OracleProgram.continueRun] at h
  | rounds + 1, (value, steps), out, h => by
    unfold OracleProgram.continueRun at h
    split at h
    · cases h; exact .done _ _
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨q, hq, ⟨v, p⟩, hb, h⟩ := h
      exact .call hq ⟨_, hb⟩ (continues_of_continueRun P c f fuel rounds _ _ h)
    · cases h

theorem continueRun_of_continues {P : OracleProgram} {c : ℕ} {f : Permutation}
    {s out : MachineValue × ℕ} (h : Continues P c f s out) :
    ∀ fuel rounds, out.2 ≤ fuel → out.2 - s.2 < rounds →
      P.continueRun c f fuel rounds s = some out := by
  induction h with
  | done result steps =>
    intro fuel rounds _ hr
    obtain ⟨r, rfl⟩ : ∃ r, rounds = r + 1 := ⟨rounds - 1, by omega⟩
    simp [OracleProgram.continueRun]
  | @call query function captured q value price steps out hq hb h ih =>
    intro fuel rounds hf hr
    obtain ⟨r, rfl⟩ : ∃ r, rounds = r + 1 := ⟨rounds - 1, by omega⟩
    have hle := h.le
    have hp := runsBody_price_pos hb
    simp only at hle hr
    obtain ⟨n, hn⟩ := hb
    have h1 := (eval_fuel P).2.2 _ _ _ _ _ hn
    have h2 := evalBody_le (show price + 1 ≤ fuel + 1 by omega) h1
    simp only [OracleProgram.continueRun, hq, Option.bind_eq_bind, Option.bind_some, h2]
    exact ih fuel r hf (by simp only; omega)

/-- **An oracle program's run, without fuel**: its first round and the rest. -/
theorem continues_of_run {P : OracleProgram} {c : ℕ} {f : Permutation} {time : ℕ}
    {x : MachineValue} {out : MachineValue × ℕ} (h : P.run c f time x = some out) :
    ∃ v₀ p₀, RunsBody P 0 [x] v₀ p₀ ∧ Continues P c f (v₀, p₀) out := by
  unfold OracleProgram.run runMachineProgram at h
  obtain ⟨⟨v₀, p₀⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨v₀, p₀, ⟨_, h0⟩, continues_of_continueRun P c f time _ _ _ h⟩

theorem run_of_continues {P : OracleProgram} {c : ℕ} {f : Permutation} {x : MachineValue}
    {v₀ : MachineValue} {p₀ : ℕ} {out : MachineValue × ℕ} (h0 : RunsBody P 0 [x] v₀ p₀)
    (h : Continues P c f (v₀, p₀) out) {time : ℕ} (ht : out.2 ≤ time) :
    P.run c f time x = some out := by
  have hle := h.le
  simp only at hle
  obtain ⟨n, hn⟩ := h0
  have h1 := (eval_fuel P).2.2 _ _ _ _ _ hn
  have h2 := evalBody_le (show p₀ + 1 ≤ time + 1 by omega) h1
  unfold OracleProgram.run runMachineProgram
  rw [h2]
  exact continueRun_of_continues h time (time + 1) ht (by simp only; omega)

/-! ## Queries are fixed by the shift -/

instance {S : Type} [MachineDecoding S] [DecodeFixed S] : DecodeFixed (PermutationQuery S) :=
  ⟨fun k v q h ↦ by
    unfold decodeValue instMachineDecodingPermutationQuery_recursionStatement at h
    dsimp only at h
    split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨_, hh, -⟩ := Option.map_eq_some_iff.mp h
         rw [shift_constructor]
         simp only [List.map_cons, List.map_nil, DecodeFixed.fixed k hh])⟩

/-! ## The forwarding -/

section Forward

variable (A T : MachineProgram) (depth bound part c : ℕ) (f : Permutation)

local notation "R" => oracleReductionProgram A T depth bound part
local notation "a" => oracleAdversaryIndex T

theorem answer_fixed (k : ℕ) (q : PermutationQuery KeccakState) :
    MachineValue.shift k (encodeValue (permutationAnswer f q)) = encodeValue (permutationAnswer f q) :=
  DecodeFixed.fixed k (decodeValue_encodeValue _)

/-- **A call round of the adversary is a call round of the reduction**: from the adversary's call
value `(query, closure fn us)` at `sA` steps and the reduction's `(query, closure 1 [closure (fn + a)
us', x])` at `sR` steps, `us'` the shifted `us`, where the finish on the adversary's result returns
`w` at price `cF`, the reduction's run returns `w`, at most `17` steps more than the adversary's a
call, the finish and `12`. A call of the adversary costs it at least `c + 1` steps, so the
reduction's steps are at most `(c + 18) / (c + 1)` times the adversary's. -/
theorem forward_continues {x w : MachineValue} {cF : ℕ} :
    ∀ {s out : MachineValue × ℕ}, Continues A c f s out →
      ∀ {query : MachineValue} {fn : ℕ} {us : List MachineValue} {sR : ℕ},
        s.1 = .constructor 1 [query, .closure fn us] →
        RunsBody R 2 [MachineValue.shift a out.1, x] w cF →
        ∃ tR, Continues R c f (.constructor 1 [query,
            .closure 1 [.closure (fn + a) (us.map (MachineValue.shift a)), x]], sR) (w, tR) ∧
          (c + 1) * tR + (c + 18) * s.2 ≤ (c + 18) * out.2 + (c + 1) * sR +
            (c + 1) * (cF + 12) := by
  intro s out h
  induction h with
  | done => intro _ _ _ _ hs; cases hs
  | @call query₀ fn₀ us₀ q value price sA out hq hb h ih =>
    intro query fn us sR hs hfin
    simp only [MachineValue.constructor.injEq, List.cons.injEq, MachineValue.closure.injEq,
      and_true, true_and] at hs
    obtain ⟨h1, h2, h3⟩ := hs
    subst query₀ fn₀ us₀
    have hbR : RunsBody R (fn + a) (us.map (MachineValue.shift a) ++
        [encodeValue (permutationAnswer f q)]) (MachineValue.shift a value) price := by
      have := runsBody_shift (oracle_holdsAdversary A T depth bound part) hb
      rwa [List.map_append, List.map_cons, List.map_nil, answer_fixed] at this
    have hpos := runsBody_price_pos hb
    have hlen : (us.map (MachineValue.shift a)).length = us.length := List.length_map _
    cases h with
    | done result _ =>
      refine ⟨sR + (price + us.length + cF + 10) + 2 + c, ?_, ?_⟩
      · refine .call hq (RunsBody.intro (oracle_resume A T depth bound part) ?_) (.done w _)
        rw [shift_constructor] at hbR
        simp only [List.map_cons, List.map_nil] at hbR
        refine (Runs.case (Runs.applyClosure (Runs.var rfl) (RunsList.cons (Runs.var rfl)
          RunsList.nil) hbR) rfl (Runs.ctor (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl)
            (RunsList.cons (Runs.var rfl) RunsList.nil)) hfin) RunsList.nil))).cost_eq ?_
        simp only [List.length_cons, List.length_nil, hlen]
        omega
      · simp only at hfin ⊢
        nlinarith
    | @call query' fn' us' q' value' price' _ _ hq' hb' h' =>
      have hfix : MachineValue.shift a query' = query' := DecodeFixed.fixed _ hq'
      obtain ⟨tR, hR, hineq⟩ := ih (sR := sR + (price + us.length + 15) + 2 + c) rfl hfin
      refine ⟨tR, .call hq (RunsBody.intro (oracle_resume A T depth bound part) ?_) hR, ?_⟩
      · rw [shift_constructor, List.map_cons, List.map_cons, List.map_nil, hfix,
          shift_closure] at hbR
        refine (Runs.case (Runs.applyClosure (Runs.var rfl) (RunsList.cons (Runs.var rfl)
          RunsList.nil) hbR) rfl (Runs.ctor (RunsList.cons (Runs.var rfl) (RunsList.cons
            (Runs.closure (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
              RunsList.nil))) RunsList.nil)))).cost_eq ?_
        simp only [List.length_cons, List.length_nil, hlen]
        omega
      · simp only at hineq ⊢
        nlinarith

/-- **The oracle reduction forwards the adversary's run**: where the adversary runs on `x` against
`f`, a call at `c` steps, to `out` and the finish on its result returns `w` at price `cF`, the
reduction runs on `x` against `f` to `w` within `tR` steps,
`(c + 1) · tR ≤ (c + 18) · out.2 + (c + 1) · (cF + 26)`, at every time of at least `tR`. -/
theorem forward_run {time : ℕ} {x w : MachineValue} {cF : ℕ} {out : MachineValue × ℕ}
    (hx : MachineValue.shift a x = x) (hA : OracleProgram.run A c f time x = some out)
    (hfin : RunsBody R 2 [MachineValue.shift a out.1, x] w cF) :
    ∃ tR, (c + 1) * tR ≤ (c + 18) * out.2 + (c + 1) * (cF + 26) ∧
      ∀ time', tR ≤ time' → OracleProgram.run R c f time' x = some (w, tR) := by
  obtain ⟨v₀, p₀, h0, hc⟩ := continues_of_run hA
  have hpos := runsBody_price_pos h0
  have h0R : RunsBody R a [x] (MachineValue.shift a v₀) p₀ := by
    have := runsBody_shift (oracle_holdsAdversary A T depth bound part) h0
    rwa [List.map_cons, List.map_nil, hx, Nat.zero_add] at this
  have hcall : Runs R [x] (.call a [.position 0]) (MachineValue.shift a v₀) (p₀ + 2) :=
    (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) h0R).cost_eq (by omega)
  suffices ∃ v p tR, RunsBody R 0 [x] v p ∧ Continues R c f (v, p) (w, tR) ∧
      (c + 1) * tR ≤ (c + 18) * out.2 + (c + 1) * (cF + 26) by
    obtain ⟨v, p, tR, hv, hR, hineq⟩ := this
    exact ⟨tR, hineq, fun time' ht ↦ run_of_continues hv hR ht⟩
  cases hc with
  | done result _ =>
    rw [shift_constructor, List.map_cons, List.map_nil] at hcall
    refine ⟨_, p₀ + cF + 9, _, RunsBody.intro (oracle_entry A T depth bound part)
      ((Runs.case hcall rfl (Runs.ctor (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl)
        (RunsList.cons (Runs.var rfl) RunsList.nil)) hfin) RunsList.nil))).cost_eq ?_), .done w _,
      ?_⟩
    · simp only [List.length_cons, List.length_nil]
      omega
    · simp only
      nlinarith
  | @call query fn us q value price _ _ hq hb h =>
    have hfix : MachineValue.shift a query = query := DecodeFixed.fixed _ hq
    rw [shift_constructor, List.map_cons, List.map_cons, List.map_nil, hfix, shift_closure] at hcall
    obtain ⟨tR, hR, hineq⟩ := forward_continues A T depth bound part c f (Continues.call hq hb h)
      (sR := p₀ + 14) rfl hfin
    refine ⟨_, _, tR, RunsBody.intro (oracle_entry A T depth bound part)
      ((Runs.case hcall rfl (Runs.ctor (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.closure (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)))
          RunsList.nil)))).cost_eq ?_), hR, ?_⟩
    · simp only [List.length_cons, List.length_nil]
    · simp only at hineq
      nlinarith

end Forward

end
end Recursion.Salted

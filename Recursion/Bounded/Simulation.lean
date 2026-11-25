/-
  Recursion.Bounded.Simulation

  The oracle reduction's run forwards the adversary's: the same calls for the permutation, then
  the finish, at most `17` more steps a call.
-/

module

public import Recursion.Bounded.Forward
public import Recursion.Salted.Continues

/-!
# The oracle reduction forwards the adversary's run

* **`forward_run`**: at a call price `c`, where the adversary `A` runs on an input against `f` to a
  result within `tA` steps and the finish on that result continues to `w` within `cF` steps
  (`BodyContinues`), the oracle reduction runs on the input against `f` to `w` within `tR` steps,
  `(c + 1) · tR ≤ (c + 18) · tA + (c + 1) · (cF + 26)`. The reduction makes the adversary's calls;
  each costs it `17` steps more than the adversary, whose call costs at least `c + 1`; the entry and
  the finish cost `cF + 26` more.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics Common

@[expose] public section

attribute [local irreducible] instFintypeDigest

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

variable (A E T : MachineProgram) (depth bound part c : ℕ) (f : Permutation)

local notation "R" => oracleReductionProgram A E T depth bound part
local notation "a" => oracleAdversaryIndex E T

theorem answer_fixed (k : ℕ) (q : PermutationQuery KeccakState) :
    MachineValue.shift k (encodeValue (permutationAnswer f q)) = encodeValue (permutationAnswer f q) :=
  DecodeFixed.fixed k (decodeValue_encodeValue _)

/-- **A call round of the adversary is a call round of the reduction**: from the adversary's call
value `(query, closure fn us)` at `sA` steps and the reduction's `(query, closure 1 [closure (fn + a)
us', x])` at `sR` steps, `us'` the shifted `us`, where the finish on the adversary's result continues
to `w` within `cF` steps, the reduction's run returns `w`, at most `17` steps more than the
adversary's a call, the finish and `12`. A call of the adversary costs it at least `c + 1` steps, so
the reduction's steps are at most `(c + 18) / (c + 1)` times the adversary's. -/
theorem forward_continues {x w : MachineValue} {cF : ℕ} :
    ∀ {s out : MachineValue × ℕ}, Continues A c f s out →
      ∀ {query : MachineValue} {fn : ℕ} {us : List MachineValue} {sR : ℕ},
        s.1 = .constructor 1 [query, .closure fn us] →
        BodyContinues R c f 2 [MachineValue.shift a out.1, x] w cF →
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
      have := runsBody_shift (oracle_holdsAdversary A E T depth bound part) hb
      rwa [List.map_append, List.map_cons, List.map_nil, answer_fixed] at this
    have hpos := runsBody_price_pos hb
    have hlen : (us.map (MachineValue.shift a)).length = us.length := List.length_map _
    cases h with
    | done result _ =>
      obtain ⟨vF, pF, hvF, hcF⟩ := hfin
      have hres : RunsBody R 1 ([.closure (fn + a) (us.map (MachineValue.shift a)), x] ++
          [encodeValue (permutationAnswer f q)]) vF (price + us.length + pF + 8) := by
        rw [shift_constructor] at hbR
        simp only [List.map_cons, List.map_nil] at hbR
        obtain ⟨m, hm⟩ := hvF
        refine RunsBody.intro (oracle_resume A E T depth bound part) ((Runs.case (Runs.applyClosure
          (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil) hbR) rfl (Runs.call
            (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil))
              ⟨m, hm⟩)).cost_eq ?_)
        simp only [List.length_cons, List.length_nil, hlen]
        omega
      refine ⟨cF + (sR + price + us.length + 10 + c), .call hq hres ?_, ?_⟩
      · have := hcF.shift (sR + price + us.length + 10 + c)
        simp only [List.length_cons, List.length_nil]
        rwa [show pF + (sR + price + us.length + 10 + c) =
          sR + (price + us.length + pF + 8) + (0 + 1 + 1) + c by omega] at this
      · simp only
        nlinarith
    | @call query' fn' us' q' value' price' _ _ hq' hb' h' =>
      have hfix : MachineValue.shift a query' = query' := DecodeFixed.fixed _ hq'
      obtain ⟨tR, hR, hineq⟩ := ih (sR := sR + (price + us.length + 15) + 2 + c) rfl hfin
      refine ⟨tR, .call hq (RunsBody.intro (oracle_resume A E T depth bound part) ?_) hR, ?_⟩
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
`f`, a call at `c` steps, to `out` and the finish on its result continues to `w` within `cF` steps,
the reduction runs on `x` against `f` to `w` within `tR` steps,
`(c + 1) · tR ≤ (c + 18) · out.2 + (c + 1) · (cF + 26)`, at every time of at least `tR`. -/
theorem forward_run {time : ℕ} {x w : MachineValue} {cF : ℕ} {out : MachineValue × ℕ}
    (hx : MachineValue.shift a x = x) (hA : OracleProgram.run A c f time x = some out)
    (hfin : BodyContinues R c f 2 [MachineValue.shift a out.1, x] w cF) :
    ∃ tR, (c + 1) * tR ≤ (c + 18) * out.2 + (c + 1) * (cF + 26) ∧
      ∀ time', tR ≤ time' → OracleProgram.run R c f time' x = some (w, tR) := by
  obtain ⟨v₀, p₀, h0, hc⟩ := continues_of_run hA
  have hpos := runsBody_price_pos h0
  have h0R : RunsBody R a [x] (MachineValue.shift a v₀) p₀ := by
    have := runsBody_shift (oracle_holdsAdversary A E T depth bound part) h0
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
    obtain ⟨vF, pF, hvF, hcF⟩ := hfin
    obtain ⟨m, hm⟩ := hvF
    refine ⟨_, p₀ + pF + 7, cF + p₀ + 7, RunsBody.intro (oracle_entry A E T depth bound part)
      ((Runs.case hcall rfl (Runs.call (RunsList.cons (Runs.var rfl)
        (RunsList.cons (Runs.var rfl) RunsList.nil)) ⟨m, hm⟩)).cost_eq ?_), ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil]
      omega
    · have := hcF.shift (p₀ + 7)
      rwa [show pF + (p₀ + 7) = p₀ + pF + 7 by omega, show cF + (p₀ + 7) = cF + p₀ + 7 by omega]
        at this
    · simp only
      nlinarith
  | @call query fn us q value price _ _ hq hb h =>
    have hfix : MachineValue.shift a query = query := DecodeFixed.fixed _ hq
    rw [shift_constructor, List.map_cons, List.map_cons, List.map_nil, hfix, shift_closure] at hcall
    obtain ⟨tR, hR, hineq⟩ := forward_continues A E T depth bound part c f (ContinuesWith.call hq hb h)
      (sR := p₀ + 14) rfl hfin
    refine ⟨_, _, tR, RunsBody.intro (oracle_entry A E T depth bound part)
      ((Runs.case hcall rfl (Runs.ctor (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.closure (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)))
          RunsList.nil)))).cost_eq ?_), hR, ?_⟩
    · simp only [List.length_cons, List.length_nil]
    · simp only at hineq
      nlinarith

end Forward

end
end Recursion.Salted

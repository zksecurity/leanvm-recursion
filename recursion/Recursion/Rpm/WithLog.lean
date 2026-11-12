/-
  Recursion.Rpm.WithLog

  A computation over the verifier's calls that also returns the answers it was given: their
  agreement with the oracle's log, its discipline and its cost.
-/

import Recursion.Rpm.Logged

/-!
# Recording the answers

`withLog X` runs `X` and returns, beside its result, the log of the calls it made with the
answers it got (`toEntry`). The event of an experiment can only read its outputs, so the
experiment reads the verifier's answers this way. With the answers read from an oracle's log, every
recorded answer is the log's (`recorded_lookH`, `recorded_lookF`); `withLog X` makes the calls `X`
makes, so it keeps the duplex discipline and the costs (`duplexVm_withLog`, `cost_withLog`,
`isTotalQueryBound_withLog`).
-/

namespace Recursion.Rpm

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Rpm
open OracleComp OracleSpec

variable {β : Type}

/-- A call and its answer, as an entry of a log. -/
def toEntry : (t : KeccakCalls.Domain) → KeccakCalls.Range t → Entry
  | .inl x, u => .inl (x, u)
  | .inr s, u => .inr (s, u)

/-- Answer a call by the oracle and record it. -/
def logImpl : QueryImpl KeccakCalls (StateT Log (OracleComp KeccakCalls)) := fun t ↦
  StateT.mk fun ℓ ↦ (fun u ↦ (u, ℓ ++ [toEntry t u])) <$> liftM (KeccakCalls.query t)

/-- **The computation with the answers it was given.** -/
def withLog (X : OracleComp KeccakCalls β) : OracleComp KeccakCalls (β × Log) :=
  (simulateQ logImpl X).run []

theorem run_logImpl_query_bind (t : KeccakCalls.Domain)
    (k : KeccakCalls.Range t → OracleComp KeccakCalls β) (ℓ₀ : Log) :
    (simulateQ logImpl (liftM (KeccakCalls.query t) >>= k)).run ℓ₀ =
      liftM (KeccakCalls.query t) >>= fun u ↦ (simulateQ logImpl (k u)).run (ℓ₀ ++ [toEntry t u]) := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, StateT.run_bind, logImpl, StateT.run_mk, bind_map_left]

/-- An entry is answered by the log `ℓ`. -/
def Agrees (ℓ : Log) : Entry → Prop
  | .inl (x, u) => lookH ℓ x = some u
  | .inr (s, u) => lookF ℓ s = some u

theorem recorded_agree (ℓ : Log) (X : OracleComp KeccakCalls β) :
    ∀ (ℓ₀ : Log) {r : β × Log}, simulateQ (lookImpl ℓ) ((simulateQ logImpl X).run ℓ₀) = some r →
      (∀ e ∈ ℓ₀, Agrees ℓ e) → ∀ e ∈ r.2, Agrees ℓ e := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro ℓ₀ r h h₀
    simp only [simulateQ_pure, StateT.run_pure] at h
    cases h
    exact h₀
  | query_bind t k ih =>
    intro ℓ₀ r h h₀
    rw [run_logImpl_query_bind, simulateQ_query_bind] at h
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id] at h
    change (logLookup ℓ t).bind _ = _ at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    refine ih u _ h fun e he ↦ ?_
    rcases List.mem_append.mp he with he | he
    · exact h₀ e he
    · rw [List.mem_singleton] at he
      subst he
      rcases t with x | s
      · exact hu
      · exact hu

/-- **Every recorded hash answer is the log's.** -/
theorem recorded_lookH {ℓ : Log} {X : OracleComp KeccakCalls β} {r : β × Log}
    (h : simulateQ (lookImpl ℓ) (withLog X) = some r) {x : Bytes} {d : Digest}
    (hx : lookH r.2 x = some d) : lookH ℓ x = some d := by
  obtain ⟨i, hi, hei, -⟩ := (lookH_eq_some_iff _ x d).mp hx
  have := recorded_agree ℓ X [] h (by simp) _ (hei ▸ List.getElem_mem hi)
  exact this

/-- **Every recorded permutation answer is the log's.** -/
theorem recorded_lookF {ℓ : Log} {X : OracleComp KeccakCalls β} {r : β × Log}
    (h : simulateQ (lookImpl ℓ) (withLog X) = some r) {s u : KeccakState}
    (hs : lookF r.2 s = some u) : lookF ℓ s = some u := by
  obtain ⟨i, hi, hei, -⟩ := (lookF_eq_some_iff _ s u).mp hs
  have := recorded_agree ℓ X [] h (by simp) _ (hei ▸ List.getElem_mem hi)
  exact this

theorem duplexVm_run_logImpl (X : OracleComp KeccakCalls β) :
    ∀ (ℓ₀ : Log) (h : List KeccakState), DuplexVm X h →
      DuplexVm ((simulateQ logImpl X).run ℓ₀) h := by
  induction X using OracleComp.inductionOn with
  | pure a => intro ℓ₀ h _; trivial
  | query_bind t k ih =>
    intro ℓ₀ h hX
    rw [run_logImpl_query_bind]
    rw [duplexVm_query_bind] at hX ⊢
    rcases t with x | s
    · exact fun u ↦ ih u _ _ (hX u)
    · exact ⟨hX.1, fun y ↦ ih y _ _ (hX.2 y)⟩

theorem duplexVm_withLog {X : OracleComp KeccakCalls β} (hX : DuplexVm X []) :
    DuplexVm (withLog X) [] :=
  duplexVm_run_logImpl X [] [] hX

theorem cost_run_logImpl (w : KeccakCalls.Domain → ℕ) (X : OracleComp KeccakCalls β) :
    ∀ (ℓ₀ : Log) (Q : ℕ), Common.QueryCostAtMost X w Q →
      Common.QueryCostAtMost ((simulateQ logImpl X).run ℓ₀) w Q := by
  induction X using OracleComp.inductionOn with
  | pure a => intro ℓ₀ Q _; trivial
  | query_bind t k ih =>
    intro ℓ₀ Q hX
    rw [run_logImpl_query_bind]
    rw [Common.isWeightBound_query_bind_iff] at hX ⊢
    exact ⟨hX.1, fun u ↦ ih u _ _ (hX.2 u)⟩

theorem cost_withLog (w : KeccakCalls.Domain → ℕ) {X : OracleComp KeccakCalls β} {Q : ℕ}
    (hX : Common.QueryCostAtMost X w Q) : Common.QueryCostAtMost (withLog X) w Q :=
  cost_run_logImpl w X [] Q hX

theorem isTotalQueryBound_run_logImpl (X : OracleComp KeccakCalls β) :
    ∀ (ℓ₀ : Log) (Q : ℕ), IsTotalQueryBound X Q →
      IsTotalQueryBound ((simulateQ logImpl X).run ℓ₀) Q := by
  induction X using OracleComp.inductionOn with
  | pure a => intro ℓ₀ Q _; trivial
  | query_bind t k ih =>
    intro ℓ₀ Q hX
    rw [run_logImpl_query_bind]
    rw [isTotalQueryBound_query_bind_iff] at hX ⊢
    exact ⟨hX.1, fun u ↦ ih u _ _ (hX.2 u)⟩

theorem isTotalQueryBound_withLog {X : OracleComp KeccakCalls β} {Q : ℕ}
    (hX : IsTotalQueryBound X Q) : IsTotalQueryBound (withLog X) Q :=
  isTotalQueryBound_run_logImpl X [] Q hX

end Recursion.Rpm

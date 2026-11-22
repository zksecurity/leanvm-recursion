/-
  Recursion.Bounded.CheckLog

  A check run against a permutation with its calls recorded: the record answers every call of the
  run as the permutation does.
-/

import Recursion.HashReads
import Recursion.Salted.Ideal.Answers
import Recursion.Rpm.WithLog
import RecursionStatement.Salted.Comparison

/-!
# The log of a check against a permutation

Against a function `f` of the Keccak state, Keccak-256 is the sponge over `f` and Keccak-f[1600] is
`f`: in `Id` these are `detImpl f`, and as answers in `Option` (`fullImpl f`) they answer every
call. A computation answered by `f` in any monad is the pure value of its run in `Id`
(`simulateQ_of_pure`).

**`log_agrees`**: the log `withLog X` records against `f` is consistent with `f`, and answers every
call `X` makes under `f`'s answers as `f` does. Its answers are among `f`'s (`extends_log`).
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Rpm
open Recursion Recursion.Salted Recursion.Rpm
open OracleComp OracleSpec

/-! ## The answers of a function of the state -/

/-- **The answers of `f`** to the two calls, in `Id`: Keccak-256 as the sponge over `f`,
Keccak-f[1600] as `f`. -/
def detImpl (f : Permutation) : QueryImpl KeccakCalls Id
  | .inl x => Id.run (keccak256With (fun s ↦ pure (f s)) x)
  | .inr s => f s

/-- **The answers of `f`** in `Option`: every call answered. -/
abbrev fullImpl (f : Permutation) : QueryImpl KeccakCalls Option :=
  answersImpl (spongeAnswers f) (stateAnswers f)

theorem fullImpl_apply (f : Permutation) (t : KeccakCalls.Domain) :
    fullImpl f t = some (detImpl f t) := by
  rcases t with x | s <;> rfl

/-- **A computation whose calls are answered by pure values** is the pure value of its run with
those values. -/
theorem simulateQ_of_pure {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl KeccakCalls m) (g : QueryImpl KeccakCalls Id) (h : ∀ t, impl t = pure (g t))
    {α : Type} (X : OracleComp KeccakCalls α) :
    simulateQ impl X = pure (simulateQ g X : Id α) := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    simp only [simulateQ_pure]
    rfl
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, h, pure_bind, ih]
    rfl

/-- `f`'s answers in `Option` answer every computation. -/
theorem simulateQ_fullImpl (f : Permutation) {α : Type} (X : OracleComp KeccakCalls α) :
    simulateQ (fullImpl f) X = some (simulateQ (detImpl f) X : Id α) :=
  simulateQ_of_pure (fullImpl f) (detImpl f) (fullImpl_apply f) X

/-! ## Logs consistent with `f` -/

/-- **An entry is `f`'s answer** to its call. -/
def EntryOf (f : Permutation) : Entry → Prop
  | .inl (x, d) => d = Id.run (keccak256With (fun s ↦ pure (f s)) x)
  | .inr (s, u) => u = f s

/-- **A log of `f`'s answers.** -/
def ConsistentWith (f : Permutation) (ℓ : Log) : Prop := ∀ e ∈ ℓ, EntryOf f e

theorem lookH_of_consistent {f : Permutation} : ∀ {ℓ : Log}, ConsistentWith f ℓ →
    ∀ {x : Bytes} {d : Digest}, lookH ℓ x = some d → d = Id.run (keccak256With (fun s ↦ pure (f s)) x)
  | [], _, x, _, h => by
    have : lookH ([] : Log) x = none := rfl
    rw [this] at h
    cases h
  | .inl (y, u) :: ℓ, hc, x, d, h => by
    rw [lookH_cons_inl] at h
    split at h
    · subst_vars
      cases h
      exact hc _ List.mem_cons_self
    · exact lookH_of_consistent (fun e he ↦ hc e (List.mem_cons_of_mem _ he)) h
  | .inr p :: ℓ, hc, x, d, h => by
    rw [lookH_cons_inr] at h
    exact lookH_of_consistent (fun e he ↦ hc e (List.mem_cons_of_mem _ he)) h

theorem lookF_of_consistent {f : Permutation} : ∀ {ℓ : Log}, ConsistentWith f ℓ →
    ∀ {s u : KeccakState}, lookF ℓ s = some u → u = f s
  | [], _, s, _, h => by
    have : lookF ([] : Log) s = none := rfl
    rw [this] at h
    cases h
  | .inr (y, v) :: ℓ, hc, s, u, h => by
    rw [lookF_cons_inr] at h
    split at h
    · subst_vars
      cases h
      exact hc _ List.mem_cons_self
    · exact lookF_of_consistent (fun e he ↦ hc e (List.mem_cons_of_mem _ he)) h
  | .inl p :: ℓ, hc, s, u, h => by
    rw [lookF_cons_inl] at h
    exact lookF_of_consistent (fun e he ↦ hc e (List.mem_cons_of_mem _ he)) h

/-- **The answers of a log of `f`'s answers are `f`'s.** -/
theorem extends_log {f : Permutation} {ℓ : Log} (hc : ConsistentWith f ℓ) :
    Extends (lookH ℓ) (spongeAnswers f) ∧ Extends (lookF ℓ) (stateAnswers f) :=
  ⟨fun x d h ↦ by rw [lookH_of_consistent hc h]; rfl,
    fun s u h ↦ by rw [lookF_of_consistent hc h]; rfl⟩

theorem lookH_some_of_mem : ∀ {ℓ : Log} {x : Bytes} {d : Digest}, .inl (x, d) ∈ ℓ →
    ∃ d', lookH ℓ x = some d'
  | [], _, _, h => by simp at h
  | e :: ℓ, x, d, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨d, by simp [lookH_cons_inl]⟩
    · obtain ⟨d', hd'⟩ := lookH_some_of_mem h
      rcases e with ⟨y, u⟩ | p
      · rw [lookH_cons_inl]
        split
        · exact ⟨u, rfl⟩
        · exact ⟨d', hd'⟩
      · exact ⟨d', by rw [lookH_cons_inr]; exact hd'⟩

theorem lookF_some_of_mem : ∀ {ℓ : Log} {s u : KeccakState}, .inr (s, u) ∈ ℓ →
    ∃ u', lookF ℓ s = some u'
  | [], _, _, h => by simp at h
  | e :: ℓ, s, u, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨u, by simp [lookF_cons_inr]⟩
    · obtain ⟨u', hu'⟩ := lookF_some_of_mem h
      rcases e with p | ⟨y, v⟩
      · exact ⟨u', by rw [lookF_cons_inl]; exact hu'⟩
      · rw [lookF_cons_inr]
        split
        · exact ⟨v, rfl⟩
        · exact ⟨u', hu'⟩

/-- A call recorded in a log of `f`'s answers is answered by the log as by `f`. -/
theorem answers_of_mem {f : Permutation} {ℓ : Log} (hc : ConsistentWith f ℓ)
    (t : KeccakCalls.Domain) (ht : toEntry t (detImpl f t) ∈ ℓ) :
    answersImpl (lookH ℓ) (lookF ℓ) t = fullImpl f t := by
  rcases t with x | s
  · obtain ⟨d', hd'⟩ := lookH_some_of_mem ht
    show lookH ℓ x = spongeAnswers f x
    rw [hd', lookH_of_consistent hc hd']
    rfl
  · obtain ⟨u', hu'⟩ := lookF_some_of_mem ht
    show lookF ℓ s = stateAnswers f s
    rw [hu', lookF_of_consistent hc hu']
    rfl

/-! ## The log of a run -/

/-- **The log a run records against `f`**: consistent with `f`, extending the log it starts from,
and recording every call the run makes under `f`'s answers. -/
theorem log_run (f : Permutation) {α : Type} (X : OracleComp KeccakCalls α) :
    ∀ ℓ₀ : Log, ConsistentWith f ℓ₀ →
      let ℓ := (simulateQ (detImpl f) ((simulateQ logImpl X).run ℓ₀) : Id (α × Log)).2
      ConsistentWith f ℓ ∧ ℓ₀ <+: ℓ ∧
        ∀ t ∈ queriesUnder (fullImpl f) X, toEntry t (detImpl f t) ∈ ℓ := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro ℓ₀ h₀
    exact ⟨h₀, List.prefix_refl _, fun t ht ↦ (List.not_mem_nil ht).elim⟩
  | query_bind t k ih =>
    intro ℓ₀ h₀
    rw [run_logImpl_query_bind]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    have h₁ : ConsistentWith f (ℓ₀ ++ [toEntry t (detImpl f t)]) := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact h₀ e he
      · rw [List.mem_singleton] at he
        subst he
        rcases t with x | s <;> rfl
    obtain ⟨hc, hp, hq⟩ := ih (detImpl f t) _ h₁
    refine ⟨hc, (List.prefix_append _ _).trans hp, fun t' ht' ↦ ?_⟩
    have hq' : queriesUnder (fullImpl f) (liftM (KeccakCalls.query t) >>= k) =
        t :: queriesUnder (fullImpl f) (k (detImpl f t)) := by
      show queriesUnder (fullImpl f) (PFunctor.FreeM.liftBind t k) = _
      simp only [queriesUnder, fullImpl_apply]
    rw [hq'] at ht'
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact hp.subset (List.mem_append_right _ (List.mem_singleton_self _))
    · exact hq t' ht'

/-- **The log of `withLog X` against `f`** answers every call `X` makes under `f`'s answers as `f`
does, and its answers are `f`'s. -/
theorem log_agrees (f : Permutation) {α : Type} (X : OracleComp KeccakCalls α) :
    let ℓ := (simulateQ (detImpl f) (withLog X) : Id (α × Log)).2
    ConsistentWith f ℓ ∧
      ∀ t ∈ queriesUnder (fullImpl f) X, answersImpl (lookH ℓ) (lookF ℓ) t = fullImpl f t := by
  obtain ⟨hc, -, hq⟩ := log_run f X [] (by simp [ConsistentWith])
  exact ⟨hc, fun t ht ↦ answers_of_mem hc t (hq t ht)⟩

end Recursion.Bounded

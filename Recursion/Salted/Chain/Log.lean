/-
  Recursion.Salted.Chain.Log

  A computation with its queries recorded (`withTranscript`): forgetting the record, recording
  twice, recording through the simulation of a list of preset edges, and the record against the
  lazily sampled permutation as leanVM's recorded run.
-/

import Recursion.Salted.Chain.Ideal
import Recursion.Salted.Preset.Final

/-!
# The recorded queries

`recordFrom A T₀` runs `A` with its queries to `π` and `π⁻¹` appended to `T₀`
(`transcriptImpl`); `withTranscript A` is it from no query.

* **Forgetting the record** gives `A` back (`fst_recordFrom`), and a record from `T₀ ++ T₁` is the
  record from `T₁` behind `T₀` (`recordFrom_append`).
* **Recording a recorded computation** records the same queries (`record_record`).
* **Recording through the simulation of a list** (`presetAnswers E₀`) records the queries the
  simulation asks: those of the inner record that the list does not answer (`presetKept`,
  `record_presetAnswers`).
* **Against the lazily sampled permutation** the record is the transcript of leanVM's recorded run
  (`lazy_recordFrom`), so the random-permutation experiment of `A` is the lazy run of `A` recorded,
  then the computation after it (`runAdversaryThen_eq_lazy`), and the record's forward queries are
  edges of the final permutation (`fwd_mem_of_lazy_withTranscript`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open Common (PermutationEdges PermutationQuery forwardLookup inverseLookup RandomPermutationOracles
  lazyRandomPermutationOracles queryPermutation)
open OracleComp OracleSpec

/-- **A computation with its queries recorded after `T₀`.** -/
abbrev recordFrom {α : Type} (A : OracleComp RandomPermutationOracles α)
    (T₀ : PermutationTranscript) : OracleComp RandomPermutationOracles (α × PermutationTranscript) :=
  (simulateQ transcriptImpl A).run T₀

theorem withTranscript_eq {α : Type} (A : OracleComp RandomPermutationOracles α) :
    withTranscript A = recordFrom A [] := rfl

theorem recordFrom_bind {α β : Type} (A : OracleComp RandomPermutationOracles α)
    (f : α → OracleComp RandomPermutationOracles β) (T₀ : PermutationTranscript) :
    recordFrom (A >>= f) T₀ = recordFrom A T₀ >>= fun p ↦ recordFrom (f p.1) p.2 := by
  simp only [recordFrom, simulateQ_bind, StateT.run_bind]

theorem recordFrom_pure {α : Type} (a : α) (T₀ : PermutationTranscript) :
    recordFrom (pure a) T₀ = pure (a, T₀) := by
  simp only [recordFrom, simulateQ_pure, StateT.run_pure]

/-- **Forgetting the record gives the computation.** -/
theorem fst_recordFrom {α : Type} (A : OracleComp RandomPermutationOracles α)
    (T₀ : PermutationTranscript) : Prod.fst <$> recordFrom A T₀ = A := by
  induction A using OracleComp.inductionOn generalizing T₀ with
  | pure a => simp [recordFrom]
  | query_bind t k ih =>
    rcases t with n | q
    · simp [recordFrom, transcriptImpl, ih]
    · simp [recordFrom, transcriptImpl, ih]

theorem recordFrom_append {α : Type} (A : OracleComp RandomPermutationOracles α)
    (T₀ T₁ : PermutationTranscript) :
    recordFrom A (T₀ ++ T₁) = (fun p ↦ (p.1, T₀ ++ p.2)) <$> recordFrom A T₁ := by
  induction A using OracleComp.inductionOn generalizing T₁ with
  | pure a => simp [recordFrom]
  | query_bind t k ih =>
    rcases t with n | q
    · simp [recordFrom, transcriptImpl, ih]
    · simp [recordFrom, transcriptImpl, List.append_assoc, ih]

theorem recordFrom_eq_append {α : Type} (A : OracleComp RandomPermutationOracles α)
    (T₀ : PermutationTranscript) :
    recordFrom A T₀ = (fun p ↦ (p.1, T₀ ++ p.2)) <$> withTranscript A := by
  have h := recordFrom_append A T₀ []
  rwa [List.append_nil] at h

theorem withTranscript_bind {α β : Type} (A : OracleComp RandomPermutationOracles α)
    (f : α → OracleComp RandomPermutationOracles β) :
    withTranscript (A >>= f) = withTranscript A >>= fun p ↦ recordFrom (f p.1) p.2 :=
  recordFrom_bind A f []

/-- A continuation that reads only the output of a recorded computation reads the computation. -/
theorem withTranscript_bind_fst {α β : Type} (A : OracleComp RandomPermutationOracles α)
    (K : α → OracleComp RandomPermutationOracles β) :
    (withTranscript A >>= fun p ↦ K p.1) = A >>= K := by
  conv_rhs => rw [← fst_recordFrom A []]
  rw [bind_map_left]
  rfl

/-- **Recording a recorded computation records the same queries.** -/
theorem record_record {α : Type} (A : OracleComp RandomPermutationOracles α)
    (T₀ : PermutationTranscript) :
    recordFrom (recordFrom A T₀) T₀ = (fun z ↦ (z, z.2)) <$> recordFrom A T₀ := by
  induction A using OracleComp.inductionOn generalizing T₀ with
  | pure a => simp [recordFrom]
  | query_bind t k ih =>
    rcases t with n | q
    · simp [recordFrom, transcriptImpl, ih]
    · simp [recordFrom, transcriptImpl, ih]

theorem withTranscript_withTranscript {α : Type} (A : OracleComp RandomPermutationOracles α) :
    withTranscript (withTranscript A) = (fun z ↦ (z, z.2)) <$> withTranscript A :=
  record_record A []

/-- **A query the simulation of the list asks**: a forward query at no input of the list, an
inverse query at no output of it. -/
def presetKept (E₀ : PermutationEdges KeccakState) :
    PermutationQuery KeccakState × KeccakState → Bool
  | (.forward x, _) => (forwardLookup E₀ x).isNone
  | (.inverse y, _) => (inverseLookup E₀ y).isNone

/-- **Recording through the simulation of the list** records the inner record's queries that the
list does not answer. -/
theorem record_presetAnswers (E₀ : PermutationEdges KeccakState) {α : Type}
    (A : OracleComp RandomPermutationOracles α) (T₀ : PermutationTranscript) :
    recordFrom (simulateQ (presetAnswers E₀) (recordFrom A T₀)) (T₀.filter (presetKept E₀)) =
      (fun z ↦ (z, z.2.filter (presetKept E₀))) <$>
        simulateQ (presetAnswers E₀) (recordFrom A T₀) := by
  induction A using OracleComp.inductionOn generalizing T₀ with
  | pure a => simp [recordFrom]
  | query_bind t k ih =>
    rcases t with n | q
    · simp [recordFrom, transcriptImpl, presetAnswers, ih]
    · cases q with
      | forward x =>
        rcases hx : forwardLookup E₀ x with _ | y
        · simp [recordFrom, transcriptImpl, presetAnswers, hx, ← ih, presetKept,
            List.filter_append]
        · simp [recordFrom, transcriptImpl, presetAnswers, hx, ← ih, presetKept,
            List.filter_append]
      | inverse y =>
        rcases hy : inverseLookup E₀ y with _ | x
        · simp [recordFrom, transcriptImpl, presetAnswers, hy, ← ih, presetKept,
            List.filter_append]
        · simp [recordFrom, transcriptImpl, presetAnswers, hy, ← ih, presetKept,
            List.filter_append]

/-- **Recording through the simulation of the list**, from no query. -/
theorem withTranscript_presetAnswers (E₀ : PermutationEdges KeccakState) {α : Type}
    (A : OracleComp RandomPermutationOracles α) :
    withTranscript (simulateQ (presetAnswers E₀) (withTranscript A)) =
      (fun z ↦ (z, z.2.filter (presetKept E₀))) <$>
        simulateQ (presetAnswers E₀) (withTranscript A) :=
  record_presetAnswers E₀ A []

/-- A continuation that reads only the output of a recorded computation, through the simulation of
the list, reads the computation through it. -/
theorem presetAnswers_withTranscript_bind_fst (E₀ : PermutationEdges KeccakState) {α β : Type}
    (A : OracleComp RandomPermutationOracles α) (K : α → OracleComp RandomPermutationOracles β) :
    (simulateQ (presetAnswers E₀) (withTranscript A) >>= fun p ↦ K p.1) =
      simulateQ (presetAnswers E₀) A >>= K := by
  conv_rhs => rw [← fst_recordFrom A [], simulateQ_map]
  rw [bind_map_left]
  rfl

/-- **Against the lazily sampled permutation the record is leanVM's recorded run's transcript.** -/
theorem lazy_recordFrom {α : Type} (A : OracleComp RandomPermutationOracles α)
    (T₀ : PermutationTranscript) (L : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles (recordFrom A T₀)).run L =
      (fun z ↦ ((z.1, z.2.2), z.2.1)) <$>
        (simulateQ loggedRandomPermutationOracles A).run (L, T₀) := by
  induction A using OracleComp.inductionOn generalizing T₀ L with
  | pure a => simp [recordFrom]
  | query_bind t k ih =>
    rcases t with n | q
    · simp [recordFrom, transcriptImpl, loggedRandomPermutationOracles,
        lazyRandomPermutationOracles, ih]
    · simp [recordFrom, transcriptImpl, loggedRandomPermutationOracles,
        lazyRandomPermutationOracles, ih]

/-- **The random-permutation experiment is the lazy run of the recorded adversary**, then the
computation after it over `π`. -/
theorem runAdversaryThen_eq_lazy {α β : Type} (A : OracleComp RandomPermutationOracles α)
    (V : α → OracleComp KeccakCalls β) :
    Rpm.runAdversaryThen A V =
      (simulateQ lazyRandomPermutationOracles (withTranscript A >>= fun z ↦
        (fun v ↦ ((z.1, v), z.2)) <$> simulateQ keccakCallsOverQueryPermutation (V z.1))).run' [] := by
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, withTranscript_eq, lazy_recordFrom,
    bind_map_left, map_bind]
  unfold Rpm.runAdversaryThen
  refine bind_congr fun z ↦ ?_
  rcases z with ⟨a, perms, T⟩
  simp only [simulateQ_map, StateT.run_map, simulateQ_lazy_keccakCallsOverQueryPermutation,
    StateT.run'_eq, Functor.map_map, bind_pure_comp]

/-- **The record's forward queries are edges of the lazily sampled permutation**, which stays a
partial bijection. -/
theorem fwd_mem_of_lazy_withTranscript {α : Type} (A : OracleComp RandomPermutationOracles α)
    {z : (α × PermutationTranscript) × PermutationEdges KeccakState}
    (hz : z ∈ support ((simulateQ lazyRandomPermutationOracles (withTranscript A)).run [])) :
    Common.IsPartialPerm z.2 ∧ ∀ x y, (.forward x, y) ∈ z.1.2 → (x, y) ∈ z.2 := by
  rw [withTranscript_eq, lazy_recordFrom, support_map] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨hpp, -, hfw, -⟩ := simulateQ_run_preservesInv _ _ preservesInv_agree A _ agreeInv_nil u hu
  exact ⟨hpp, hfw⟩

/-- **The record of the lazy run forgets to the lazy run.** -/
theorem lazy_withTranscript_map {α : Type} (A : OracleComp RandomPermutationOracles α)
    (L : PermutationEdges KeccakState) :
    (fun z ↦ (z.1.1, z.2)) <$> (simulateQ lazyRandomPermutationOracles (withTranscript A)).run L =
      (simulateQ lazyRandomPermutationOracles A).run L := by
  conv_rhs => rw [← fst_recordFrom A []]
  rw [simulateQ_map, StateT.run_map, withTranscript_eq]

end Recursion.Salted

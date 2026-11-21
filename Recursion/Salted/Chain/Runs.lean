/-
  Recursion.Salted.Chain.Runs

  The runs of the preset experiment with the adversary's queries recorded: the run from preset
  edges, the simulation of the list with the adversary's view and the simulation's own queries
  recorded, and the domination of the first by the second up to meeting the list.
-/

import Recursion.Salted.Chain.Transfer

/-!
# The recorded runs from preset edges

For a salt, with the seed's hash `seedHash` and the check over `π` `checkOver`:

* **the preset program** (`presetProg`): the adversary on the salt and its seed, recorded, then the
  check; its lazy run from `E₀` is the preset experiment with the adversary's queries
  (`presetLoggedExperiment_eq`);
* **the simulation's program** (`simProg`): the seed's hash recorded, the second stage recorded and
  run through the simulation of the list (`presetAnswers E₀`), then the check; it records the
  adversary's view, the seed's queries and the second stage's as the list answers them. From no
  edge it dominates the preset program from `E₀` up to meeting the list
  (`runDominated_simProg`, from `RunDominated` of `Recursion/Salted/Preset/Domination.lean`);
* **the simulation recorded** (`simAdversary`, `richProg`): the same with the queries the simulation
  asks of `π` recorded too. Its record is the seed's queries and the second stage's that the list
  does not answer (`withTranscript_simAdversary`), it forgets to the simulation's program
  (`simProg_eq_map`) and to the program without records (`goodProg`, `richProg_map_good`), and its
  run from no edge is the random-permutation experiment of `simAdversary`
  (`runAdversaryThen_simAdversary`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open Common (PermutationEdges PermutationQuery forwardLookup inverseLookup RandomPermutationOracles
  lazyRandomPermutationOracles queryPermutation)
open OracleComp OracleSpec
open scoped ENNReal

section Programs

variable (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
  (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (w : ℕ)
  (chk : Salt → Records → OracleComp KeccakCalls Unit)

/-- The seed's hash of a salt over `π`. -/
def seedHash (salt : Salt) : OracleComp RandomPermutationOracles Digest :=
  keccak256With queryPermutation (digestBytes salt ++ ivInput G.program)

/-- The check within `w` evaluations of records, over `π`. -/
def checkOver (salt : Salt) (r : Records) : OracleComp RandomPermutationOracles (Unit × Log) :=
  simulateQ keccakCallsOverQueryPermutation (checkWithin G w (chk salt) r)

/-- **The preset program**: the adversary on the salt and its seed, recorded, then the check. -/
def presetProg (salt : Salt) :
    OracleComp RandomPermutationOracles ((Records × Unit × Log) × PermutationTranscript) :=
  withTranscript (seededAdversary G B salt) >>= fun z ↦
    (fun v ↦ ((z.1, v), z.2)) <$> checkOver G w chk salt z.1

/-- **The simulation's program**: the seed's hash recorded, the second stage recorded through the
simulation of the list, then the check. -/
def simProg (salt : Salt) :
    OracleComp RandomPermutationOracles ((Records × Unit × Log) × PermutationTranscript) :=
  withTranscript (seedHash G salt) >>= fun s ↦
    simulateQ (presetAnswers E₀) (withTranscript (B (salt, s.1))) >>= fun b ↦
      (fun v ↦ ((b.1, v), s.2 ++ b.2)) <$> checkOver G w chk salt b.1

/-- **The simulation with the views**: the records, the seed's queries, the second stage's view,
and the seed. -/
def simAdversary (salt : Salt) :
    OracleComp RandomPermutationOracles
      (Records × PermutationTranscript × PermutationTranscript × Digest) :=
  withTranscript (seedHash G salt) >>= fun s ↦
    simulateQ (presetAnswers E₀) (withTranscript (B (salt, s.1))) >>= fun b ↦
      pure (b.1, s.2, b.2, s.1)

/-- **The simulation recorded**: the simulation with the views and its own queries recorded, then
the check. -/
def richProg (salt : Salt) :
    OracleComp RandomPermutationOracles
      (((Records × PermutationTranscript × PermutationTranscript × Digest) × Unit × Log) ×
        PermutationTranscript) :=
  withTranscript (simAdversary G E₀ B salt) >>= fun z ↦
    (fun v ↦ ((z.1, v), z.2)) <$> checkOver G w chk salt z.1.1

/-- **The simulation without records**, with the seed. -/
def goodProg (salt : Salt) : OracleComp RandomPermutationOracles (Digest × Records × Unit × Log) :=
  seedHash G salt >>= fun σ ↦ simulateQ (presetAnswers E₀) (B (salt, σ)) >>= fun r ↦
    (fun v ↦ (σ, r, v)) <$> checkOver G w chk salt r

end Programs

variable {G : SaltedGuest} {E₀ : PermutationEdges KeccakState}
  {B : Salt × Digest → OracleComp RandomPermutationOracles Records} {w : ℕ}
  {chk : Salt → Records → OracleComp KeccakCalls Unit}

/-! ## The preset program -/

theorem presetLoggedExperiment_eq (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (w : ℕ)
    (chk : Salt → Records → OracleComp KeccakCalls Unit) :
    presetLoggedExperiment G E₀ B w chk = (do
      let salt ← $ᵗ Salt
      let z ← (simulateQ lazyRandomPermutationOracles (presetProg G B w chk salt)).run E₀
      pure (salt, z.1)) := by
  unfold presetLoggedExperiment presetProg checkOver
  refine bind_congr fun salt ↦ ?_
  simp only [simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
    simulateQ_lazy_keccakCallsOverQueryPermutation, StateT.run'_eq, map_bind, Functor.map_map,
    bind_pure_comp]

/-- The preset program, the seed's hash and the second stage recorded one after the other. -/
theorem presetProg_eq (salt : Salt) :
    presetProg G B w chk salt =
      withTranscript (seedHash G salt) >>= fun s ↦ withTranscript (B (salt, s.1)) >>= fun b ↦
        (fun v ↦ ((b.1, v), s.2 ++ b.2)) <$> checkOver G w chk salt b.1 := by
  unfold presetProg seededAdversary
  rw [withTranscript_eq, recordFrom_bind, bind_assoc]
  refine bind_congr fun s ↦ ?_
  rw [recordFrom_eq_append, bind_map_left]

/-! ## The domination -/

/-- **The preset program from `E₀` is dominated by the simulation's program from no edge**, up to
meeting the list. -/
theorem runDominated_simProg (salt : Salt) :
    RunDominated (simulateQ lazyRandomPermutationOracles (simProg G E₀ B w chk salt))
      (simulateQ lazyRandomPermutationOracles (presetProg G B w chk salt)) (· ++ E₀) (Meets E₀) := by
  rw [presetProg_eq]
  unfold simProg
  simp only [simulateQ_bind]
  refine RunDominated.bind
    (runDominated_simulateQ (dominatedUntilBad_lazy E₀) (preservesInv_meets_lazy E₀) _)
    (fun s ↦ ?_) (fun _ ↦ ?_)
  · rw [← QueryImpl.simulateQ_compose]
    exact RunDominated.bind
      (runDominated_simulateQ (dominatedUntilBad_preset E₀) (preservesInv_meets_preset E₀) _)
      (fun _ ↦ runDominated_simulateQ (dominatedUntilBad_lazy E₀) (preservesInv_meets_lazy E₀) _)
      (fun _ ↦ simulateQ_run_preservesInv _ _ (preservesInv_meets_lazy E₀) _)
  · rw [← simulateQ_bind]
    exact simulateQ_run_preservesInv _ _ (preservesInv_meets_lazy E₀) _

/-- **The run without preset edges of the simulation's program**: a uniform salt, then the
simulation's program against the lazy permutation from no edge. -/
noncomputable def simLoggedRun (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (w : ℕ)
    (chk : Salt → Records → OracleComp KeccakCalls Unit) :
    ProbComp (Salt × ((Records × Unit × Log) × PermutationTranscript) ×
      PermutationEdges KeccakState) := do
  let salt ← $ᵗ Salt
  let z ← (simulateQ lazyRandomPermutationOracles (simProg G E₀ B w chk salt)).run []
  pure (salt, z)

/-- **Every event of the preset experiment with records** is at most the same event, or the final
edges meeting the list, in the run of the simulation's program. -/
theorem presetLoggedExperiment_le (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (w : ℕ)
    (chk : Salt → Records → OracleComp KeccakCalls Unit)
    (ev : Salt → (Records × Unit × Log) × PermutationTranscript → Prop) :
    Pr{let z ← presetLoggedExperiment G E₀ B w chk}[ev z.1 z.2] ≤
      Pr{let z ← simLoggedRun G E₀ B w chk}[ev z.1 z.2.1 ∨ Meets E₀ z.2.2] := by
  rw [presetLoggedExperiment_eq]
  unfold simLoggedRun
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun salt ↦ ?_
  have e : ∀ {γ δ : Type} (mx : ProbComp γ) (g : γ → δ) (p : δ → Prop),
      Pr{let z ← mx >>= fun z ↦ pure (g z)}[p z] = Pr{let z ← mx}[p (g z)] := fun mx g p ↦ by
    rw [bind_pure_comp, prEvent_map]
  rw [e, e]
  have h := (runDominated_simProg (G := G) (E₀ := E₀) (B := B) (w := w) (chk := chk)
    salt).prEvent_le_or_bad [] fun z ↦ ev salt z.1
  rw [List.nil_append] at h
  exact h

/-! ## The simulation recorded -/

/-- **The simulation's record**: the seed's queries and the second stage's that the list does not
answer. -/
theorem withTranscript_simAdversary (salt : Salt) :
    withTranscript (simAdversary G E₀ B salt) =
      (fun a ↦ (a, a.2.1 ++ a.2.2.1.filter (presetKept E₀))) <$> simAdversary G E₀ B salt := by
  unfold simAdversary
  rw [withTranscript_bind, withTranscript_withTranscript, bind_map_left, map_bind]
  refine bind_congr fun s ↦ ?_
  rw [recordFrom_bind, recordFrom_eq_append, withTranscript_presetAnswers, Functor.map_map,
    bind_map_left, map_bind]
  refine bind_congr fun b ↦ ?_
  simp only [recordFrom_pure, map_pure]

/-- **The simulation recorded forgets to the simulation's program.** -/
theorem simProg_eq_map (salt : Salt) :
    simProg G E₀ B w chk salt =
      (fun y ↦ ((y.1.1.1, y.1.2), y.1.1.2.1 ++ y.1.1.2.2.1)) <$> richProg G E₀ B w chk salt := by
  symm
  calc (fun y ↦ ((y.1.1.1, y.1.2), y.1.1.2.1 ++ y.1.1.2.2.1)) <$> richProg G E₀ B w chk salt
      = withTranscript (simAdversary G E₀ B salt) >>= fun z ↦
          (fun a ↦ (fun v ↦ ((a.1, v), a.2.1 ++ a.2.2.1)) <$> checkOver G w chk salt a.1) z.1 := by
        unfold richProg
        rw [map_bind]
        simp only [Functor.map_map]
    _ = simAdversary G E₀ B salt >>= fun a ↦
          (fun v ↦ ((a.1, v), a.2.1 ++ a.2.2.1)) <$> checkOver G w chk salt a.1 :=
        withTranscript_bind_fst (simAdversary G E₀ B salt) fun a ↦
          (fun v ↦ ((a.1, v), a.2.1 ++ a.2.2.1)) <$> checkOver G w chk salt a.1
    _ = simProg G E₀ B w chk salt := by
        unfold simAdversary simProg
        simp only [bind_assoc, pure_bind]

/-- **The simulation recorded forgets to the simulation without records.** -/
theorem richProg_map_good (salt : Salt) :
    (fun y ↦ (y.1.1.2.2.2, y.1.1.1, y.1.2)) <$> richProg G E₀ B w chk salt =
      goodProg G E₀ B w chk salt := by
  calc (fun y ↦ (y.1.1.2.2.2, y.1.1.1, y.1.2)) <$> richProg G E₀ B w chk salt
      = withTranscript (simAdversary G E₀ B salt) >>= fun z ↦
          (fun a ↦ (fun v ↦ (a.2.2.2, a.1, v)) <$> checkOver G w chk salt a.1) z.1 := by
        unfold richProg
        rw [map_bind]
        simp only [Functor.map_map]
    _ = simAdversary G E₀ B salt >>= fun a ↦
          (fun v ↦ (a.2.2.2, a.1, v)) <$> checkOver G w chk salt a.1 :=
        withTranscript_bind_fst (simAdversary G E₀ B salt) fun a ↦
          (fun v ↦ (a.2.2.2, a.1, v)) <$> checkOver G w chk salt a.1
    _ = withTranscript (seedHash G salt) >>= fun s ↦
          (fun σ ↦ simulateQ (presetAnswers E₀) (withTranscript (B (salt, σ))) >>= fun b ↦
            (fun r ↦ (fun v ↦ (σ, r, v)) <$> checkOver G w chk salt r) b.1) s.1 := by
        unfold simAdversary
        simp only [bind_assoc, pure_bind]
    _ = seedHash G salt >>= fun σ ↦
          simulateQ (presetAnswers E₀) (withTranscript (B (salt, σ))) >>= fun b ↦
            (fun r ↦ (fun v ↦ (σ, r, v)) <$> checkOver G w chk salt r) b.1 :=
        withTranscript_bind_fst (seedHash G salt) fun σ ↦
          simulateQ (presetAnswers E₀) (withTranscript (B (salt, σ))) >>= fun b ↦
            (fun r ↦ (fun v ↦ (σ, r, v)) <$> checkOver G w chk salt r) b.1
    _ = goodProg G E₀ B w chk salt := by
        unfold goodProg
        refine bind_congr fun σ ↦ ?_
        exact presetAnswers_withTranscript_bind_fst E₀ (B (salt, σ))
          fun r ↦ (fun v ↦ (σ, r, v)) <$> checkOver G w chk salt r

/-- **The run of the simulation recorded is the random-permutation experiment of the simulation
with the views.** -/
theorem runAdversaryThen_simAdversary (salt : Salt) :
    Rpm.runAdversaryThen (simAdversary G E₀ B salt) (fun a ↦ checkWithin G w (chk salt) a.1) =
      (simulateQ lazyRandomPermutationOracles (richProg G E₀ B w chk salt)).run' [] :=
  runAdversaryThen_eq_lazy _ _

end Recursion.Salted

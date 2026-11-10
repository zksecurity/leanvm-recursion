/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Transfer
public import LeanVmSecurity.Compose.WhirWeights
public import LeanVmSecurity.Compose.Coordinates

/-! The projected WHIR verifier closes on the production sum of suffix-local glued weights. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Compose
open Interaction Interaction.Oracle Interaction.Oracle.Security

/-- Compressed Boolean sumcheck reconstruction satisfies every local sum check. -/
theorem readRounds_checks (rest : Protocol) (rounds : ℕ) (current : E)
    (path : (Whir.scalarRounds E rounds rest).tree.ExecutionPath) :
    (Whir.readRounds rest rounds current path).2.2.1 = true := by
  induction rounds generalizing current with
  | zero => rfl
  | succ rounds ih =>
      change (Sumcheck.compressedOps 1).accept current path.1 &&
        (Whir.readRounds rest rounds _ path.2.2).2.2.1 = true
      rw [ih]
      rfl

/-- The initial batch challenge at the head of a WHIR level. -/
def whirLambda : {n : ℕ} → (schedule : Whir.Schedule K n) →
    (Whir.opening E schedule).tree.ExecutionPath → E
  | _, .last _ _ _ _, path => path.1
  | _, .more _ _ _ _, path => path.1

/-- The three operands of the ideal terminal equation: accumulated weight, plaintext MLE and running target. -/
def whirTerminal : {n : ℕ} → (schedule : Whir.Schedule K n) →
    Whir.oracleMessage E schedule → List (Whir.Claim E n) →
    (Whir.opening E schedule).tree.ExecutionPath → E × E × E
  | _, .last lanes tail enc queries, word, claims, path =>
      let round := Whir.readRounds (Whir.transition E (.last lanes tail enc queries)) lanes
        (Whir.batch claims path.1).value path.2
      let after := round.2.2.2
      let residual : Whir.Claim E tail := ⟨Whir.restrict (Whir.batch claims path.1).weight round.2.1, round.1⟩
      let final := Whir.batch (residual :: queryClaims enc after.2.1 (fun column => (Whir.foldMaskedWord word round.2.1 column).getD 0)) after.2.2.1
      let closing := Whir.readRounds .done tail final.value after.2.2.2
      (Whir.mle final.weight closing.2.1, Whir.mle after.1 closing.2.1, closing.1)
  | _, .more lanes enc queries rest, word, claims, path =>
      let round := Whir.readRounds (Whir.transition E (.more lanes enc queries rest)) lanes
        (Whir.batch claims path.1).value path.2
      let after := round.2.2.2
      let residual := ⟨Whir.restrict (Whir.batch claims path.1).weight round.2.1, round.1⟩
      whirTerminal rest after.1
        (Whir.nextClaims enc (algebraMap K E) residual after.2.1 after.2.2.1 after.2.2.2.1
          (fun column => (Whir.foldMaskedWord word round.2.1 column).getD 0)) after.2.2.2.2

/-- Every queried column is known in its level's extracted mask. -/
def whirQueriesKnown : {n : ℕ} → (schedule : Whir.Schedule K n) →
    Whir.oracleMessage E schedule → List (Whir.Claim E n) →
    (Whir.opening E schedule).tree.ExecutionPath → Bool
  | _, .last lanes tail enc queries, word, claims, path =>
      let round := Whir.readRounds (Whir.transition E (.last lanes tail enc queries)) lanes
        (Whir.batch claims path.1).value path.2
      Whir.queriesKnown word round.2.2.2.2.1
  | _, .more lanes enc queries rest, word, claims, path =>
      let round := Whir.readRounds (Whir.transition E (.more lanes enc queries rest)) lanes
        (Whir.batch claims path.1).value path.2
      let after := round.2.2.2
      let residual := ⟨Whir.restrict (Whir.batch claims path.1).weight round.2.1, round.1⟩
      Whir.queriesKnown word after.2.2.2.1 && whirQueriesKnown rest after.1
        (Whir.nextClaims enc (algebraMap K E) residual after.2.1 after.2.2.1 after.2.2.2.1
          (fun column => (Whir.foldMaskedWord word round.2.1 column).getD 0)) after.2.2.2.2

/-- The ideal acceptance predicate is exactly the terminal multiplication equation. -/
theorem whir_accepts_terminal {n : ℕ} (schedule : Whir.Schedule K n)
    (word : Whir.oracleMessage E schedule) (claims : List (Whir.Claim E n))
    (path : (Whir.opening E schedule).tree.ExecutionPath) :
    Whir.accepts (algebraMap K E) schedule word claims path =
      (whirQueriesKnown schedule word claims path &&
      decide ((whirTerminal schedule word claims path).1 *
        (whirTerminal schedule word claims path).2.1 = (whirTerminal schedule word claims path).2.2)) := by
  induction schedule with
  | last lanes tail enc queries =>
      rw [Whir.accepts]
      simp only [whirTerminal, whirQueriesKnown, readRounds_checks, Bool.true_and, Bool.and_true, queryClaims]
  | more lanes enc queries rest ih =>
      rw [Whir.accepts]
      simpa only [whirTerminal, whirQueriesKnown, readRounds_checks, Bool.true_and, Bool.and_assoc] using
        congrArg (fun result => Whir.queriesKnown word _ && result) (ih _ _ _)

/-- The actual parsed folds and boundary introductions, retaining every older weight at coefficient one. -/
def whirWeightEvolution : {n : ℕ} → (schedule : Whir.Schedule K n) →
    Whir.oracleMessage E schedule → List (Whir.Claim E n) →
    (Whir.opening E schedule).tree.ExecutionPath → WeightEvolution n
  | _, .last lanes tail enc queries, word, claims, path =>
      let round := Whir.readRounds (Whir.transition E (.last lanes tail enc queries)) lanes
        (Whir.batch claims path.1).value path.2
      let after := round.2.2.2
      let residual : Whir.Claim E tail := ⟨Whir.restrict (Whir.batch claims path.1).weight round.2.1, round.1⟩
      let final := Whir.batch (residual :: queryClaims enc after.2.1 (fun column => (Whir.foldMaskedWord word round.2.1 column).getD 0)) after.2.2.1
      let closing := Whir.readRounds .done tail final.value after.2.2.2
      let lam : E := after.2.2.1
      .glue (folds := lanes) (tail := tail) round.2.1 (fun u => lam *
        (Whir.batch (queryClaims enc after.2.1 (fun column => (Whir.foldMaskedWord word round.2.1 column).getD 0)) after.2.2.1).weight u)
        (.close closing.2.1)
  | _, .more lanes enc queries rest, word, claims, path =>
      let round := Whir.readRounds (Whir.transition E (.more lanes enc queries rest)) lanes
        (Whir.batch claims path.1).value path.2
      let after := round.2.2.2
      let residual := ⟨Whir.restrict (Whir.batch claims path.1).weight round.2.1, round.1⟩
      .glue round.2.1 (boundaryWeight enc after.2.1 after.2.2.2.1 (whirLambda rest after.2.2.2.2))
        (whirWeightEvolution rest after.1
          (Whir.nextClaims enc (algebraMap K E) residual after.2.1 after.2.2.1 after.2.2.2.1
            (fun column => (Whir.foldMaskedWord word round.2.1 column).getD 0)) after.2.2.2.2)

/-- The ideal terminal weight is the nested restriction-and-glue computation. -/
theorem whir_terminal_evolution {n : ℕ} (schedule : Whir.Schedule K n)
    (word : Whir.oracleMessage E schedule) (claims : List (Whir.Claim E n))
    (path : (Whir.opening E schedule).tree.ExecutionPath) :
    (whirTerminal schedule word claims path).1 =
      (whirWeightEvolution schedule word claims path).evaluate (Whir.batch claims (whirLambda schedule path)).weight := by
  induction schedule with
  | last lanes tail enc queries =>
      rw [whirTerminal, whirWeightEvolution, WeightEvolution.evaluate, WeightEvolution.evaluate]
      simp only [whirLambda]
      rw [batch_cons]
  | more lanes enc queries rest ih =>
      rw [whirTerminal, whirWeightEvolution, WeightEvolution.evaluate, ih, boundaryWeight_agrees]
      rfl

/-- All older glues keep their original lambda powers and evaluate on precisely their remaining suffix. -/
theorem whir_terminal_weight {n : ℕ} (schedule : Whir.Schedule K n)
    (word : Whir.oracleMessage E schedule) (claims : List (Whir.Claim E n))
    (path : (Whir.opening E schedule).tree.ExecutionPath) :
    (whirTerminal schedule word claims path).1 =
      Whir.mle (Whir.batch claims (whirLambda schedule path)).weight (whirWeightEvolution schedule word claims path).point +
        (whirWeightEvolution schedule word claims path).introduced :=
  (whir_terminal_evolution schedule word claims path).trans
    ((whirWeightEvolution schedule word claims path).accumulated _)

/-- Wire acceptance uses the production flattened glued weight at the same terminal target and plaintext evaluation. -/
theorem whir_projection_acceptance {n : ℕ} (schedule : Whir.Schedule K n)
    (word : Whir.oracleMessage E schedule) (claims : List (Whir.Claim E n))
    (path : (whirWireProtocol schedule).tree.ExecutionPath) :
    let ideal := (whirProjection schedule (fun _ => id)).path path
    let trace := whirWeightEvolution schedule word claims ideal
    Whir.accepts (algebraMap K E) schedule word claims ideal =
      (whirQueriesKnown schedule word claims ideal &&
      decide ((Whir.mle (Whir.batch claims (whirLambda schedule ideal)).weight trace.point + trace.introduced) *
        (whirTerminal schedule word claims ideal).2.1 = (whirTerminal schedule word claims ideal).2.2)) := by
  dsimp only
  rw [whir_accepts_terminal, whir_terminal_weight]

/-- The pulled-back WHIR certificate has terminal knowledge exactly when its projected verifier accepts. -/
theorem whir_projection_terminal {n : ℕ} (schedule : Whir.Schedule K n)
    (security : Whir.SecurityParameters schedule) (decoders : Whir.DecoderFamily (E := E) schedule)
    (word : Whir.oracleMessage E schedule)
    (claims : List (Whir.Claim E n)) (path : (whirWireProtocol schedule).tree.ExecutionPath) :
    (∃ witness, (((whirProjection schedule (fun _ => id)).extractor
      (Whir.levelExtractor (algebraMap K E) schedule (Whir.proximityFamily (algebraMap K E) schedule security)
        decoders word claims true)).terminalState path).holds witness) ↔
      Whir.accepts (algebraMap K E) schedule word claims
        ((whirProjection schedule (fun _ => id)).path path) = true := by
  rw [Projection.terminalState_eq, Whir.level_terminal_iff]
  exact and_iff_right rfl

/-- The initial component of that terminal weight evaluates the physical stack after its lane rotation. -/
theorem whir_initial_weight {n : ℕ} (schedule : Whir.Schedule K n)
    (physical : Whir.Table E n) (point : Fin n → E) :
    Whir.mle (fun u => physical (u ∘ (initialPermutation schedule).symm)) point =
      Whir.mle physical (point ∘ (initialPermutation schedule).symm) :=
  initial_mle_rotation schedule physical point

end LeanVmSecurity.Compiled

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.RootGuard
public import LeanVmSecurity.Compiled.JointWitnessOracle
public import LeanVmSecurity.Instance.ProductionLevels

/-! Every production challenge key references at most six earlier commitment roots: the initial
root and one root per WHIR transition, and production schedules have at most six encoded levels. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration

/-- Every branch through the presentation commits at most `count` Merkle roots. -/
def Presentation.MerkleAtMost : {original : Protocol} → Presentation original → ℕ → Prop
  | _, .refine wire _, count => wire.MerkleAtMost count
  | _, .done, _ => True
  | _, @Presentation.sender _ _ _ _ next, count => ∀ move, (next move).MerkleAtMost count
  | _, @Presentation.reveal _ _ _ _ _ next, count => next.MerkleAtMost count
  | _, @Presentation.merkle _ _ _ _ _ next, count => ∃ rest, count = rest + 1 ∧ next.MerkleAtMost rest
  | _, @Presentation.announce _ _ _ _ _ next, count => ∀ move, (next move).MerkleAtMost count
  | _, .grind _ next, count => next.MerkleAtMost count
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, count => next.MerkleAtMost count

/-- A key's earlier roots number at most the presentation's commitment bound. -/
theorem Presentation.prefixRoots_length_le {original : Protocol} (presentation : Presentation original)
    (count : ℕ) (bounded : presentation.MerkleAtMost count)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) :
    (presentation.prefixRoots pre).length ≤ count := by
  induction presentation generalizing count with
  | refine wire projection ih => exact ih count bounded pre
  | done => exact nomatch pre
  | sender encode next ih => exact ih pre.1 count (bounded pre.1) pre.2
  | reveal encode next ih => exact ih count bounded pre.2
  | merkle layout next ih =>
      obtain ⟨rest, rfl, bounded⟩ := bounded
      exact Nat.succ_le_succ (ih rest bounded pre.2)
  | announce encode valid next ih => exact ih pre.1 count (bounded pre.1) pre.2
  | grind bits next ih => exact ih count bounded pre.2
  | challenge move shape draw next ih =>
      match pre with
      | .inl _ => exact Nat.zero_le _
      | .inr pair => exact ih count bounded pair.2

/-- A commitment bound is preserved by raising it. -/
theorem Presentation.merkleAtMost_mono {original : Protocol} (presentation : Presentation original)
    {count other : ℕ} (le : count ≤ other) (bounded : presentation.MerkleAtMost count) :
    presentation.MerkleAtMost other := by
  induction presentation generalizing count other with
  | refine wire projection ih => exact ih le bounded
  | done => trivial
  | sender encode next ih => exact fun move => ih move le (bounded move)
  | reveal encode next ih => exact ih le bounded
  | merkle layout next ih =>
      obtain ⟨rest, rfl, bounded⟩ := bounded
      exact ⟨other - 1, by omega, ih (by omega) bounded⟩
  | announce encode valid next ih => exact fun move => ih move le (bounded move)
  | grind bits next ih => exact ih le bounded
  | challenge move shape draw next ih => exact ih le bounded

/-- A presentation without commitments commits no root. -/
theorem Presentation.merkleAtMost_of_shapes_nil {original : Protocol} (presentation : Presentation original)
    (fixed : presentation.HasShapes []) : presentation.MerkleAtMost 0 := by
  induction presentation with
  | refine wire projection ih => exact ih fixed
  | done => trivial
  | sender encode next ih => exact fun move => ih move (fixed move)
  | reveal encode next ih => exact ih fixed
  | merkle layout next ih =>
      obtain ⟨_, impossible, _⟩ := fixed
      cases impossible
  | announce encode valid next ih => exact fun move => ih move (fixed move)
  | grind bits next ih => exact ih fixed
  | challenge move shape draw next ih => exact ih fixed

/-- Appending adds the commitment bounds. -/
theorem Presentation.merkleAtMost_append {first second : Protocol} (presentation : Presentation first)
    (suffix : Presentation second) {count suffixCount : ℕ} (bounded : presentation.MerkleAtMost count)
    (suffixBounded : suffix.MerkleAtMost suffixCount) :
    (presentation.append suffix).MerkleAtMost (count + suffixCount) := by
  induction presentation generalizing count with
  | refine wire projection ih => exact ih bounded
  | done => exact suffix.merkleAtMost_mono (Nat.le_add_left _ _) suffixBounded
  | sender encode next ih => exact fun move => ih move (bounded move)
  | reveal encode next ih => exact ih bounded
  | merkle layout next ih =>
      obtain ⟨rest, rfl, bounded⟩ := bounded
      exact ⟨rest + suffixCount, by omega, ih bounded⟩
  | announce encode valid next ih => exact fun move => ih move (bounded move)
  | grind bits next ih => exact ih bounded
  | challenge move shape draw next ih => exact ih bounded

/-- WHIR transitions of a schedule: one per non-final encoded level. -/
def transitions : {n : ℕ} → Whir.Schedule K n → ℕ
  | _, .last _ _ _ _ => 0
  | _, .more _ _ _ rest => transitions rest + 1

/-- Public scalar-round blocks keep a suffix's commitment bound. -/
theorem whirRounds_merkleAtMost {tail : Protocol} (suffix : Presentation tail) {count : ℕ}
    (bounded : suffix.MerkleAtMost count) : (rounds : ℕ) → (whirRounds suffix rounds).MerkleAtMost count
  | 0 => bounded
  | rounds + 1 => fun _ => whirRounds_merkleAtMost suffix bounded rounds

/-- The production WHIR presentation commits one root per transition. -/
theorem whirWirePresentation_merkleAtMost : {n : ℕ} → (schedule : Whir.Schedule K n) →
    (whirWirePresentation schedule).MerkleAtMost (transitions schedule)
  | _, .last lanes tail _ _ =>
      whirRounds_merkleAtMost _ (fun _ => fun _ =>
        whirRounds_merkleAtMost Presentation.done trivial tail) lanes
  | _, .more lanes _ _ rest =>
      whirRounds_merkleAtMost _ (fun _ => ⟨transitions rest, rfl, fun _ => fun _ =>
        whirWirePresentation_merkleAtMost rest⟩) lanes

/-- The production presentation commits the initial root and one root per WHIR transition. -/
theorem presentation_merkleAtMost {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :
    (presentation params).MerkleAtMost (transitions params.schedule + 1) := by
  intro _
  refine ⟨transitions params.schedule, rfl, ?_⟩
  have appended := Presentation.merkleAtMost_append (outerPresentation prog params.layout p)
    (whirPresentation params.schedule)
    (Presentation.merkleAtMost_of_shapes_nil _ (outerPresentation_shapes prog params.layout p))
    (whirWirePresentation_merkleAtMost params.schedule)
  rw [Nat.zero_add] at appended
  exact appended

/-- A schedule has one more encoded level than transitions. -/
theorem scheduleLevels_length {n : ℕ} (schedule : Whir.Schedule K n) (johnson : Pcs.JohnsonParameters schedule) :
    (Instance.scheduleLevels schedule johnson).length = transitions schedule + 1 := by
  induction schedule with
  | last => rfl
  | more lanes encoding queries rest ih =>
      show (Instance.scheduleLevels rest johnson.2).length + 1 = transitions rest + 1 + 1
      rw [ih]

/-- Production schedules have at most six encoded levels. -/
theorem productionLevels_length : ∀ r : Fin 4, ∀ n : Fin 14, (Instance.productionLevels r n).length ≤ 6 := by
  decide +kernel

/-- Every production challenge key references at most six earlier commitment roots. -/
theorem production_roots_le (prog : Semantics.Program)
    (key : JointWitnessOracle.Key (Indexed.productionFamily prog Instance.productionChoices)) :
    (JointWitnessOracle.roots _ key).length ≤ 6 := by
  let params := (Indexed.productionFamily prog Instance.productionChoices).params key.1
  have levels : Instance.scheduleLevels params.schedule params.johnson =
      Instance.productionLevels ⟨key.1.val.announcement.rate - 1, by have := key.1.property.2.1; omega⟩
        ⟨Instance.stackVars prog key.1.val.announcement.layout - 15, by have := key.1.property.2.2; omega⟩ :=
    Instance.productionSchedule_levels _ _ key.1.property.2.2 key.1.property.2.1
  have count := scheduleLevels_length params.schedule params.johnson
  rw [levels] at count
  have six := productionLevels_length
    ⟨key.1.val.announcement.rate - 1, by have := key.1.property.2.1; omega⟩
    ⟨Instance.stackVars prog key.1.val.announcement.layout - 15, by have := key.1.property.2.2; omega⟩
  exact (Presentation.prefixRoots_length_le _ _ (presentation_merkleAtMost params) key.2).trans (by omega)

end LeanVmSecurity.Compiled

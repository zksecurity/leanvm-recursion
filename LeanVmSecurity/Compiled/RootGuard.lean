/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.PrefixSnapshot
public import LeanVmSecurity.Compiled.Whir

/-! Every commitment root of a production path is bound by a later challenge key. A presentation is
guarded when every Merkle commitment is followed by a challenge on every branch; then each root of a
compiled path lies in the earlier roots of one of the path's own challenge keys, so a challenge oracle
call protects it against later hash answers. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration

/-- Every branch through the presentation reaches a challenge. -/
def Presentation.Challenged : {original : Protocol} → Presentation original → Prop
  | _, .refine wire _ => wire.Challenged
  | _, .done => False
  | _, @Presentation.sender _ _ _ _ next => ∀ move, (next move).Challenged
  | _, @Presentation.reveal _ _ _ _ _ next => next.Challenged
  | _, @Presentation.merkle _ _ _ _ _ next => next.Challenged
  | _, @Presentation.announce _ _ _ _ _ next => ∀ move, (next move).Challenged
  | _, .grind _ next => next.Challenged
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ _ => True

/-- Every Merkle commitment is followed by a challenge on every branch. -/
def Presentation.Guarded : {original : Protocol} → Presentation original → Prop
  | _, .refine wire _ => wire.Guarded
  | _, .done => True
  | _, @Presentation.sender _ _ _ _ next => ∀ move, (next move).Guarded
  | _, @Presentation.reveal _ _ _ _ _ next => next.Guarded
  | _, @Presentation.merkle _ _ _ _ _ next => next.Challenged ∧ next.Guarded
  | _, @Presentation.announce _ _ _ _ _ next => ∀ move, (next move).Guarded
  | _, .grind _ next => next.Guarded
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next => next.Guarded

/-- A challenged presentation has a challenge key on every compiled path. -/
theorem Presentation.prefixKeys_ne_nil {original : Protocol} (presentation : Presentation original)
    (challenged : presentation.Challenged)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) :
    prefixKeys (compiledCoin Commit.Digest presentation.coin)
      (CorrelationIntractable.erasePath _ path) ≠ [] := by
  induction presentation with
  | refine wire projection ih => exact ih challenged path
  | done => exact challenged.elim
  | sender encode next ih =>
      intro empty
      exact ih path.1 (challenged path.1) path.2 (List.map_eq_nil_iff.mp empty)
  | reveal encode next ih =>
      intro empty
      exact ih challenged path.2 (List.map_eq_nil_iff.mp empty)
  | merkle layout next ih =>
      intro empty
      exact ih challenged path.2 (List.map_eq_nil_iff.mp empty)
  | announce encode valid next ih =>
      intro empty
      exact ih path.1 (challenged path.1) path.2 (List.map_eq_nil_iff.mp empty)
  | grind bits next ih =>
      intro empty
      exact ih challenged path.2 (List.map_eq_nil_iff.mp empty)
  | challenge move shape draw next ih =>
      intro empty
      cases empty

/-- In a guarded presentation, every commitment root of a compiled path lies in the earlier roots of
one of the path's challenge keys. -/
theorem Presentation.trees_root_protected {original : Protocol} (presentation : Presentation original)
    (guarded : presentation.Guarded)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) (openings : Openings) (slot : ℕ) :
    ∀ tree ∈ presentation.trees path openings slot,
      ∃ pre ∈ prefixKeys (compiledCoin Commit.Digest presentation.coin)
        (CorrelationIntractable.erasePath _ path), tree.root ∈ presentation.prefixRoots pre := by
  induction presentation generalizing slot with
  | refine wire projection ih => exact ih guarded path slot
  | done => intro tree member; cases member
  | sender encode next ih =>
      intro tree member
      obtain ⟨pre, preMember, rooted⟩ := ih path.1 (guarded path.1) path.2 slot tree member
      exact ⟨⟨path.1, pre⟩, List.mem_map.mpr ⟨pre, preMember, rfl⟩, rooted⟩
  | reveal encode next ih =>
      intro tree member
      obtain ⟨pre, preMember, rooted⟩ := ih guarded path.2 slot tree member
      exact ⟨⟨path.1, pre⟩, List.mem_map.mpr ⟨pre, preMember, rfl⟩, rooted⟩
  | merkle layout next ih =>
      intro tree member
      rcases List.mem_cons.mp member with rfl | member
      · obtain ⟨pre, preMember⟩ := List.exists_mem_of_ne_nil _
          (next.prefixKeys_ne_nil guarded.1 path.2)
        exact ⟨⟨path.1, pre⟩, List.mem_map.mpr ⟨pre, preMember, rfl⟩, List.mem_cons_self⟩
      · obtain ⟨pre, preMember, rooted⟩ := ih guarded.2 path.2 (slot + 1) tree member
        exact ⟨⟨path.1, pre⟩, List.mem_map.mpr ⟨pre, preMember, rfl⟩, List.mem_cons_of_mem _ rooted⟩
  | announce encode valid next ih =>
      intro tree member
      obtain ⟨pre, preMember, rooted⟩ := ih path.1 (guarded path.1) path.2 slot tree member
      exact ⟨⟨path.1, pre⟩, List.mem_map.mpr ⟨pre, preMember, rfl⟩, rooted⟩
  | grind bits next ih =>
      intro tree member
      obtain ⟨pre, preMember, rooted⟩ := ih guarded path.2 slot tree member
      exact ⟨⟨path.1, pre⟩, List.mem_map.mpr ⟨pre, preMember, rfl⟩, rooted⟩
  | challenge move shape draw next ih =>
      intro tree member
      obtain ⟨pre, preMember, rooted⟩ := ih guarded path.2 slot tree member
      exact ⟨.inr ⟨PUnit.unit, pre⟩, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨pre, preMember, rfl⟩), rooted⟩

/-- A presentation without commitments is guarded. -/
theorem Presentation.guarded_of_shapes_nil {original : Protocol} (presentation : Presentation original)
    (fixed : presentation.HasShapes []) : presentation.Guarded := by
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

/-- Appending a challenged suffix keeps every branch challenged. -/
theorem Presentation.challenged_append {first second : Protocol} (presentation : Presentation first)
    (suffix : Presentation second) (challenged : suffix.Challenged) :
    (presentation.append suffix).Challenged := by
  induction presentation with
  | refine wire projection ih => exact ih
  | done => exact challenged
  | sender encode next ih => exact fun move => ih move
  | reveal encode next ih => exact ih
  | merkle layout next ih => exact ih
  | announce encode valid next ih => exact fun move => ih move
  | grind bits next ih => exact ih
  | challenge move shape draw next ih => trivial

/-- Appending a guarded, challenged suffix to a guarded presentation is guarded. -/
theorem Presentation.guarded_append {first second : Protocol} (presentation : Presentation first)
    (suffix : Presentation second) (guarded : presentation.Guarded) (suffixGuarded : suffix.Guarded)
    (challenged : suffix.Challenged) : (presentation.append suffix).Guarded := by
  induction presentation with
  | refine wire projection ih => exact ih guarded
  | done => exact suffixGuarded
  | sender encode next ih => exact fun move => ih move (guarded move)
  | reveal encode next ih => exact ih guarded
  | merkle layout next ih => exact ⟨next.challenged_append suffix challenged, ih guarded.2⟩
  | announce encode valid next ih => exact fun move => ih move (guarded move)
  | grind bits next ih => exact ih guarded
  | challenge move shape draw next ih => exact ih guarded

/-- Public scalar-round blocks keep a suffix guarded. -/
theorem whirRounds_guarded {tail : Protocol} (suffix : Presentation tail) (guarded : suffix.Guarded) :
    (rounds : ℕ) → (whirRounds suffix rounds).Guarded
  | 0 => guarded
  | rounds + 1 => fun _ => whirRounds_guarded suffix guarded rounds

/-- Every production WHIR commitment is followed by its out-of-domain challenge. -/
theorem whirWirePresentation_guarded : {n : ℕ} → (schedule : Whir.Schedule K n) →
    (whirWirePresentation schedule).Guarded
  | _, .last lanes tail _ _ =>
      whirRounds_guarded _ (fun _ => fun _ =>
        whirRounds_guarded Presentation.done trivial tail) lanes
  | _, .more lanes _ _ rest =>
      whirRounds_guarded _ (fun _ => ⟨trivial, fun _ => fun _ => whirWirePresentation_guarded rest⟩) lanes

/-- Every production WHIR branch starts with a challenge. -/
theorem whirWirePresentation_challenged {n : ℕ} (schedule : Whir.Schedule K n) :
    (whirWirePresentation schedule).Challenged := by
  cases schedule <;> trivial

/-- The production presentation is guarded: every commitment root is followed by a challenge. -/
theorem presentation_guarded {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) : (presentation params).Guarded := by
  intro _
  exact ⟨Presentation.challenged_append (outerPresentation prog params.layout p) (whirPresentation params.schedule)
      (whirWirePresentation_challenged params.schedule),
    Presentation.guarded_append (outerPresentation prog params.layout p) (whirPresentation params.schedule)
      (Presentation.guarded_of_shapes_nil _ (outerPresentation_shapes prog params.layout p))
      (whirWirePresentation_guarded params.schedule) (whirWirePresentation_challenged params.schedule)⟩

end LeanVmSecurity.Compiled

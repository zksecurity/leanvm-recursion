/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Protocol

/-! The typed presentation has exactly one challenge rank for each authored error row. -/

set_option Elab.async false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

@[expose] public section
namespace LeanVmSecurity.Compiled

open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security
open StateRestoration CorrelationIntractable

noncomputable section

/-- The number of challenge moves is fixed along all normalized public branches. -/
def Presentation.Counted : {original : Protocol} → Presentation original → ℕ → Prop
  | _, .refine wire _, count => wire.Counted count
  | _, .done, count => count = 0
  | _, @Presentation.sender _ _ _ _ next, count => ∀ move, (next move).Counted count
  | _, @Presentation.reveal _ _ _ _ _ next, count => next.Counted count
  | _, @Presentation.merkle _ _ _ _ _ next, count => next.Counted count
  | _, @Presentation.announce _ _ _ _ _ next, count => ∀ move, (next move).Counted count
  | _, .grind _ next, count => next.Counted count
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, count =>
      ∃ rest, count = rest + 1 ∧ next.Counted rest

/-- Counts add under sequential presentation composition. -/
theorem Presentation.Counted.append {first second : Protocol} (presentation : Presentation first)
    (suffix : Presentation second) {before after : ℕ} (head : presentation.Counted before)
    (tail : suffix.Counted after) : (presentation.append suffix).Counted (before + after) := by
  induction presentation generalizing before with
  | refine wire projection ih => exact ih head
  | done =>
      subst before
      change suffix.Counted (0 + after)
      rw [Nat.zero_add]
      exact tail
  | sender encode next ih => exact fun move => ih move (head move)
  | reveal encode next ih => exact ih head
  | merkle layout next ih => exact ih head
  | announce encode valid next ih => exact fun move => ih move (head move)
  | grind bits next ih => exact ih head
  | challenge move shape draw next ih =>
      obtain ⟨rest, rfl, counted⟩ := head
      exact ⟨rest + after, by omega, ih counted⟩

/-- The compiled challenge-key list realizes the structural presentation count. -/
theorem Presentation.Counted.keys {original : Protocol} (presentation : Presentation original)
    {count : ℕ} (counted : presentation.Counted count)
    (path : (StandardBcs.compile Commit.Digest presentation.coin).tree.ExecutionPath) :
    (prefixKeys (StandardBcs.compiledCoin Commit.Digest presentation.coin)
      (erasePath (StandardBcs.compiledCoin Commit.Digest presentation.coin) path)).length = count := by
  induction presentation generalizing count with
  | refine wire projection ih => exact ih counted path
  | done => exact counted.symm
  | sender encode next ih =>
      change (List.map _ (prefixKeys _ (erasePath _ path.2))).length = _
      rw [List.length_map]
      exact ih path.1 (counted path.1) path.2
  | reveal encode next ih =>
      change (List.map _ (prefixKeys _ (erasePath _ path.2))).length = _
      rw [List.length_map]
      exact ih counted path.2
  | merkle layout next ih =>
      change (List.map _ (prefixKeys _ (erasePath _ path.2))).length = _
      rw [List.length_map]
      exact ih counted path.2
  | announce encode valid next ih =>
      change (List.map _ (prefixKeys _ (erasePath _ path.2))).length = _
      rw [List.length_map]
      exact ih path.1 (counted path.1) path.2
  | grind bits next ih =>
      change (List.map _ (prefixKeys _ (erasePath _ path.2))).length = _
      rw [List.length_map]
      exact ih counted path.2
  | challenge move shape draw next ih =>
      obtain ⟨rest, rfl, counted⟩ := counted
      change (_ :: List.map _ (prefixKeys _ (erasePath _ path.2))).length = _
      rw [List.length_cons, List.length_map]
      exact congrArg (· + 1) (ih counted path.2)

/-- Every scalar-round block adds one rank per coordinate. -/
theorem grandRounds_counted {tail : Protocol} (suffix : Presentation tail) {count : ℕ}
    (counted : suffix.Counted count) (degree rounds : ℕ) :
    (grandRounds degree suffix rounds).Counted (count + rounds) := by
  induction rounds with
  | zero => exact counted
  | succ rounds ih => exact ⟨_, rfl, ih⟩

/-- Every interpolation coordinate contributes one rank. -/
theorem interpolation_counted {tail : Protocol} (suffix : Presentation tail) {count : ℕ}
    (counted : suffix.Counted count) (rounds : ℕ) :
    (interpolation suffix rounds).Counted (count + rounds) := by
  induction rounds with
  | zero => exact counted
  | succ rounds ih => exact ⟨_, rfl, ih⟩

/-- Product-tree ranks agree with the authored ordered bus rows. -/
theorem grandProduct_counted {tail : Protocol} (suffix : Presentation tail) {count : ℕ}
    (counted : suffix.Counted count) (layers : List ℕ) (used layer : ℕ) (list : ℝ) :
    (grandProduct suffix layers used).Counted
      (count + (Compose.busErrorRows list layers used layer).length) := by
  induction layers generalizing used layer with
  | nil => exact counted
  | cons lanes rest ih =>
      have suffixCount := interpolation_counted _ (ih (used + lanes) (layer + 1)) lanes
      refine ⟨count + (Compose.busErrorRows list rest (used + lanes) (layer + 1)).length + lanes + used, ?_, ?_⟩
      set_option smartUnfolding true in
        simp only [Compose.busErrorRows, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_range]
      omega
      apply grandRounds_counted
      exact fun _ => suffixCount

/-- WHIR scalar rounds have one rank per scalar coordinate. -/
theorem whirRounds_counted {tail : Protocol} (suffix : Presentation tail) {count : ℕ}
    (counted : suffix.Counted count) (rounds : ℕ) :
    (whirRounds suffix rounds).Counted (count + rounds) := by
  induction rounds with
  | zero => exact counted
  | succ rounds ih => exact fun _ => ⟨_, rfl, ih⟩

/-- GKR's public coefficient moves add no ranks; every authored challenge adds one. -/
theorem gkrPresentation_counted (steps : List Keccak.Gkr.WireStep) (list : ℝ) :
    (gkrPresentation steps).Counted
      (steps.filterMap (fun
        | .message _ => none
        | .challenge kind => some (⟨.keccak kind, Compose.outerError list kind.numerator⟩ : Compose.ErrorRow))).length := by
  induction steps with
  | nil => rfl
  | cons step rest ih => cases step with
    | message _ => exact fun _ => ih
    | challenge kind => exact ⟨_, rfl, ih⟩

/-- The outer presentation has one rank per ordered outer error row. -/
theorem outerPresentation_counted (prog : Semantics.Program) (layout : Layout) (packs : ℕ)
    (list : ℝ) : (outerPresentation prog layout packs).Counted
      (Compose.outerErrorRows prog layout packs list).length := by
  have bus : (busPresentation prog layout).Counted
      (1 + (Compose.busErrorRows list (GrandProduct.layers (layout.busDepth prog)) 0 0).length) := by
    refine ⟨(Compose.busErrorRows list (GrandProduct.layers (layout.busDepth prog)) 0 0).length,
      by omega, fun _ => ?_⟩
    have h := grandProduct_counted
      (.sender (rest := fun _ : BoundaryColumn → E => Protocol.done) (fun values => fieldEvents fun i : Fin 5 =>
        values (![BoundaryColumn.memory 0, .memory 1, .memory 2, .memoryFinalize, .bytecodeFinalize] i))
        (fun _ => .done)) (count := 0) (fun _ => rfl)
        (GrandProduct.layers (layout.busDepth prog)) 0 0 list
    rw [Nat.zero_add] at h
    exact h
  have table (rounds : ℕ) : (tableRounds rounds).Counted rounds := by
    induction rounds with
    | zero => exact fun _ => rfl
    | succ rounds ih => exact ⟨_, rfl, ih⟩
  have tableHead : (tablePresentation layout).Counted (layout.maxHeight + 1) :=
    ⟨_, rfl, table _⟩
  have ring (rounds : ℕ) : (ringPresentation rounds).Counted rounds := by
    induction rounds with
    | zero => rfl
    | succ rounds ih => exact ⟨_, rfl, ih⟩
  have first := Presentation.Counted.append (busPresentation prog layout) (tablePresentation layout) bus tableHead
  have second := Presentation.Counted.append
    ((busPresentation prog layout).append (tablePresentation layout))
    (.challenge (rest := fun _ : E => Protocol.done) id (fun _ => rfl) scalarDraw .done)
    first (show Presentation.Counted _ 1 from ⟨0, rfl, rfl⟩)
  have third := Presentation.Counted.append
    (((busPresentation prog layout).append (tablePresentation layout)).append
      (.challenge (rest := fun _ : E => Protocol.done) id (fun _ => rfl) scalarDraw .done))
    (gkrPresentation (Compose.gkrSteps packs)) second (gkrPresentation_counted _ list)
  have all := Presentation.Counted.append _ (ringPresentation 6) third (ring 6)
  have numbers : (Compose.outerErrorRows prog layout packs list).length =
      (1 + (Compose.busErrorRows list (GrandProduct.layers (layout.busDepth prog)) 0 0).length +
        (layout.maxHeight + 1) + 1 +
        ((Compose.gkrSteps packs).filterMap (fun
          | .message _ => none
          | .challenge kind => some (⟨.keccak kind, Compose.outerError list kind.numerator⟩ : Compose.ErrorRow))).length + 6) := by
    set_option smartUnfolding true in
      simp only [Compose.outerErrorRows, Compose.gkrSteps, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_range]
    ac_rfl
  exact numbers.symm ▸ all

/-- WHIR has exactly one rank per authored WHIR error row. -/
theorem whirPresentation_counted {n : ℕ} (schedule : Whir.Schedule K n)
    (security : Whir.SecurityParameters schedule) (claims level : ℕ) :
    (whirPresentation schedule).Counted (Compose.whirErrorRows schedule security claims level).length := by
  change (whirWirePresentation schedule).Counted _
  induction schedule generalizing claims level with
  | last lanes tail encoding queries =>
      have close : (whirRounds .done tail).Counted tail := by
        simpa only [Nat.zero_add] using whirRounds_counted .done rfl tail
      refine ⟨tail + 2 + lanes, ?_, ?_⟩
      · set_option smartUnfolding true in
          simp only [Compose.whirErrorRows, List.length_append, List.length_cons, List.length_nil,
          List.length_map, List.length_range]
        omega
      · apply whirRounds_counted
        exact fun _ _ => ⟨tail + 1, rfl, ⟨tail, rfl, close⟩⟩
  | more lanes encoding queries rest ih =>
      have suffix := ih security.2 (queries + 2) (level + 1)
      refine ⟨(Compose.whirErrorRows rest security.2 (queries + 2) (level + 1)).length + 2 + lanes, ?_, ?_⟩
      · set_option smartUnfolding true in
          simp only [Compose.whirErrorRows, List.length_append, List.length_cons, List.length_nil,
          List.length_map, List.length_range]
        omega
      · apply whirRounds_counted
        exact fun _ => ⟨_, rfl, fun _ _ => ⟨_, rfl, suffix⟩⟩

/-- The full normalized presentation realizes the ordered error table's challenge count. -/
theorem presentation_counted {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :
    (presentation params).Counted
      (Compose.errorTable prog params.layout p params.schedule params.security Compose.openingClaimBound).length := by
  intro _
  change ((outerPresentation prog params.layout p).append (whirPresentation params.schedule)).Counted _
  rw [Compose.errorTable, List.length_append]
  exact Presentation.Counted.append _ _
    (outerPresentation_counted prog params.layout p (Compose.initialListBound params.schedule params.security))
    (whirPresentation_counted params.schedule params.security Compose.openingClaimBound 0)

end

/-- The bus contributes one batching draw plus its sumcheck and interpolation coordinates per layer. -/
def busRankCount : List ℕ → ℕ → ℕ
  | [], _ => 0
  | lanes :: rest, used => 1 + used + lanes + busRankCount rest (used + lanes)

/-- Only explicit challenge steps contribute Keccak ranks. -/
def wireRankCount (steps : List Keccak.Gkr.WireStep) : ℕ :=
  (steps.filterMap fun | .message _ => none | .challenge _ => some ()).length

/-- The outer count follows bus, table, public-input, Keccak and ring-switch draws. -/
def outerRankCount (prog : Semantics.Program) (layout : Layout) (packs : ℕ) : ℕ :=
  1 + busRankCount (GrandProduct.layers (layout.busDepth prog)) 0 + 1 + layout.maxHeight + 1 +
    wireRankCount (Compose.gkrSteps packs) + 6

/-- Each WHIR level contributes batching, folding, query and boundary draws before its suffix. -/
def whirRankCount : {n : ℕ} → Whir.Schedule K n → ℕ
  | _, .last lanes tail _ _ => 1 + lanes + 2 + tail
  | _, .more lanes _ _ rest => 1 + lanes + 2 + whirRankCount rest
termination_by structural _ schedule => schedule

set_option smartUnfolding true in
/-- The executable bus count equals the authored analytical row count. -/
theorem busRankCount_eq (steps : List ℕ) (used layer : ℕ) (list : ℝ) :
    busRankCount steps used = (Compose.busErrorRows list steps used layer).length := by
  induction steps generalizing used layer with
  | nil => rfl
  | cons lanes rest ih =>
      simp only [busRankCount, Compose.busErrorRows, List.length_append, List.length_cons,
        List.length_nil, List.length_map, List.length_range, ← ih]

/-- Keccak's executable challenge count equals its analytical challenge-row count. -/
theorem wireRankCount_eq (steps : List Keccak.Gkr.WireStep) (list : ℝ) :
    wireRankCount steps = (steps.filterMap (fun
      | .message _ => none
      | .challenge kind => some (⟨.keccak kind, Compose.outerError list kind.numerator⟩ : Compose.ErrorRow))).length := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      cases step with
      | message _ => exact ih
      | challenge _ => exact congrArg (· + 1) ih

set_option smartUnfolding true in
/-- The executable outer count preserves every authored error row. -/
theorem outerRankCount_eq (prog : Semantics.Program) (layout : Layout) (packs : ℕ) (list : ℝ) :
    outerRankCount prog layout packs = (Compose.outerErrorRows prog layout packs list).length := by
  simp only [outerRankCount, busRankCount_eq _ _ 0 list, wireRankCount_eq _ list,
    Compose.outerErrorRows, Compose.gkrSteps, List.length_append, List.length_cons,
    List.length_nil, List.length_map, List.length_range]
  ac_rfl

set_option smartUnfolding true in
/-- WHIR's executable count preserves the analytical table at every level. -/
theorem whirRankCount_eq {n : ℕ} (schedule : Whir.Schedule K n)
    (security : Whir.SecurityParameters schedule) (claims level : ℕ) :
    whirRankCount schedule = (Compose.whirErrorRows schedule security claims level).length := by
  induction schedule generalizing claims level with
  | last lanes tail enc queries =>
      simp only [whirRankCount, Compose.whirErrorRows, List.length_append, List.length_cons,
        List.length_nil, List.length_map, List.length_range]
  | more lanes enc queries rest ih =>
      simp only [whirRankCount, Compose.whirErrorRows, List.length_append, List.length_cons,
        List.length_nil, List.length_map, List.length_range, ← ih]

end LeanVmSecurity.Compiled

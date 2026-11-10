/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.BusRefinement
public import LeanVmSecurity.Compiled.SharedTableRefinement
public import LeanVmSecurity.Compiled.RefinementAppend
public import LeanVmSecurity.Compose.PublicInputBadEvents
public import LeanVmSecurity.Protocol.RingSwitchBadEvents
public import LeanVmSecurity.Protocol.Algebra.RootEvaluator

/-! Executable fixed-candidate refinements on the physical outer component maps. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Semantics
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- Pulling the bus through its physical stack view preserves the same fingerprint and product events. -/
def physicalBusAnnotation {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) (input : PublicInput) (fixed : Whir.Table K M) :
    BadAnnotation (busPresentation prog layout).coin (busSchemas prog layout)
      ((busPresentation prog layout).extractor ((Compose.busMaps stack input).extractor fixed)) :=
  boundAnnotation _ _ fixed _
    (transportAnnotation _ _ _ _
      ((busPresentation prog layout).localEscapeSubset _ _
        (pull_localEscapeSubset stack.interpret (Compose.busFrame stack input) fixed (Bus.labels prog layout)))
      (busAnnotation layout (stack.interpret fixed)))

/-- A permanently rejected physical label has no local escape at any public or oracle node. -/
theorem falseLabels_localEscapeSubset {W : Type} (fixed : W) :
    {tree : Oracle.TypeTree} → {state : KnowledgeState} → (extractor : RoundExtractor tree state) →
    LocalEscapeSubset extractor
      (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q) (Compose.falseLabels W tree)))
  | .done, _, _ => trivial
  | .public _ _, _, extractor =>
      ⟨(fun _ escape => by
          obtain ⟨witness, _, good⟩ := escape
          change W at witness
          change ListLift.input (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
            (Compose.falseLabels W _)) witness at good
          rw [ListLift.input_map, Compose.input_falseLabels] at good
          exact good.2.elim),
        fun move => falseLabels_localEscapeSubset fixed (extractor move).2.2⟩
  | .oracle _ _, _, extractor =>
      ⟨(fun _ escape => by
          obtain ⟨witness, _, good⟩ := escape
          change W at witness
          change ListLift.input (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
            (Compose.falseLabels W _)) witness at good
          rw [ListLift.input_map, Compose.input_falseLabels] at good
          exact good.2.elim),
        fun word => falseLabels_localEscapeSubset fixed (extractor word).2.2⟩

/-- A rejected bus branch supplies the canonical inactive table header. -/
def rejectedBus : Bus.Output := ⟨0, 0, [], 0, 0, false⟩

/-- Shared table annotations cover both the live physical rider and the rejected bus branch. -/
def physicalTableAnnotation {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) (input : PublicInput) (bus : Option Bus.Output)
    (fixed : Whir.Table K M) :
    BadAnnotation (tablePresentation layout).coin (sharedTableSchemas stack)
      ((tablePresentation layout).extractor ((Compose.tableMaps stack input bus).extractor fixed)) :=
  match bus with
  | some bus => boundAnnotation _ _ fixed _ (sharedTableAnnotation stack input bus fixed)
  | none => boundAnnotation _ _ fixed _
      (transportAnnotation _ _ _ _
        ((tablePresentation layout).localEscapeSubset _ _ (falseLabels_localEscapeSubset fixed _))
        (sharedTableAnnotation stack input rejectedBus fixed))

/-- The public boundary draw uses the simultaneous three-limb affine root family. -/
def publicInputPresentation : Presentation Compose.publicInputProtocol :=
  .challenge id (fun _ => rfl) scalarDraw .done

/-- A public-input annotation checks the concrete candidate's two affine coefficients per limb. -/
def physicalPublicAnnotation {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) (input : PublicInput) (out : Compose.TableOutput)
    (fixed : Whir.Table K M) :
    BadAnnotation publicInputPresentation.coin ⟨rootFamilySchema 1, PUnit.unit⟩
      (publicInputPresentation.extractor ((Compose.publicMaps stack input out).extractor fixed)) :=
  ⟨List.ofFn (Compose.publicLimbCoefficients (stack.interpret fixed) input),
    (fun r _ escape => by
      obtain ⟨family, member, bad⟩ := Compose.public_escape_subset_badPublicInput stack input out
        fixed [fixed] (List.mem_singleton_self _) r escape
      cases List.mem_singleton.mp member
      exact bad), fun _ => PUnit.unit⟩

/-- The ring-switching classifier retains one affine family test at every scalar draw. -/
def physicalRingSchemas : (count used : ℕ) → BadSchemas (ringPresentation count).coin
  | 0, _ => PUnit.unit
  | count + 1, used => ⟨RingSwitch.ringSchema (2 ^ (5 - used)), physicalRingSchemas count (used + 1)⟩

/-- The physical core uses the same stage-error family as the standalone ring-switching certificate. -/
def physicalRingCoreAnnotation {n M : ℕ} (layout : RingSwitch.Layout n M)
    (statement : RingSwitch.Statement n) (fixed : Whir.Table K M) :
    (count used : ℕ) → (coefficients : Vector E used) → count + used ≤ 6 →
    BadAnnotation (ringPresentation count).coin (physicalRingSchemas count used)
      ((ringPresentation count).extractor (Retained.extractor fixed
        (Compose.ringCoreLabels layout statement count used coefficients)))
  | 0, _, _, _ => PUnit.unit
  | count + 1, used, coefficients, bound =>
      ⟨RingSwitch.candidateFamily layout statement coefficients fixed,
        (fun r _ escape => by
          have source : RoundExtractor.badChallenge
              (RingSwitch.stageExtractor layout fixed statement (count + 1) used coefficients) r := by
            obtain ⟨q, bad, good⟩ := escape
            change Whir.Table K M at q
            change q = fixed ∧ Retained.input
              (Compose.ringCoreLabels layout statement count (used + 1) (coefficients.push r)) q at good
            rw [Compose.ringCore_input] at good
            exact ⟨q, bad, good⟩
          have bad := RingSwitch.stage_escape_subset_badRingSwitch layout statement coefficients (by omega)
            fixed [fixed] (List.mem_singleton_self _) r source
          obtain ⟨family, member, bad⟩ := bad
          cases List.mem_singleton.mp member
          exact bad),
        fun r => physicalRingCoreAnnotation layout statement fixed count (used + 1)
          (coefficients.push r) (by omega)⟩

/-- Ring-switching annotations retain the earlier public and physical-claim frame. -/
def physicalRingAnnotation {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) (input : PublicInput) (out : Compose.TableOutput)
    (r : E) (transcript : Keccak.Gkr.Transcript E p) (fixed : Whir.Table K M) :
    BadAnnotation (ringPresentation 6).coin (physicalRingSchemas 6 0)
      ((ringPresentation 6).extractor ((Compose.ringMaps stack input out r transcript).extractor fixed)) :=
  boundAnnotation _ _ fixed _
    (transportAnnotation _ _ _ _
      ((ringPresentation 6).localEscapeSubset _ _
        (pull_localEscapeSubset id (Compose.ringFrame stack input out r transcript) fixed
          (Compose.ringCoreLabels stack.ring (Compose.sliceStatement transcript) 6 0 #v[])))
      (physicalRingCoreAnnotation stack.ring (Compose.sliceStatement transcript) fixed 6 0 #v[] (by decide)))

end LeanVmSecurity.Compiled

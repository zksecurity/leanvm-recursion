/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Keccak.Gkr.PrefixRefinement
public import LeanVmSecurity.Compiled.RefinementAppend

/-! Executable Keccak annotations on the normalized physical wire protocol. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- Each scheduled scalar draw uses the discrepancy cap of its authored GKR challenge. -/
def gkrSchemas (p : ℕ) : (steps : List Keccak.Gkr.WireStep) → BadSchemas (gkrPresentation steps).coin
  | [] => PUnit.unit
  | .message _ :: rest => by
      rw [gkrPresentation_message]
      exact fun _ => gkrSchemas p rest
  | .challenge kind :: rest => by
      rw [gkrPresentation_challenge]
      exact ⟨Keccak.Gkr.gkrSchema p kind, gkrSchemas p rest⟩

/-- Dropping authored moves advances the executable refinement chain by the same offset. -/
def prefixRefinementChain_drop {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Keccak.Gkr.Witness p)
    (nodes : List (Keccak.Gkr.WireStep × Keccak.Gkr.Cut)) (offset count : ℕ)
    (valid : Keccak.Gkr.PrefixRefinementChain x output q offset nodes) :
    Keccak.Gkr.PrefixRefinementChain x output q (offset + count) (nodes.drop count) := by
  induction count generalizing nodes offset with
  | zero => exact valid
  | succ count ih =>
    cases nodes with
    | nil => exact PUnit.unit
    | cons node rest =>
      rcases node with ⟨step, cut⟩
      have later : Keccak.Gkr.PrefixRefinementChain x output q (offset + 1) rest := by
        cases step with
        | message => exact valid
        | challenge => exact valid.2
      simpa only [List.drop_succ_cons, Nat.add_assoc, Nat.add_comm 1 count] using
        ih rest (offset + 1) later

/-- Physical candidate escapes are checked against the canonical prefix's actual GKR discrepancy. -/
def physicalWireAnnotation {W : Type} {p : ℕ}
    (view : W → Keccak.Gkr.Witness p) (frame : W → Prop) (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (fixed : W) :
    (nodes : List (Keccak.Gkr.WireStep × Keccak.Gkr.Cut)) → (history : List (List E)) →
    (current : W → Prop) →
    (cutsAligned : (Keccak.Gkr.cuts p).drop history.length = nodes.map Prod.snd) →
    (root : ∀ q, frame q → Keccak.Gkr.nextPrefixClaim x output (nodes.map Prod.fst)
      history (view q) → current q) →
    Keccak.Gkr.PrefixRefinementChain x output (view fixed) history.length nodes →
    BadAnnotation (gkrPresentation (nodes.map Prod.fst)).coin (gkrSchemas p (nodes.map Prod.fst))
      ((gkrPresentation (nodes.map Prod.fst)).extractor
        (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
          (Compose.wirePullLabels view frame x output (nodes.map Prod.fst) history current))))
  | [], _, _, _, _, _ => PUnit.unit
  | (.message n, cut) :: rest, history, current, aligned, root, chain => by
      rw [Keccak.Gkr.PrefixRefinementChain] at chain
      change (message : Fin n → E) → _
      exact fun message =>
      physicalWireAnnotation view frame x output fixed rest (history ++ [List.ofFn message])
        _ (Keccak.Gkr.cuts_drop_append history _ _ cut rest aligned)
        (fun _ good known => ⟨good, known⟩)
        (by simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using chain)
  | (.challenge kind, cut) :: rest, history, current, aligned, root, chain => by
      rw [Keccak.Gkr.PrefixRefinementChain] at chain
      change (input : (Keccak.Gkr.gkrSchema p kind).Input) × _
      exact ⟨chain.1.refinement.input history, (fun r _ escape => by
          have nonempty : (rest.map Prod.fst).isEmpty = false := by
            cases rest with
            | nil => cases chain.1.head
            | cons => rfl
          have target : (Keccak.Gkr.cuts p)[history.length + 1]? = some chain.1.after := by
            have h := congrArg (fun l : List Keccak.Gkr.Cut => l.head?)
              (Keccak.Gkr.cuts_drop_append history ([] : List E) _ cut rest aligned)
            simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
              List.head?_drop, List.head?_map, chain.1.head] using h
          apply chain.1.refinement.escape history rfl
            (Keccak.Gkr.cuts_getElem_of_drop _ cut rest aligned) target r
          have bad := Compose.wirePull_bad_subset view frame x output fixed kind (rest.map Prod.fst)
            history _ current root r escape
          have result := (Keccak.Gkr.wireExtractor_badChallenge_iff (view fixed) x output kind
            (rest.map Prod.fst) history _ r).mp bad
          simpa only [Keccak.Gkr.nextPrefixClaim, List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false,
            nonempty] using result),
        fun r => physicalWireAnnotation view frame x output fixed rest (history ++ [[r]]) _
          (Keccak.Gkr.cuts_drop_append history _ _ cut rest aligned)
          (fun _ good known => ⟨good, known⟩)
          (by simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using chain.2)⟩

/-- The physical GKR suffix reads its recycled instance coordinates from the table endpoint. -/
def physicalGkrAnnotation {prog : Semantics.Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) (input : Semantics.PublicInput)
    (out : Compose.TableOutput) (r : E) (fixed : Whir.Table K M) :
    BadAnnotation (gkrPresentation (Compose.gkrSteps p)).coin (gkrSchemas p (Compose.gkrSteps p))
      ((gkrPresentation (Compose.gkrSteps p)).extractor ((Compose.gkrMaps stack input out r).extractor fixed)) := by
  apply boundAnnotation
  have steps := congrArg (List.drop (p + 4)) (Keccak.Gkr.scheduleNodes_steps p)
  rw [← List.map_drop] at steps
  change ((Keccak.Gkr.scheduleNodes p).drop (p + 4)).map Prod.fst = Compose.gkrSteps p at steps
  rw [← steps]
  apply physicalWireAnnotation stack.bits (Compose.pooled stack input out (some r)) (ofK g)
    (Compose.outputTable p out) fixed
  · simp only [List.length_ofFn, Keccak.Gkr.cuts, List.map_drop]
  · intro q frame known
    apply Compose.gkr_input_from_prefix stack input out r q frame
    simpa only [steps] using known
  · simpa only [List.length_ofFn, Nat.zero_add] using
      prefixRefinementChain_drop (ofK g) (Compose.outputTable p out) (stack.bits fixed)
        (Keccak.Gkr.scheduleNodes p) 0 (p + 4)
        (Keccak.Gkr.scheduleNodes_prefixRefinementChain _ _ _)

end LeanVmSecurity.Compiled

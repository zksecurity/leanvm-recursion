/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.Bus
public import LeanVmSecurity.Protocol.GrandProductBadEvents
public import LeanVmSecurity.Compose.WitnessListLift

/-! Executable candidate-list fingerprint events for the bus product trees. -/

@[expose] public section
namespace LeanVmSecurity.Protocol.Bus
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs OracleComp
open scoped ENNReal

/-- Bus balance is a finite natural-multiplicity permutation check. -/
instance (bus : Arithmetization.Bus) : Decidable bus.Balanced := by
  unfold Arithmetization.Bus.Balanced BalancedPair
  infer_instance

/-- An invalid fixed bus has equal padded fingerprint products at this challenge. -/
def BadFingerprintCandidate {prog : Program} (l : Layout) (q : Stack prog)
    (ab : (Fin 4 → E) × E) : Prop :=
  q.Fits l ∧ ¬ q.execution.bus.Balanced ∧
    (∏ i : Fin (2 ^ l.busDepth prog), leaves l ab.1 ab.2 q 0 i.val) =
      ∏ i : Fin (2 ^ l.busDepth prog), leaves l ab.1 ab.2 q 1 i.val

/-- The fingerprint event is decidable from materialized candidate rows and bus messages. -/
instance {prog : Program} (l : Layout) (q : Stack prog) (ab : (Fin 4 → E) × E) :
    Decidable (BadFingerprintCandidate l q ab) := by
  unfold BadFingerprintCandidate
  infer_instance

/-- Each fixed candidate pays the existing padded-fingerprint degree. -/
theorem prob_badFingerprintCandidate_le {prog : Program} (l : Layout) (q : Stack prog) :
    Pr{let ab ←$ᵗ ((Fin 4 → E) × E)}[BadFingerprintCandidate l q ab] ≤
      overE (4 * 2 ^ l.busDepth prog) := by
  by_cases pre : q.Fits l ∧ ¬ q.execution.bus.Balanced
  · exact (prEvent_mono _ _ _ (fun _ bad => bad.2.2)).trans
      (padding_collision_le l q pre.1 pre.2)
  · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ bad => pre ⟨bad.1, bad.2.1⟩)).le.trans zero_le

/-- The masked bus event ranges over the fixed decoded candidate list. -/
def BadFingerprint {prog : Program} (l : Layout) (candidates : List (Stack prog))
    (ab : (Fin 4 → E) × E) : Prop := ∃ q ∈ candidates, BadFingerprintCandidate l q ab

/-- The fingerprint checker enumerates exactly the retained candidate list. -/
def checkBadFingerprint {prog : Program} (l : Layout) (candidates : List (Stack prog))
    (ab : (Fin 4 → E) × E) : Bool := candidates.any fun q => decide (BadFingerprintCandidate l q ab)

/-- The bus fingerprint checker decides its mathematical candidate event. -/
theorem checkBadFingerprint_iff {prog : Program} (l : Layout) (candidates : List (Stack prog))
    (ab : (Fin 4 → E) × E) : checkBadFingerprint l candidates ab = true ↔ BadFingerprint l candidates ab := by
  simp only [checkBadFingerprint, List.any_eq_true, decide_eq_true_eq, BadFingerprint]

/-- Revealing consistent columns preserves a fingerprint witness through candidate inclusion. -/
theorem BadFingerprint.mono {prog : Program} {l : Layout} {small large : List (Stack prog)}
    (subset : small ⊆ large) {ab : (Fin 4 → E) × E} (bad : BadFingerprint l small ab) :
    BadFingerprint l large ab := by
  obtain ⟨q, member, bad⟩ := bad
  exact ⟨q, subset member, bad⟩

/-- Zero-fill candidate inclusion retains the full-word fingerprint degree and list-size bound. -/
theorem prob_badFingerprint_le {prog : Program} (l : Layout) (masked completed : List (Stack prog))
    (subset : masked ⊆ completed) :
    Pr{let ab ←$ᵗ ((Fin 4 → E) × E)}[BadFingerprint l masked ab] ≤
      (completed.length : ENNReal) * overE (4 * 2 ^ l.busDepth prog) := by
  refine (prEvent_mono _ _ _ (fun _ bad => bad.mono subset)).trans ?_
  clear masked subset
  change Pr{let ab ←$ᵗ ((Fin 4 → E) × E)}[∃ q ∈ completed, BadFingerprintCandidate l q ab] ≤ _
  induction completed with
  | nil => simp only [List.not_mem_nil, false_and, exists_false, prEvent_false,
      List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | cons q rest ih =>
      simp only [List.mem_cons, exists_eq_or_imp]
      refine (prEvent_or_le _ _ _).trans ?_
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
        using add_le_add (prob_badFingerprintCandidate_le l q) ih

/-- The authored fingerprint escape supplies the same fixed candidate's product collision. -/
theorem fingerprint_escape_subset_badFingerprint {prog : Program} (l : Layout) (q : Stack prog)
    (candidates : List (Stack prog)) (member : q ∈ candidates) (ab : (Fin 4 → E) × E)
    (escape : RoundExtractor.badChallenge (extractor prog l q) ab) : BadFingerprint l candidates ab := by
  change ∃ witness, ¬ (witness = q ∧ Input l witness) ∧ witness = q ∧ afterFingerprint l ab.1 ab.2 witness at escape
  obtain ⟨witness, bad, same, fits, counts, riders, products⟩ := escape
  subst witness
  exact ⟨q, member, fits, (fun balanced => bad ⟨rfl, fits, balanced, counts, riders⟩), products⟩

/-- One fixed bus candidate has the concrete executable fingerprint schema. -/
def fingerprintSchema (prog : Program) (l : Layout) : BadSchema ((Fin 4 → E) × E) where
  Input := Stack prog
  equality := inferInstance
  isQuery := false
  MaskLE small large := small = large
  Bad := BadFingerprintCandidate l
  check q ab := decide (BadFingerprintCandidate l q ab)
  check_iff _ _ := decide_eq_true_iff
  monotone _ _ same _ _ bad := same ▸ bad
  error := Erased.mk (overE (4 * 2 ^ l.busDepth prog))
  bad_bound q := by simpa only [Erased.out_mk] using prob_badFingerprintCandidate_le l q

end LeanVmSecurity.Protocol.Bus

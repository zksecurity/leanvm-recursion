/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.IndexedRandomOracle
public import VCVio.OracleComp.Constructions.SampleableType.Measure
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Authentication is necessary for lifting fixed-message density to adaptive witness games. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurityTests.WitnessRandomOracle

open Interaction Interaction.Oracle Interaction.Oracle.Security
open StandardBcs StateRestoration OracleComp OracleSpec
open LeanVmSecurity.Compiled.WitnessRandomOracle
open scoped ENNReal

/-- One committed message followed by one eight-valued challenge. -/
def toyProtocol : Protocol := .oracleWith (Fin 8) OracleInterface.instDefault
  (.public .receiver (Fin 8) fun _ => .done)

/-- The challenge is uniform; the message is an oracle message before commitment compilation. -/
def toyCoin (_ : Unit) : PublicCoin toyProtocol := .oracle (.challenge .done)

/-- Typed keys include the commitment but omit the committed message. -/
abbrev ToyKey := ChallengeKey (Com := Fin 8) toyCoin

/-- The response at the only possible challenge node is an element of `Fin 8`. -/
def response : (key : ToyKey) → key.Challenge → Fin 8
  | ⟨_, _, .inl _⟩, value => value
  | ⟨_, _, .inr ⟨_, impossible⟩⟩, _ => nomatch impossible

/-- A sparse relation with an authentication checker that accepts every message. -/
def unboundRelation : WitnessCIRelation (Com := Fin 8) toyCoin where
  challengeEq
    | ⟨_, _, .inl _⟩ => inferInstanceAs (DecidableEq (Fin 8))
    | ⟨_, _, .inr ⟨_, impossible⟩⟩ => nomatch impossible
  isQuery _ := false
  Authentication _ := Unit
  authenticate _ _ _ := true
  MaskLE _ left right := left = right
  Bad key words value := words.1 = response key value
  check key words value := decide (words.1 = response key value)
  check_iff _ _ _ := by simp only [decide_eq_true_eq]
  monotone _ _ _ equal _ bad := equal ▸ bad
  error _ := Erased.mk (8 : ℝ≥0∞)⁻¹
  bad_bound key words _ := by
    rcases key with ⟨statement, root, pre⟩
    cases pre with
    | inl salt =>
        let key : ToyKey := ⟨statement, root, .inl salt⟩
        let : Fintype key.Challenge := Fin.fintype 8
        have singleton := @SampleableType.prEvent_uniformSample_eq_singleton' key.Challenge
          (inferInstanceAs (SampleableType key.Challenge)) (Fin.fintype 8) words.1
        have card : Fintype.card key.Challenge = 8 := rfl
        rw [card] at singleton
        simpa only [response, Erased.out_mk, Nat.cast_ofNat] using singleton.le
    | inr pair => exact nomatch pair.2

/-- A fixed target key suffices to exploit unrestricted post-challenge message selection. -/
def target : ToyKey := ⟨(), 0, .inl PUnit.unit⟩

/-- The toy key is determined by its eight-valued commitment. -/
instance : Finite ToyKey := by
  apply Finite.of_injective (fun key : ToyKey => key.2.1)
  rintro ⟨sa, a, pa⟩ ⟨sb, b, pb⟩ same
  cases sa
  cases sb
  cases pa with
  | inl sa =>
      cases pb with
      | inl sb =>
          cases sa
          cases sb
          cases same
          rfl
      | inr pair => exact nomatch pair.2
  | inr pair => exact nomatch pair.2

/-- The adversary queries the challenge, then chooses its message to equal the answer. -/
def adaptive : OracleComp (challengeSpec (Com := Fin 8) toyCoin)
    (Option (WitnessCIOutput unboundRelation)) := do
  let value ← liftM ((challengeSpec (Com := Fin 8) toyCoin).query target)
  return some ⟨target, (value, PUnit.unit), ()⟩

/-- Every deterministic oracle table makes the adaptive attack win the exact witness game. -/
theorem adaptive_wins (h : Table Unit PUnit (fun s => compiledCoin (Fin 8) (toyCoin s))) :
    evalWithAnswerFn (QueryImpl.ofFn h) (experiment unboundRelation adaptive) = true := by
  classical
  simp only [experiment, evalWithAnswerFn_bind, adaptive, evalWithAnswerFn_liftM_query,
    QueryImpl.ofFn_apply, evalWithAnswerFn_pure, check_eq]
  simp only [witnessCheck, unboundRelation, toyCoin, prefixConsistent.eq_2, response, target,
    Bool.not_false, Bool.true_and, decide_true]
  erw [prefixConsistent.eq_3]
  rfl

/-- The adversary and verifier together make two calls, both at the same key. -/
theorem adaptive_two_queries : IsTotalQueryBound (experiment unboundRelation adaptive) 2 := by
  apply experiment_queryBound unboundRelation adaptive 1 1
  · exact isTotalQueryBound_query_bind_iff.mpr ⟨by decide, fun _ => by trivial⟩
  · rintro ⟨statement, root, pre⟩
    cases pre with
    | inl salt => rfl
    | inr pair => exact nomatch pair.2

/-- The actual cached random-oracle attack wins with probability one, not at most `2/8`. -/
theorem adaptive_rom_probability_one :
    Pr{let won ← (simulateQ randomOracle (experiment unboundRelation adaptive)).run' ∅}[won = true] = 1 := by
  classical
  let : Fintype ToyKey := Fintype.ofFinite _
  let : (key : ToyKey) → Fintype key.Challenge := fun _ => Fintype.ofFinite _
  let : SampleableType ((key : ToyKey) → key.Challenge) := SampleableType.ofFintype _
  let : MeasurableSpace Bool := ⊤
  have same := evalDist_simulateQ_randomOracle_run'_eq_completeTable
    (experiment unboundRelation adaptive) ∅
  simp_rw [completeTable_empty, adaptive_wins] at same
  rw [(evalDistEq_iff_evalDist_eq.mpr same).prEvent_eq (fun won => won = true)]
  simp only [prEvent_norm]
  exact (SampleableType.prEvent_uniformSample_eq_one_iff _).mpr (fun _ => trivial)

/-- Every answer at the target admits an authenticated bad witness despite fixed-word density `1/8`. -/
theorem every_answer_bad (h : Table Unit PUnit (fun s => compiledCoin (Fin 8) (toyCoin s))) :
    AuthenticatedBad unboundRelation target h :=
  ⟨(h target, PUnit.unit), (), by
    classical
    simp only [witnessCheck, unboundRelation, toyCoin, prefixConsistent.eq_2, response, target,
      Bool.not_false, Bool.true_and, decide_true]
    erw [prefixConsistent.eq_3]
    rfl⟩

/-- The authenticated union has density one, so per-word sparsity alone cannot justify the ROM bound. -/
theorem authenticated_density_one
    (h : Table Unit PUnit (fun s => compiledCoin (Fin 8) (toyCoin s))) :
    Pr{let value ← ($ᵗ target.Challenge : ProbComp target.Challenge)}[
      AuthenticatedBad unboundRelation target (Function.update h target value)] = 1 := by
  apply (SampleableType.prEvent_uniformSample_eq_one_iff _).mpr
  exact fun _ => every_answer_bad _

/-- The missing envelope cannot be manufactured from the witness-relation fields. -/
theorem no_unbound_envelope : ¬ Nonempty (Envelope unboundRelation) := by
  rintro ⟨envelope⟩
  let h : Table Unit PUnit (fun s => compiledCoin (Fin 8) (toyCoin s)) :=
    fun k => Classical.arbitrary k.Challenge
  have bound := authenticatedBad_density unboundRelation envelope target h
  rw [authenticated_density_one] at bound
  norm_num [unboundRelation] at bound

/-- Identity commitments authenticate precisely the message fixed in the key. -/
def boundRelation : WitnessCIRelation (Com := Fin 8) toyCoin :=
  { unboundRelation with authenticate := fun key words _ => decide (words.1 = key.2.1) }

/-- The authenticated message is determined by the key before any challenge is sampled. -/
def committedWords : (key : ToyKey) → PrefixMessages (toyCoin key.1) key.2
  | ⟨_, root, .inl _⟩ => (root, PUnit.unit)
  | ⟨_, _, .inr ⟨_, impossible⟩⟩ => nomatch impossible

/-- Perfectly binding authentication supplies the exact missing bridge without a security assumption. -/
def boundEnvelope : Envelope boundRelation where
  words key _ := committedWords key
  independent _ _ _ := rfl
  dominates key _ words _ _ authenticated := by
    rcases key with ⟨statement, root, pre⟩
    cases pre with
    | inl salt =>
        change words = (root, PUnit.unit)
        apply Prod.ext
        · exact of_decide_eq_true authenticated
        · exact Subsingleton.elim _ _
    | inr pair => exact nomatch pair.2

/-- Any adaptive bounded adversary against identity commitments satisfies the expected ROM bound. -/
theorem binding_adaptive_bound
    (A : OracleComp (challengeSpec (Com := Fin 8) toyCoin) (Option (WitnessCIOutput boundRelation)))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment boundRelation A) queries) :
    Pr{let won ← (simulateQ randomOracle (experiment boundRelation A)).run' ∅}[won = true] ≤
      queries * (8 : ℝ≥0∞)⁻¹ :=
  experiment_le boundRelation boundEnvelope A queries bounded _ (fun _ => by simp only [boundRelation, unboundRelation, Erased.out_mk, le_refl])

end LeanVmSecurityTests.WitnessRandomOracle

open Lean Elab Command in
run_cmd do
  for (name, _) in (← getEnv).constants.toList do
    if name.toString.startsWith "LeanVmSecurity.Compiled.WitnessRandomOracle." ||
        name.toString.startsWith "LeanVmSecurityTests.WitnessRandomOracle." ||
        ["LeanVmSecurity.Compiled.Indexed.witnessQueryError",
         "LeanVmSecurity.Compiled.Indexed.witness_error_le",
         "LeanVmSecurity.Compiled.Indexed.witness_randomOracle_le"].contains name.toString then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.ProductionLevels
public import LeanVmSecurity.Prover.Bus.NativeBounds
public import LeanVmSecurity.Compiled.IndexedRandomOracle

/-! Certified numbers for every authored error at the production parameters: each algebraic
challenge's error is at most `2^-132`, and each WHIR column-query challenge's error is at most
`2^-104`, `2^-107`, `2^-107` or `2^-109` at initial inverse-rate exponents one to four. -/

@[expose] public section

namespace LeanVmSecurity.Compiled

open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security
open scoped ENNReal

/-- The claim-pool bound entering the first WHIR level. -/
theorem openingClaimBound_eq : Compose.openingClaimBound = 142 := by decide

/-- Every Keccak GKR challenge numerator is at most `46`. -/
theorem keccak_numerator_le (kind : Keccak.Gkr.Challenge) : kind.numerator ≤ 46 := by
  cases kind <;> simp only [Keccak.Gkr.Challenge.numerator] <;> decide

/-- Every bus-layer radix is one or two. -/
theorem layers_le (μ : ℕ) : ∀ radix ∈ GrandProduct.layers μ, radix ≤ 2 := by
  intro radix member
  simp only [GrandProduct.layers, List.mem_append, List.mem_ite_nil_right, List.mem_singleton,
    List.mem_replicate] at member
  omega

/-- A larger numerator never lowers an outer charge. -/
theorem outerError_mono (list : ℝ) {d e : ℕ} (h : d ≤ e) :
    Compose.outerError list d ≤ Compose.outerError list e := by
  unfold Compose.outerError overE
  gcongr

/-- An outer row charged at most `2^42 / |E|` times the list bound, and not a column query. -/
def OuterCharge (list : ℝ) (row : Compose.ErrorRow) : Prop :=
  row.error ≤ Compose.outerError list (2 ^ 42) ∧ ∀ level, row.challenge ≠ .whirQueries level

/-- An outer charge with a small numerator at a non-query challenge. -/
theorem outerCharge_of {list : ℝ} {challenge : Compose.Challenge} {d : ℕ} (hd : d ≤ 2 ^ 42)
    (other : ∀ level, challenge ≠ .whirQueries level) :
    OuterCharge list ⟨challenge, Compose.outerError list d⟩ :=
  ⟨outerError_mono list hd, other⟩

/-- Every bus row is an outer charge. -/
theorem busErrorRows_le (list : ℝ) : (radices : List ℕ) → (∀ radix ∈ radices, radix ≤ 2) →
    (used layer : ℕ) → ∀ row ∈ Compose.busErrorRows list radices used layer, OuterCharge list row
  | [], _, _, _ => by simp only [Compose.busErrorRows, List.not_mem_nil, false_imp_iff, implies_true]
  | radix :: rest, bounded, used, layer => by
    have hr : 2 ^ radix ≤ 2 ^ 42 :=
      (Nat.pow_le_pow_right (n := 2) (by decide) (bounded radix List.mem_cons_self)).trans (by decide)
    simp only [Compose.busErrorRows, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
      List.mem_range, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨⟨⟨outerCharge_of (by decide) nofun, fun _ _ => outerCharge_of hr nofun⟩,
      fun _ _ => outerCharge_of (by decide) nofun⟩,
      busErrorRows_le list rest (fun r m => bounded r (List.mem_cons_of_mem _ m)) _ _⟩

/-- Every outer row of a capped layout is an outer charge. -/
theorem outerErrorRows_le (prog : Semantics.Program) (layout : Layout) (valid : layout.Valid)
    (packs : ℕ) (list : ℝ) : ∀ row ∈ Compose.outerErrorRows prog layout packs list, OuterCharge list row := by
  have depth := Prover.Bus.busDepth_cap prog layout valid
  have fingerprint : 4 * 2 ^ layout.busDepth prog ≤ 2 ^ 42 :=
    calc 4 * 2 ^ layout.busDepth prog ≤ 4 * 2 ^ 40 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) depth)
      _ = 2 ^ 42 := by decide
  simp only [Compose.outerErrorRows, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
    List.mem_range, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨⟨⟨⟨outerCharge_of fingerprint nofun, busErrorRows_le list _ (layers_le _) 0 0⟩,
    outerCharge_of (by decide) nofun⟩, fun _ _ => outerCharge_of (by decide) nofun⟩,
    outerCharge_of (by decide) nofun⟩, ?_⟩, fun _ _ => outerCharge_of (by decide) nofun⟩
  intro row member
  obtain ⟨step, -, found⟩ := List.mem_filterMap.mp member
  cases step with
  | message _ => cases found
  | challenge kind =>
    cases found
    exact outerCharge_of ((keccak_numerator_le kind).trans (by decide)) nofun

/-- Every authored error of a production parameter set is at most its certified level: `2^-132`
for algebraic challenges and the rate's column-query level for column queries. -/
theorem production_errorTable_le (layout : Layout) (prog : Semantics.Program)
    (input : Semantics.PublicInput) (valid : layout.Valid) (rate : ℕ) (hrate : 1 ≤ rate ∧ rate ≤ 4)
    (hstack : 15 ≤ Instance.stackVars prog layout ∧ Instance.stackVars prog layout ≤ 28) :
    let params := Instance.parameters layout prog input valid rate hrate hstack Instance.productionChoices
    ∀ row ∈ Compose.errorTable prog layout (Instance.packs layout) params.schedule params.security
        Compose.openingClaimBound,
      row.error ≤ Instance.rowBound Instance.algebraicLevel
        (Instance.queryLevel ⟨rate - 1, by omega⟩) row.challenge := by
  intro params row member
  have levels : Instance.scheduleLevels params.schedule params.johnson =
      Instance.productionLevels ⟨rate - 1, by omega⟩ ⟨Instance.stackVars prog layout - 15, by omega⟩ :=
    Instance.productionSchedule_levels _ _ hstack hrate
  obtain ⟨whir, list, outer⟩ := Instance.productionLevels_check ⟨rate - 1, by omega⟩
    ⟨Instance.stackVars prog layout - 15, by omega⟩
  rw [← levels] at whir list outer
  rw [← openingClaimBound_eq] at whir
  rcases List.mem_append.mp member with member | member
  · obtain ⟨bound, other⟩ := outerErrorRows_le prog layout valid _ _ row member
    have charge := Instance.initialOuterError_le params.schedule params.johnson _ (2 ^ 42) le_rfl list outer
    refine bound.trans (charge.trans (le_of_eq ?_))
    cases challenge : row.challenge <;> first
      | rfl
      | exact absurd challenge (other _)
  · exact Instance.whirErrorRows_le _ _ params.schedule params.johnson _ 0 whir row member

/-- The error-table challenges of a parameter set, in challenge-rank order. -/
noncomputable def errorChallenges {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) : List Compose.Challenge :=
  (Compose.errorTable prog params.layout p params.schedule params.security Compose.openingClaimBound).map
    Compose.ErrorRow.challenge

namespace Indexed

/-- The authored challenge at a key's rank, when the rank is in range. -/
noncomputable def keyChallenge {S : Type} (family : Family S)
    (key : WitnessRandomOracle.ChallengeKey (Com := Commit.Digest) (coin family)) :
    Option Compose.Challenge :=
  (errorChallenges (family.params key.1))[prefixRank (coin family key.1) key.2]?

/-- A key draws a WHIR column-query vector. -/
def ColumnQuery {S : Type} (family : Family S)
    (key : WitnessRandomOracle.ChallengeKey (Com := Commit.Digest) (coin family)) : Prop :=
  ∃ level, keyChallenge family key = some (.whirQueries level)

/-- A bound on every error-table row by its challenge bounds the key's charge at its challenge. -/
theorem witnessQueryError_le_of_rows {S : Type} (family : Family S)
    (key : WitnessRandomOracle.ChallengeKey (Com := Commit.Digest) (coin family))
    (bound : Compose.Challenge → ℝ≥0∞)
    (rows : ∀ row ∈ Compose.errorTable family.program (family.params key.1).layout (family.packs key.1)
        (family.params key.1).schedule (family.params key.1).security Compose.openingClaimBound,
      row.error ≤ bound row.challenge) :
    witnessQueryError family key ≤ ((keyChallenge family key).map bound).getD 0 := by
  unfold witnessQueryError errorBounds keyChallenge errorChallenges
  rw [List.getElem?_map, List.getElem?_map]
  cases entry : (Compose.errorTable family.program (family.params key.1).layout (family.packs key.1)
      (family.params key.1).schedule (family.params key.1).security
      Compose.openingClaimBound)[prefixRank (coin family key.1) key.2]? with
  | none => exact le_rfl
  | some row => exact rows row (List.mem_of_getElem? entry)

end Indexed

/-- The certified error level of a production key: `2^-132` for algebraic challenges, and the
statement's column-query level for column queries. -/
noncomputable def productionLevel (prog : Semantics.Program)
    (key : WitnessRandomOracle.ChallengeKey (Com := Commit.Digest)
      (Indexed.coin (Indexed.productionFamily prog Instance.productionChoices))) : ℕ :=
  open Classical in
  if Indexed.ColumnQuery _ key then
    Instance.queryLevel ⟨key.1.val.announcement.rate - 1, by have := key.1.property.2.1; omega⟩
  else Instance.algebraicLevel

/-- Every production key's authored error is at most `2^-κ` at its certified level `κ`. -/
theorem production_witnessQueryError_le (prog : Semantics.Program)
    (key : WitnessRandomOracle.ChallengeKey (Com := Commit.Digest)
      (Indexed.coin (Indexed.productionFamily prog Instance.productionChoices))) :
    Indexed.witnessQueryError (Indexed.productionFamily prog Instance.productionChoices) key ≤
      ((2 : ℝ≥0∞) ^ productionLevel prog key)⁻¹ := by
  classical
  refine (Indexed.witnessQueryError_le_of_rows _ key _
    (production_errorTable_le key.1.val.announcement.layout prog key.1.val.publicInput
      key.1.property.1 key.1.val.announcement.rate key.1.property.2.1 key.1.property.2.2)).trans ?_
  unfold productionLevel Indexed.ColumnQuery
  cases challenge : Indexed.keyChallenge _ key with
  | none => exact zero_le
  | some c =>
    cases c <;> simp only [Option.map_some, Option.getD_some, Instance.rowBound, Option.some.injEq,
      reduceCtorEq, exists_false, Compose.Challenge.whirQueries.injEq, exists_eq', ↓reduceIte, le_refl]

end LeanVmSecurity.Compiled

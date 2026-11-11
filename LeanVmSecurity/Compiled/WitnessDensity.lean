/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.WitnessCertificate
public import LeanVmSecurity.Compiled.IndexedWitness

/-! Uniform-challenge density of every composed algebraic witness relation. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Semantics
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp StandardBcs StateRestoration
open scoped ENNReal

/-- Local schema errors are bounded by the ordered entries on every public branch. -/
def SchemaBounds : {protocol : Protocol} → (coin : PublicCoin protocol) →
    BadSchemas coin → List ENNReal → Prop
  | _, .done, _, errors => errors = []
  | _, @PublicCoin.sender _ _ _ next, schemas, errors =>
      ∀ move, SchemaBounds (next move) (schemas move) errors
  | _, @PublicCoin.oracle _ _ _ _ next, schemas, errors => SchemaBounds next schemas errors
  | _, @PublicCoin.challenge _ _ _ next, schemas, errors =>
      ∃ error rest, errors = error :: rest ∧ schemas.1.error.out ≤ error ∧ SchemaBounds next schemas.2 rest

/-- The selected rank counts precisely the verifier challenges in the strict prefix. -/
def prefixRank : {protocol : Protocol} → (coin : PublicCoin protocol) →
    Prefix PUnit (compiledCoin Commit.Digest coin) → Nat
  | _, .done, pre => nomatch pre
  | _, @PublicCoin.sender _ _ _ next, pre => prefixRank (next pre.1) pre.2
  | _, @PublicCoin.oracle _ _ _ _ next, pre => prefixRank next pre.2
  | _, @PublicCoin.challenge _ _ _ next, pre => match pre with
      | .inl _ => 0
      | .inr (_, pre) => prefixRank next pre + 1

/-- Every selected key has an authored row, and its local error is bounded by that row. -/
theorem SchemaBounds.at {protocol : Protocol} (coin : PublicCoin protocol)
    (schemas : BadSchemas coin) (errors : List ENNReal) (bounds : SchemaBounds coin schemas errors)
    (pre : Prefix PUnit (compiledCoin Commit.Digest coin)) :
    prefixRank coin pre < errors.length ∧
      (schemaAt coin schemas pre).error.out ≤ errors[prefixRank coin pre]?.getD 0 := by
  induction coin generalizing errors with
  | done => exact nomatch pre
  | sender next ih => exact ih pre.1 (schemas pre.1) errors (bounds pre.1) pre.2
  | oracle next ih => exact ih schemas errors bounds pre.2
  | challenge next ih =>
    obtain ⟨error, rest, rfl, head, tail⟩ := bounds
    cases pre with
    | inl _ => exact ⟨Nat.zero_lt_succ _, head⟩
    | inr pair =>
      have result := ih schemas.2 rest tail pair.2
      exact ⟨Nat.succ_lt_succ result.1, result.2⟩

/-- Sequential structural composition concatenates the ordered schema bounds. -/
theorem SchemaBounds.append {first second : Protocol} (presentation : Presentation first)
    (suffix : Presentation second) (valid : presentation.Structural)
    (schemas : BadSchemas presentation.coin) (after : BadSchemas suffix.coin)
    (beforeErrors afterErrors : List ENNReal)
    (head : SchemaBounds presentation.coin schemas beforeErrors)
    (tail : SchemaBounds suffix.coin after afterErrors) :
    SchemaBounds (presentation.append suffix).coin
      (Presentation.appendSchemas suffix after presentation valid schemas) (beforeErrors ++ afterErrors) := by
  induction presentation generalizing beforeErrors with
  | refine wire projection ih => exact valid.elim
  | done => subst beforeErrors; exact tail
  | sender encode next ih => exact fun move => ih move (valid move) (schemas move) beforeErrors (head move)
  | reveal encode next ih => exact fun word => ih valid (schemas word) beforeErrors (head word)
  | merkle layout next ih => exact ih valid schemas beforeErrors head
  | announce encode check next ih => exact fun move => ih move (valid move) (schemas move) beforeErrors (head move)
  | grind bits next ih => exact fun nonce => ih valid (schemas nonce) beforeErrors (head nonce)
  | challenge move shape draw next ih =>
    obtain ⟨error, rest, rfl, bound, later⟩ := head
    exact ⟨error, rest ++ afterErrors, rfl, bound, ih valid schemas.2 rest later⟩

/-- Candidate unions multiply every authored local bound by the same certified real list bound. -/
theorem SchemaBounds.listUnion {protocol : Protocol} (coin : PublicCoin protocol)
    (schemas : BadSchemas coin) (errors : List ENNReal) (bounds : SchemaBounds coin schemas errors)
    (bound : Erased ℝ) :
    SchemaBounds coin (BadSchemas.listUnion bound coin schemas)
      (errors.map fun error => ENNReal.ofReal bound.out * error) := by
  induction coin generalizing errors with
  | done => subst errors; rfl
  | sender next ih => exact fun move => ih move (schemas move) errors (bounds move)
  | oracle next ih => exact ih schemas errors bounds
  | challenge next ih =>
    obtain ⟨error, rest, rfl, head, tail⟩ := bounds
    exact ⟨_, _, rfl, by simpa only [BadSchemas.listUnion, BadSchema.listUnion, Erased.out_mk] using
      (mul_le_mul' (le_rfl : ENNReal.ofReal bound.out ≤ ENNReal.ofReal bound.out) head), ih schemas.2 rest tail⟩

/-- Normalized parent rounds retain their degree bounds before the common suffix. -/
theorem grandRound_schemaBounds (prog : Program) (radix : Nat) {tail : Protocol}
    (suffix : Presentation tail) (schemas : BadSchemas suffix.coin) (errors : List ENNReal)
    (bound : SchemaBounds suffix.coin schemas errors) (rounds : Nat) :
    SchemaBounds (grandRounds (2 ^ radix) suffix rounds).coin
      (grandRoundSchemas prog radix suffix schemas rounds)
      (List.replicate rounds (overE (2 ^ radix)) ++ errors) := by
  induction rounds with
  | zero => exact bound
  | succ rounds ih => exact fun _ => ⟨_, _, rfl, by change (normalizedSchema prog radix).error.out ≤ _; simp only [normalizedSchema, Erased.out_mk, le_refl], ih⟩

/-- Child interpolation rounds retain their affine error before the common suffix. -/
theorem interpolation_schemaBounds (prog : Program) {tail : Protocol}
    (suffix : Presentation tail) (schemas : BadSchemas suffix.coin) (errors : List ENNReal)
    (bound : SchemaBounds suffix.coin schemas errors) (rounds : Nat) :
    SchemaBounds (interpolation suffix rounds).coin
      (interpolationSchemas prog suffix schemas rounds)
      (List.replicate rounds (overE 1) ++ errors) := by
  induction rounds with
  | zero => exact bound
  | succ rounds ih => exact ⟨_, _, rfl, by change (interpolationSchema prog).error.out ≤ _; simp only [interpolationSchema, Erased.out_mk, le_refl], ih⟩

/-- Product-tree schemas follow the authored bus-layer error rows. -/
theorem grandProduct_schemaBounds (prog : Program) {tail : Protocol}
    (suffix : Presentation tail) (schemas : BadSchemas suffix.coin) (errors : List ENNReal)
    (bound : SchemaBounds suffix.coin schemas errors) (steps : List Nat) (used layer : Nat) :
    SchemaBounds (grandProduct suffix steps used).coin
      (grandProductSchemas prog suffix schemas steps used)
      ((Compose.busErrorRows 1 steps used layer).map Compose.ErrorRow.error ++ errors) := by
  induction steps generalizing used layer with
  | nil => exact bound
  | cons radix rest ih =>
    have later := interpolation_schemaBounds prog _ _ _ (ih (used + radix) (layer + 1)) radix
    have parent := grandRound_schemaBounds prog radix (grandChild (grandProduct suffix rest (used + radix)) radix)
      (fun _ => interpolationSchemas prog _ (grandProductSchemas prog suffix schemas rest (used + radix)) radix)
      _ (fun _ => later) used
    refine ⟨overE 2, List.replicate used (overE (2 ^ radix)) ++
      (List.replicate radix (overE 1) ++ ((Compose.busErrorRows 1 rest (used + radix) (layer + 1)).map Compose.ErrorRow.error ++ errors)), ?_, by change combinerSchema.error.out ≤ _; simp only [combinerSchema, Erased.out_mk, le_refl], ?_⟩
    · simp only [Compose.busErrorRows, Compose.outerError, ENNReal.ofReal_one, one_mul,
        List.map_append, List.map_cons, List.map_map, Function.comp_def,
        List.map_const', List.length_range, List.cons_append, List.nil_append, List.append_assoc]
    · exact parent

/-- Every shared-table cubic draw has the authored degree-three bound. -/
theorem sharedTable_schemaBounds {prog : Program} {layout : Layout} {M p : Nat}
    (stack : Compose.StackLayout prog layout M p) (rounds : Nat) :
    SchemaBounds (tableRounds rounds).coin (sharedTableRoundSchemas stack rounds)
      (List.replicate rounds (overE 3)) := by
  induction rounds with
  | zero => exact fun _ => rfl
  | succ rounds ih => exact fun _ => ⟨_, _, rfl, by simp only [sharedTableRoundSchemas, sharedTableSchema, Erased.out_mk, le_refl], ih⟩

/-- All six physical ring-switch stages have their authored affine bound. -/
theorem ring_schemaBounds (rounds used : Nat) :
    SchemaBounds (ringPresentation rounds).coin (physicalRingSchemas rounds used)
      (List.replicate rounds (overE 1)) := by
  induction rounds generalizing used with
  | zero => rfl
  | succ rounds ih => exact ⟨_, _, rfl, le_of_eq (by change (RingSwitch.ringSchema (2 ^ (5 - used))).error.out = _; simp only [RingSwitch.ringSchema, Erased.out_mk, overE, Nat.cast_one]; congr; exact Subsingleton.elim _ _), ih (used + 1)⟩

/-- Each scalar Keccak draw retains the numerator of its authored challenge kind. -/
theorem gkr_schemaBounds (packs : Nat) (steps : List Keccak.Gkr.WireStep) :
    SchemaBounds (gkrPresentation steps).coin (gkrSchemas packs steps)
      ((steps.filterMap fun
        | .message _ => none
        | .challenge kind => some (overE kind.numerator))) := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | message count =>
      change ∀ _ : Fin count → E, SchemaBounds (gkrPresentation rest).coin (gkrSchemas packs rest) _
      exact fun _ => ih
    | challenge kind =>
      change ∃ error errors, (overE kind.numerator :: _) = error :: errors ∧
        (Keccak.Gkr.gkrSchema packs kind).error.out ≤ error ∧
          SchemaBounds (gkrPresentation rest).coin (gkrSchemas packs rest) errors
      exact ⟨_, _, rfl, by simp only [Keccak.Gkr.gkrSchema, Erased.out_mk, le_refl], ih⟩

/-- Fold rounds keep the encoded fold error before any bounded suffix. -/
theorem folds_schemaBounds {vars : Nat} (enc : Whir.Encoding K vars) (ι : K →+* E)
    (sec : Erased Whir.LevelSecurity) (contract : Whir.EncodingContract enc ι) (valid : sec.out.Valid enc)
    (decoders : (lanes : Nat) → Whir.ListDecoder (E := E) enc lanes)
    (correct : ∀ lanes, (decoders lanes).Correct ι (Whir.radius enc sec.out) (Whir.listBound enc sec.out))
    {rest : Protocol} {suffix : Presentation rest} {coin : PublicCoin rest} {schemas : BadSchemas coin}
    (after : NormalizedSchemas suffix coin schemas) (errors : List ENNReal)
    (bound : SchemaBounds suffix.coin after.schemas errors)
    (error : ENNReal) (fold : Whir.foldError (E := E) enc sec.out ≤ error) : (lanes : Nat) →
    SchemaBounds (whirRounds suffix lanes).coin
      (normalizedFolds enc ι sec contract valid decoders correct after lanes).schemas
      (List.replicate lanes error ++ errors)
  | 0 => bound
  | lanes + 1 => fun _ => ⟨_, _, rfl,
      by show (Whir.foldSchema (lanes := lanes) enc ι sec contract valid decoders correct).error.out ≤ _
         simpa only [Whir.foldSchema, Erased.out_mk] using fold,
      folds_schemaBounds enc ι sec contract valid decoders correct after errors bound error fold lanes⟩

/-- Closing rounds are quadratic root events. -/
theorem closing_schemaBounds (n columns queries : Nat) : (count : Nat) →
    SchemaBounds (whirRounds .done count).coin (normalizedClosing n columns queries count).schemas
      (List.replicate count (overE 2))
  | 0 => rfl
  | count + 1 => fun _ => ⟨_, _, rfl,
      by show (Whir.closingSchema (E := E) n columns queries count).error.out ≤ _
         simp only [Whir.closingSchema, Erased.out_mk, overE, Nat.cast_ofNat, le_refl],
      closing_schemaBounds n columns queries count⟩

/-- Every WHIR draw keeps its Annex B error, including the `(1 - γ)^t` column-query error. -/
theorem whir_schemaBounds (ι : K →+* E) : {n : Nat} → (s : Whir.Schedule K n) →
    (sec : Erased (Whir.SecurityParameters s)) → (decoders : Whir.DecoderFamily (E := E) s) →
    (correct : Whir.DecoderFamily.Correct ι s decoders sec.out) → (valid : s.Valid ι sec.out) →
    (count level : Nat) →
    SchemaBounds (whirWirePresentation s).coin (normalizedWhir ι s sec decoders correct valid count).schemas
      ((Compose.whirErrorRows s sec.out count level).map Compose.ErrorRow.error)
  | _, .last lanes tail enc queries, sec, decoders, correct, valid, count, level => by
    simp only [Compose.whirErrorRows, List.map_append, List.map_cons, List.map_map,
      Function.comp_def, List.map_const', List.length_range, List.cons_append,
      List.nil_append, List.append_assoc]
    simp only [normalizedWhir, NormalizedSchemas.challenge, id_eq]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · simp only [Whir.batchSchema, Erased.out_mk, le_refl]
    refine folds_schemaBounds _ _ _ _ _ _ _ _ _ ?_ _ le_rfl lanes
    exact fun _ _ _ => ⟨_, _, rfl,
      by show (Whir.lastQuerySchema queries enc ι sec valid.2.1 (decoders 0) (correct 0)).error.out ≤ _
         simp only [Whir.lastQuerySchema, Erased.out_mk, le_refl],
      ⟨_, _, rfl,
        by show (Whir.finalBatchSchema (E := E) tail (2 ^ (tail + enc.rate)) queries).error.out ≤ _
           simp only [Whir.finalBatchSchema, Erased.out_mk, overE, le_refl],
        closing_schemaBounds _ _ _ tail⟩⟩
  | _, .more lanes enc queries rest, sec, decoders, correct, valid, count, level => by
    simp only [Compose.whirErrorRows, List.map_append, List.map_cons, List.map_map,
      Function.comp_def, List.map_const', List.length_range, List.cons_append,
      List.nil_append, List.append_assoc]
    simp only [normalizedWhir, NormalizedSchemas.challenge, id_eq]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · simp only [Whir.batchSchema, Erased.out_mk, le_refl]
    refine folds_schemaBounds _ _ _ _ _ _ _ _ _ ?_ _ (by simp only [Erased.out_mk, le_refl]) lanes
    refine fun _ => ⟨_, _, rfl, ?_, fun _ _ _ => ⟨_, _, rfl, ?_, ?_⟩⟩
    · show (Whir.enteringOodSchema ι rest (Erased.mk sec.out.2) decoders.2
        (by simpa only [Erased.out_mk] using correct.2)
        (by simpa only [Erased.out_mk] using valid.2.2.2.2)).error.out ≤ _
      cases rest <;> simp only [Whir.enteringOodSchema, Whir.oodSchema, Whir.enteringOodError,
        Erased.out_mk, le_refl]
    · show (Whir.boundaryQuerySchema queries enc ι (Erased.mk sec.out.1)
        (by simpa only [Erased.out_mk] using valid.2.1) (decoders.1 0)
        (by simpa only [Erased.out_mk] using correct.1 0) rest (Erased.mk sec.out.2) decoders.2
        (by simpa only [Erased.out_mk] using correct.2)).error.out ≤ _
      simp only [Whir.boundaryQuerySchema, Erased.out_mk, le_refl]
    · have recursive := whir_schemaBounds ι rest (Erased.mk sec.out.2) decoders.2
        (by simpa only [Erased.out_mk] using correct.2)
        (by simpa only [Erased.out_mk] using valid.2.2.2.2) (queries + 2) (level + 1)
      exact (congrArg (fun sec => SchemaBounds _ _
        ((Compose.whirErrorRows rest sec (queries + 2) (level + 1)).map Compose.ErrorRow.error))
        (Erased.out_mk sec.out.2)).mp recursive

/-- The opening's draws keep the WHIR rows of the error table. -/
theorem opening_schemaBounds {prog : Program} {input : PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) :
    SchemaBounds (whirPresentation params.schedule).coin (composedOpeningSchemas params)
      ((Compose.whirErrorRows params.schedule params.security Compose.openingClaimBound 0).map
        Compose.ErrorRow.error) :=
  by
    have bound := whir_schemaBounds (algebraMap K E) params.schedule (Erased.mk params.security)
      params.decoders (by simpa only [Erased.out_mk, Compose.Parameters.security] using params.familyCorrect)
      (by simpa only [Erased.out_mk, Compose.Parameters.security] using params.valid)
      Compose.openingClaimBound 0
    exact (congrArg (fun sec => SchemaBounds (whirPresentation params.schedule).coin
      (composedOpeningSchemas params)
      ((Compose.whirErrorRows params.schedule sec Compose.openingClaimBound 0).map
        Compose.ErrorRow.error)) (Erased.out_mk params.security)).mp bound

/-- The bus fingerprint and every product-tree draw keep their authored degree bounds. -/
theorem bus_schemaBounds (prog : Program) (layout : Layout) :
    SchemaBounds (busPresentation prog layout).coin (busSchemas prog layout)
      (overE (4 * 2 ^ layout.busDepth prog) ::
        (Compose.busErrorRows 1 (GrandProduct.layers (layout.busDepth prog)) 0 0).map
          Compose.ErrorRow.error) := by
  refine ⟨_, _, rfl, by simp only [busSchemas, busFingerprintSchema, Erased.out_mk, le_refl], fun _ => ?_⟩
  have bound := grandProduct_schemaBounds prog
    (.sender (fun values : BoundaryValues => fieldEvents fun i : Fin 5 =>
      values (![BoundaryColumn.memory 0, .memory 1, .memory 2, .memoryFinalize,
        .bytecodeFinalize] i)) (fun _ => .done))
    (fun _ => PUnit.unit) [] (fun _ => rfl) (GrandProduct.layers (layout.busDepth prog)) 0 0
  rw [List.append_nil] at bound
  exact bound

/-- The debt-polynomial draw and every shared cubic round keep their degree bounds. -/
theorem table_schemaBounds {prog : Program} {layout : Layout} {M p : Nat}
    (stack : Compose.StackLayout prog layout M p) :
    SchemaBounds (tablePresentation layout).coin (sharedTableSchemas stack)
      (overE (constraintCount + 2) :: List.replicate layout.maxHeight (overE 3)) :=
  ⟨_, _, rfl, by simp only [sharedTableSchemas, summandSchema, Erased.out_mk, overE, le_refl],
    sharedTable_schemaBounds stack layout.maxHeight⟩

/-- The public-input root family is affine. -/
theorem public_schemaBounds : SchemaBounds publicInputPresentation.coin physicalPublicSchemas [overE 1] :=
  ⟨_, _, rfl, by simp only [physicalPublicSchemas, rootFamilySchema, Erased.out_mk, overE, le_refl], rfl⟩

/-- The authored per-draw degree bounds of the outer protocol, before the initial list union. -/
noncomputable def outerDegreeErrors (prog : Program) (layout : Layout) (packs : Nat) : List ENNReal :=
  (overE (4 * 2 ^ layout.busDepth prog) ::
    (Compose.busErrorRows 1 (GrandProduct.layers (layout.busDepth prog)) 0 0).map Compose.ErrorRow.error) ++
  (overE (constraintCount + 2) :: List.replicate layout.maxHeight (overE 3)) ++
  [overE 1] ++
  ((Compose.gkrSteps packs).filterMap fun
    | .message _ => none
    | .challenge kind => some (overE kind.numerator)) ++
  List.replicate 6 (overE 1)

/-- Every outer draw keeps its component's degree bound, in protocol order. -/
theorem outer_schemaBounds {prog : Program} {layout : Layout} {M p : Nat}
    (stack : Compose.StackLayout prog layout M p) :
    SchemaBounds (outerPresentation prog layout p).coin (outerSchemas stack) (outerDegreeErrors prog layout p) :=
  SchemaBounds.append _ _ _ _ _ _ _
    (SchemaBounds.append _ _ _ _ _ _ _
      (SchemaBounds.append _ _ _ _ _ _ _
        (SchemaBounds.append _ _ _ _ _ _ _ (bus_schemaBounds prog layout) (table_schemaBounds stack))
        public_schemaBounds)
      (gkr_schemaBounds p (Compose.gkrSteps p)))
    (ring_schemaBounds 6 0)

/-- The list-unioned outer degree bounds are exactly the outer rows of the error table. -/
theorem outerErrorRows_map (prog : Program) (layout : Layout) (packs : Nat) (initialList : ℝ) :
    (Compose.outerErrorRows prog layout packs initialList).map Compose.ErrorRow.error =
      (outerDegreeErrors prog layout packs).map fun error => ENNReal.ofReal initialList * error := by
  have bus : ∀ steps used layer,
      (Compose.busErrorRows initialList steps used layer).map Compose.ErrorRow.error =
        ((Compose.busErrorRows 1 steps used layer).map Compose.ErrorRow.error).map
          fun error => ENNReal.ofReal initialList * error := by
    intro steps
    induction steps with
    | nil => intro _ _; rfl
    | cons radix rest ih =>
      intro used layer
      simp only [Compose.busErrorRows, List.map_append, List.map_cons, List.map_nil, List.map_map,
        Function.comp_def, Compose.outerError, ENNReal.ofReal_one, one_mul, ih]
  simp only [Compose.outerErrorRows, outerDegreeErrors, Compose.gkrSteps, List.map_append, List.map_cons,
    List.map_map, Function.comp_def, Compose.outerError, bus, List.map_replicate,
    List.map_filterMap, List.cons_append, List.nil_append, List.append_assoc,
    List.map_const', List.length_range]
  congr! with step
  cases step <;> rfl

/-- The error-table entries of a parameter set, in challenge-rank order. -/
noncomputable def errorBounds {prog : Program} {input : PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) : List ENNReal :=
  (Compose.errorTable prog params.layout p params.schedule params.security Compose.openingClaimBound).map
    Compose.ErrorRow.error

/-- The composed classifier's draws are bounded by the authored error table, in rank order. -/
theorem composed_schemaBounds {prog : Program} {input : PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p) :
    SchemaBounds (presentation params).coin (composedSchemas params) (errorBounds params) := by
  intro _
  rw [errorBounds, Compose.errorTable, List.map_append, outerErrorRows_map]
  have outer := SchemaBounds.listUnion _ _ _ (outer_schemaBounds params.stack)
    (Erased.mk (Compose.initialListBound params.schedule params.security))
  rw [Erased.out_mk] at outer
  exact SchemaBounds.append _ _ _ _ _ _ _ outer (opening_schemaBounds params)

namespace Indexed

/-- For every key of the composed refinement and every masked prefix, the uniform-challenge
density of the bad event is at most the error-table entry of the key's challenge rank. -/
theorem witness_density {S : Type} (family : Family S)
    (key : Key S PUnit (fun s => compiledCoin Commit.Digest (coin family s)))
    (words : PrefixMessages (coin family key.1) key.2) :
    prefixRank (coin family key.1) key.2 < (errorBounds (family.params key.1)).length ∧
      Pr{let α ← ($ᵗ key.Challenge : ProbComp key.Challenge)}[(witnessRefinement family).Bad key words α] ≤
        (errorBounds (family.params key.1))[prefixRank (coin family key.1) key.2]?.getD 0 := by
  have bounds := SchemaBounds.at (coin family key.1) (composedSchemas (family.params key.1))
    _ (composed_schemaBounds (family.params key.1)) key.2
  exact ⟨bounds.1, ((witnessRefinement family).bad_bound key words).trans bounds.2⟩

end Indexed

end LeanVmSecurity.Compiled

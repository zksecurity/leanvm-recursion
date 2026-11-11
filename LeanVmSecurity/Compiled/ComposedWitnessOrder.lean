/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.WhirProductionOrder
public import LeanVmSecurity.Compiled.AppendWitnessOrder

/-! Revealing orders for the composed outer candidate union and opening. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Semantics
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- Erased escape-containment transport preserves the supplied annotation order. -/
def TransportOrdered {protocol : Protocol} (coin : PublicCoin protocol)
    (schemas : BadSchemas coin) (orders : MessageOrders coin) : Prop :=
  ∀ (left right left' right' : Erased ((state : KnowledgeState.{0}) × RoundExtractor protocol.tree state))
    (leftSubset : LocalEscapeSubset left.out.2 left'.out.2)
    (rightSubset : LocalEscapeSubset right.out.2 right'.out.2)
    (small : BadAnnotation coin schemas left.out.2) (large : BadAnnotation coin schemas right.out.2),
    BadAnnotation.Ordered coin schemas orders left.out.2 right.out.2 small large →
      BadAnnotation.Ordered coin schemas orders left'.out.2 right'.out.2
        (transportAnnotationErased coin schemas left left' leftSubset small)
        (transportAnnotationErased coin schemas right right' rightSubset large)

/-- The erased transport invariant applies to ordinary extractor-indexed annotations. -/
theorem TransportOrdered.apply {protocol : Protocol} (coin : PublicCoin protocol)
    (schemas : BadSchemas coin) (orders : MessageOrders coin) (preserves : TransportOrdered coin schemas orders)
    {leftState rightState leftTarget rightTarget : KnowledgeState.{0}}
    (left : RoundExtractor protocol.tree leftState) (right : RoundExtractor protocol.tree rightState)
    (left' : RoundExtractor protocol.tree leftTarget) (right' : RoundExtractor protocol.tree rightTarget)
    (leftSubset : LocalEscapeSubset left left') (rightSubset : LocalEscapeSubset right right')
    (small : BadAnnotation coin schemas left) (large : BadAnnotation coin schemas right)
    (ordered : BadAnnotation.Ordered coin schemas orders left right small large) :
    BadAnnotation.Ordered coin schemas orders left' right'
      (transportAnnotation coin schemas left left' leftSubset small)
      (transportAnnotation coin schemas right right' rightSubset large) := by
  let l : Erased ((state : KnowledgeState.{0}) × RoundExtractor protocol.tree state) := Erased.mk ⟨leftState, left⟩
  let r : Erased ((state : KnowledgeState.{0}) × RoundExtractor protocol.tree state) := Erased.mk ⟨rightState, right⟩
  let l' : Erased ((state : KnowledgeState.{0}) × RoundExtractor protocol.tree state) := Erased.mk ⟨leftTarget, left'⟩
  let r' : Erased ((state : KnowledgeState.{0}) × RoundExtractor protocol.tree state) := Erased.mk ⟨rightTarget, right'⟩
  have indexed := BadAnnotation.Ordered.cast coin schemas orders ⟨leftState, left⟩ ⟨rightState, right⟩
    l.out r.out (Erased.out_mk _).symm (Erased.out_mk _).symm small large ordered
  have result := preserves l r l' r'
    (by dsimp only [l, l']; rw [Erased.out_mk, Erased.out_mk]; exact leftSubset)
    (by dsimp only [r, r']; rw [Erased.out_mk, Erased.out_mk]; exact rightSubset) _ _ indexed
  exact BadAnnotation.Ordered.cast coin schemas orders l'.out r'.out ⟨leftTarget, left'⟩ ⟨rightTarget, right'⟩
    (Erased.out_mk _) (Erased.out_mk _) _ _ result

/-- Local escape containment changes proof fields but preserves every runtime schema input order. -/
theorem transport_ordered {protocol : Protocol} (coin : PublicCoin protocol)
    (schemas : BadSchemas coin) (orders : MessageOrders coin) : TransportOrdered coin schemas orders := by
  induction coin with
  | done => intro left right left' right' leftSubset rightSubset small large ordered; trivial
  | sender next ih =>
      intro left right left' right' leftSubset rightSubset small large ordered move
      exact TransportOrdered.apply _ _ _ (ih move _ _) _ _ _ _ (leftSubset.2 move) (rightSubset.2 move)
        (small move) (large move) (ordered move)
  | oracle next ih =>
      intro left right left' right' leftSubset rightSubset small large ordered a b words
      exact TransportOrdered.apply _ _ _ (ih _ _) _ _ _ _ (leftSubset.2 a) (rightSubset.2 b)
        (small a) (large b) (ordered a b words)
  | challenge next ih =>
      intro left right left' right' leftSubset rightSubset small large ordered
      refine ⟨ordered.1, fun r => ?_⟩
      exact TransportOrdered.apply _ _ _ (ih _ _) _ _ _ _ (leftSubset.2 r) (rightSubset.2 r)
        (small.2.2 r) (large.2.2 r) (ordered.2 r)

/-- Sequential schema composition preserves reflexivity of local input orders. -/
theorem Presentation.append_reflexive {first second : Protocol}
    (presentation : Presentation first) (suffix : Presentation second) (valid : presentation.Structural)
    (schemas : BadSchemas presentation.coin) (suffixSchemas : BadSchemas suffix.coin)
    (head : BadSchemas.Reflexive presentation.coin schemas)
    (tail : BadSchemas.Reflexive suffix.coin suffixSchemas) :
    BadSchemas.Reflexive (presentation.append suffix).coin
      (Presentation.appendSchemas suffix suffixSchemas presentation valid schemas) := by
  induction presentation with
  | refine => exact valid.elim
  | done => exact tail
  | sender encode next ih => exact fun move => ih move (valid move) (schemas move) (head move)
  | reveal encode next ih => exact fun word => ih valid (schemas word) (head word)
  | merkle layout next ih => exact ih valid schemas head
  | announce encode check next ih => exact fun move => ih move (valid move) (schemas move) (head move)
  | grind bits next ih => exact fun nonce => ih valid (schemas nonce) (head nonce)
  | challenge move shape draw next ih => exact ⟨head.1, ih valid schemas.2 head.2⟩

/-- Normalized product rounds use equality as their local input order. -/
theorem grandRoundSchemas_reflexive (prog : Program) (lanes : ℕ) {tail : Protocol}
    (suffix : Presentation tail) (schemas : BadSchemas suffix.coin)
    (reflexive : BadSchemas.Reflexive suffix.coin schemas) (count : ℕ) :
    BadSchemas.Reflexive (grandRounds (2 ^ lanes) suffix count).coin
      (grandRoundSchemas prog lanes suffix schemas count) := by
  induction count with
  | zero => exact reflexive
  | succ count ih => exact fun _ => ⟨fun _ => rfl, ih⟩

/-- Interpolation schemas preserve the reflexive suffix order. -/
theorem interpolationSchemas_reflexive (prog : Program) {tail : Protocol}
    (suffix : Presentation tail) (schemas : BadSchemas suffix.coin)
    (reflexive : BadSchemas.Reflexive suffix.coin schemas) (count : ℕ) :
    BadSchemas.Reflexive (interpolation suffix count).coin (interpolationSchemas prog suffix schemas count) := by
  induction count with
  | zero => exact reflexive
  | succ count ih => exact ⟨fun _ => rfl, ih⟩

/-- Every product-tree layer preserves reflexivity across its three kinds of algebraic check. -/
theorem grandProductSchemas_reflexive (prog : Program) {tail : Protocol}
    (suffix : Presentation tail) (schemas : BadSchemas suffix.coin)
    (reflexive : BadSchemas.Reflexive suffix.coin schemas) (steps : List ℕ) (used : ℕ) :
    BadSchemas.Reflexive (grandProduct suffix steps used).coin (grandProductSchemas prog suffix schemas steps used) := by
  induction steps generalizing used with
  | nil => exact reflexive
  | cons lanes steps ih =>
      refine ⟨fun _ => rfl, ?_⟩
      apply grandRoundSchemas_reflexive
      intro children
      exact interpolationSchemas_reflexive prog _ _ (ih (used + lanes)) lanes

/-- Bus fingerprinting and product-tree checks compare identical fixed-candidate data reflexively. -/
theorem busSchemas_reflexive (prog : Program) (layout : Layout) :
    BadSchemas.Reflexive (busPresentation prog layout).coin (busSchemas prog layout) :=
  ⟨fun _ => rfl, fun _ => grandProductSchemas_reflexive prog _ _ (fun _ => True.intro) _ _⟩

/-- Shared-table scalar and rider checks have reflexive fixed-candidate inputs. -/
theorem sharedTableSchemas_reflexive {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) :
    BadSchemas.Reflexive (tablePresentation layout).coin (sharedTableSchemas stack) := by
  refine ⟨fun _ => rfl, ?_⟩
  have rounds (count : ℕ) : BadSchemas.Reflexive (tableRounds count).coin (sharedTableRoundSchemas stack count) := by
    induction count with
    | zero => exact fun _ => True.intro
    | succ count ih => exact fun _ => ⟨fun _ => rfl, ih⟩
  exact rounds layout.maxHeight

/-- Every normalized Keccak check compares its fixed-candidate discrepancy input reflexively. -/
theorem gkrSchemas_reflexive (p : ℕ) (steps : List Keccak.Gkr.WireStep) :
    BadSchemas.Reflexive (gkrPresentation steps).coin (gkrSchemas p steps) := by
  induction steps with
  | nil => trivial
  | cons step steps ih =>
      cases step with
      | message n =>
          exact fun _ => ih
      | challenge kind =>
          exact ⟨fun _ => rfl, ih⟩

/-- Ring-switching schemas retain equality of fixed-candidate affine families. -/
theorem physicalRingSchemas_reflexive (count used : ℕ) :
    BadSchemas.Reflexive (ringPresentation count).coin (physicalRingSchemas count used) := by
  induction count generalizing used with
  | zero => trivial
  | succ count ih => exact ⟨fun _ => rfl, ih (used + 1)⟩

/-- The complete outer schema tree has reflexive input orders for each retained candidate. -/
theorem outerSchemas_reflexive {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : Compose.StackLayout prog layout M p) :
    BadSchemas.Reflexive (outerPresentation prog layout p).coin (outerSchemas stack) := by
  apply Presentation.append_reflexive
  · apply Presentation.append_reflexive
    · apply Presentation.append_reflexive
      · apply Presentation.append_reflexive
        · exact busSchemas_reflexive prog layout
        · exact sharedTableSchemas_reflexive stack
      · exact ⟨fun _ => rfl, True.intro⟩
    · exact gkrSchemas_reflexive p (Compose.gkrSteps p)
  · exact physicalRingSchemas_reflexive 6 0

/-- Decoder correctness lifts the schedule-indexed column order to candidate-list inclusion. -/
theorem initialCandidates_ordered {n : ℕ} (s : Whir.Schedule K n) (sec : Whir.SecurityParameters s)
    (decoder : Whir.InitialDecoder s) (correct : Whir.InitialDecoder.Correct decoder sec)
    (small large : Whir.oracleMessage K s) (masks : WhirOrder.oracleOrder s small large) :
    ∀ candidate ∈ initialCandidates s decoder small, candidate ∈ initialCandidates s decoder large := by
  apply initialCandidates_mono s sec decoder correct small large
  cases s <;> exact masks

/-- The initial decoder union keeps every retained fixed-candidate outer annotation. -/
theorem liftedOuterAnnotation_ordered {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (small large : Whir.oracleMessage K params.schedule) (masks : WhirOrder.oracleOrder params.schedule small large) :
    BadAnnotation.Ordered (outerPresentation prog params.layout p).coin (liftedOuterSchemas params)
      (MessageOrders.equality (outerPresentation prog params.layout p).coin) _ _
      (liftedOuterAnnotation params small) (liftedOuterAnnotation params large) := by
  apply TransportOrdered.apply
  · exact transport_ordered _ _ _
  · apply Presentation.localEscapeSubset
    apply rebase_localEscapeSubset
    rintro ⟨fixed, witness⟩ ⟨member, bound, good⟩
    exact ⟨bound ▸ member, good⟩
  · apply Presentation.localEscapeSubset
    apply rebase_localEscapeSubset
    rintro ⟨fixed, witness⟩ ⟨member, bound, good⟩
    exact ⟨bound ▸ member, good⟩
  · have union := BadAnnotation.Ordered.listUnion
      (initialCandidates params.schedule params.decoder small) (initialCandidates params.schedule params.decoder large)
      (Erased.mk (Compose.initialListBound params.schedule params.security))
      (by simpa only [Erased.out_mk] using initialCandidates_length_le params small)
      (by simpa only [Erased.out_mk] using initialCandidates_length_le params large)
      (initialCandidates_ordered params.schedule params.security params.decoder params.correct small large masks)
      (outerPresentation prog params.layout p).coin (outerSchemas params.stack)
      (MessageOrders.equality (outerPresentation prog params.layout p).coin)
      (fun i => (outerPresentation prog params.layout p).extractor ((Compose.outerMaps params.stack input).extractor i))
      (fun i => (outerPresentation prog params.layout p).extractor ((Compose.outerMaps params.stack input).extractor i))
      (outerAnnotation params.stack input) (outerAnnotation params.stack input)
      (fun i _ => BadAnnotation.Ordered.refl _ _ (outerSchemas_reflexive params.stack) _ _)
    convert union using 1
    all_goals first
      | rfl
      | exact (cast_heq _ _).trans (cast_heq _ _)
      | (rw [initialCandidates_toFinset]; exact Presentation.extractor_listLift _
          (outerPresentation_structural _ _ _) _ _)
      | simp only [initialCandidates_toFinset]

/-- Rebased opening escapes are contained in the framed WHIR extractor's escapes. -/
theorem openingRebase_subset {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) (word : Whir.oracleMessage K params.schedule)
    (path : (Compose.outerProtocol prog params.layout p).tree.ExecutionPath) :
    LocalEscapeSubset
      ((whirPresentation params.schedule).extractor
        (Compose.framedWhirExtractor params word ((Compose.outerMaps params.stack input).output path)))
      ((whirPresentation params.schedule).extractor (Compose.openingRoundExtractor params word path)) := by
  apply Presentation.localEscapeSubset
  apply rebase_localEscapeSubset
  intro q known
  apply (outerTerminalMap_holds params word path _).mpr
  rw [Equiv.apply_symm_apply]
  refine ⟨((Compose.candidates_mem_iff params.schedule params.security params.decoder params.correct word _ q).mp known.2).1,
    rfl, ?_⟩
  have endpoint := Compose.outer_endpoint_iff params.stack input
    ((Compose.outerMaps params.stack input).output path) q
  change (Compose.outerReduction params.stack input).maps.relation
    ((Compose.outerMaps params.stack input).output path) q ↔ _ at endpoint
  rw [← Compose.outerMaps_eq] at endpoint
  exact endpoint.mpr
    ⟨known.1, ((Compose.candidates_mem_iff params.schedule params.security params.decoder params.correct word _ q).mp known.2).2⟩

/-- Framing and rebasing retain production opening order at the same extracted outer path. -/
theorem composedOpeningAnnotation_ordered {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (small large : Whir.oracleMessage K params.schedule) (masks : WhirOrder.oracleOrder params.schedule small large)
    (path : (Compose.outerProtocol prog params.layout p).tree.ExecutionPath) :
    BadAnnotation.Ordered (whirPresentation params.schedule).coin (composedOpeningSchemas params)
      (whirOrders params.schedule) _ _
      (composedOpeningAnnotation params small path) (composedOpeningAnnotation params large path) := by
  apply TransportOrdered.apply
  · exact transport_ordered _ _ _
  · exact openingRebase_subset params small path
  · exact openingRebase_subset params large path
  · apply TransportOrdered.apply
    · exact transport_ordered _ _ _
    · have length := Compose.openingClaims_length_le params path
      change (((Compose.outerReduction params.stack input).maps.output path).claims params.stack input).length ≤
        Compose.openingClaimBound at length
      rw [← Compose.outerMaps_eq] at length
      have ordered := whirAnnotation_ordered (algebraMap K E) params.schedule (Erased.mk params.security) params.decoders
        (by simpa only [Erased.out_mk, Compose.Parameters.security] using params.familyCorrect)
        (by simpa only [Erased.out_mk, Compose.Parameters.security] using params.valid)
        small large masks (((Compose.outerMaps params.stack input).output path).claims params.stack input)
        params.decoder (by simpa only [Erased.out_mk, Compose.Parameters.security] using params.correct)
        Compose.openingClaimBound length
      convert ordered using 1
      all_goals first
        | rfl
        | exact (cast_heq _ _).trans (cast_heq _ _)
        | congr 3
      all_goals rw [Erased.out_mk]

/-- The composed protocol reveals additional consistent columns only at its retained commitments. -/
def composedOrders {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) : MessageOrders (presentation params).coin :=
  fun _ => (WhirOrder.oracleOrder params.schedule,
    Presentation.appendOrders (whirPresentation params.schedule) (whirOrders params.schedule)
      (outerPresentation prog params.layout p) (outerPresentation_structural _ _ _))

/-- The full production annotation preserves the candidate union and every active WHIR history. -/
theorem composedAnnotation_ordered {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) :
    BadAnnotation.Ordered (presentation params).coin (composedSchemas params) (composedOrders params)
      _ _ (composedAnnotation params) (composedAnnotation params) := by
  intro setup small large masks
  apply append_ordered (outerPresentation prog params.layout p) (whirPresentation params.schedule)
    (outerPresentation_structural _ _ _) (liftedOuterSchemas params) (composedOpeningSchemas params)
    (whirOrders params.schedule)
  · exact liftedOuterAnnotation_ordered params small large masks
  · exact composedOpeningAnnotation_ordered params small large masks

/-- Related production prefixes give the exact schema input order used by the authenticated game. -/
theorem composed_input_ordered {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (pre : StateRestoration.Prefix PUnit (compiledCoin Commit.Digest (coin params)))
    (small large : PrefixMessages (coin params) pre)
    (related : PrefixRelated (coin params) (composedOrders params) pre small large) :
    (witnessCertificate params).toWitnessCIRelation.MaskLE ⟨PUnit.unit, pre⟩ small large :=
  annotatedInput_ordered (coin params) (composedSchemas params) (composedOrders params)
    _ _ (composedAnnotation params) (composedAnnotation params) (composedAnnotation_ordered params)
    pre small large related

end LeanVmSecurity.Compiled

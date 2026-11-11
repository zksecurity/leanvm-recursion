/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.WitnessMaskOrder

/-! Revealing-order invariants for WHIR's accumulated query history. -/

set_option smartUnfolding true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled.WhirOrder
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs
open Whir

/-- Scalar rounds retain the oracle orders of their suffix. -/
def scalarOrders {E : Type} [Field E] [DecidableEq E] [SampleableType E]
    {rest : Protocol} (coin : PublicCoin rest) (orders : MessageOrders coin) :
    (count : ℕ) → MessageOrders (scalarRoundsPublicCoin (E := E) count coin)
  | 0 => orders
  | count + 1 => fun _ => scalarOrders coin orders count

/-- An active history preserves its activity and all carried equations. -/
def LiveLE {α : Type} (small large : α) (smallActive largeActive : Bool) : Prop :=
  smallActive = true → largeActive = true ∧ small = large

/-- Closing annotations preserve live history and its authenticated original prefix. -/
theorem closing_ordered {E : Type} [Field E] [DecidableEq E] [Finite E] [SampleableType E]
    {n columns queries : ℕ} (small large : PlaintextPrefix E n columns queries)
    (count : ℕ) (history : Table E n → List (Claim E n) → Table E count × Claim E count)
    (a b : Bool) (smallKnown : a = true → small.known = true)
    (largeKnown : b = true → large.known = true)
    (live : a = true → b = true ∧ small.MaskLE large) :
    BadAnnotation.Ordered (scalarRoundsPublicCoin (E := E) count .done)
      (closingSchemas n columns queries count) (scalarOrders .done PUnit.unit count) _ _
      (closingAnnotation small count history a smallKnown)
      (closingAnnotation large count history b largeKnown) := by
  induction count generalizing a b with
  | zero => trivial
  | succ count ih =>
      intro q
      constructor
      · intro active
        exact ⟨(live active).1, (live active).2, rfl, rfl⟩
      · intro r
        apply ih (fun candidate claims =>
          let data := history candidate claims
          (foldMessageOne (vars := 0) data.1 r,
            ⟨foldMessageOne (vars := 0) data.2.weight r, evalQuadratic data.2.value q r⟩))
        intro active
        obtain ⟨ha, accepted⟩ := Bool.and_eq_true_iff.mp active
        obtain ⟨hb, masks⟩ := live ha
        obtain ⟨_, claims⟩ := PlaintextPrefix.extend_known masks (smallKnown ha)
        have candidate := congrArg PlaintextPublic.candidate masks.1
        refine ⟨Bool.and_eq_true_iff.mpr ⟨hb, ?_⟩, masks⟩
        simpa only [← claims, ← candidate] using accepted

/-- Final batching keeps the live residual claim and passes the same sampled equations to closing. -/
theorem last_ordered {K E : Type} [Field K] [Field E] [DecidableEq E]
    [Finite E] [SampleableType E] {tail : ℕ} (lanes queries : ℕ)
    (enc : Encoding K tail) (ι : K →+* E) (sec : Erased LevelSecurity) (valid : sec.out.Valid enc)
    (decoder : ListDecoder (E := E) enc 0)
    (correct : decoder.Correct ι (radius enc sec.out) (listBound enc sec.out))
    (small large : MaskedWord E 0 (2 ^ (tail + enc.rate))) (masks : Whir.MaskLE small large)
    (left right : Claim E (0 + tail)) (a b : Bool) (live : LiveLE left right a b) :
    BadAnnotation.Ordered
      (protocol := transition E (.last lanes tail enc queries))
      (.sender fun _ => .challenge (.challenge (scalarRoundsPublicCoin (E := E) tail .done)))
      (fun _ => (lastQuerySchema queries enc ι sec valid decoder correct,
        (finalBatchSchema tail (2 ^ (tail + enc.rate)) queries,
          closingSchemas tail (2 ^ (tail + enc.rate)) queries tail)))
      (fun _ => scalarOrders .done PUnit.unit tail) _ _
      (lastAnnotation lanes queries enc ι sec valid decoder correct small left a)
      (lastAnnotation lanes queries enc ι sec valid decoder correct large right b) := by
  intro candidate
  refine ⟨fun active => ⟨(live active).1, masks, (live active).2, rfl⟩, fun xs => ?_⟩
  let pre (word : MaskedWord E 0 (2 ^ (tail + enc.rate))) (claim : Claim E (0 + tail)) :
      PlaintextPrefix E tail (2 ^ (tail + enc.rate)) queries :=
    ⟨⟨candidate, [⟨castTable (Nat.zero_add tail) claim.weight, claim.value⟩],
      (fun q => (enc.queryWeights ι xs).weight q), xs⟩, word⟩
  constructor
  · change a = true → b = true ∧ (pre small left).MaskLE (pre large right)
    intro active
    obtain ⟨hb, same⟩ := live active
    exact ⟨hb, by cases same; exact ⟨rfl, masks⟩⟩
  · intro r
    refine closing_ordered (pre small left) (pre large right) tail
      (fun candidate claims => (candidate, batch claims r))
      (a && (pre small left).known) (b && (pre large right).known) _ _ ?_
    intro active
    obtain ⟨ha, known⟩ := Bool.and_eq_true_iff.mp active
    obtain ⟨hb, same⟩ := live ha
    cases same
    exact ⟨Bool.and_eq_true_iff.mpr ⟨hb, (queriesKnown_extend small large masks xs known).1⟩,
      rfl, masks⟩

/-- Encoded scalar folds preserve the mask order and the equations of every live history. -/
theorem fold_ordered {K E : Type} [Field K] [Field E] [DecidableEq E]
    [Finite E] [SampleableType E] {vars : ℕ} (enc : Encoding K vars) (ι : K →+* E)
    (sec : Erased LevelSecurity) (contract : EncodingContract enc ι) (valid : sec.out.Valid enc)
    (decoders : (lanes : ℕ) → ListDecoder (E := E) enc lanes)
    (correct : ∀ lanes, (decoders lanes).Correct ι (radius enc sec.out) (listBound enc sec.out))
    {rest : Protocol} (coin : PublicCoin rest) (schemas : BadSchemas coin) (orders : MessageOrders coin)
    (finish : (word : MaskedWord E 0 (2 ^ (vars + enc.rate))) →
      (claim : Claim E (0 + vars)) → (active : Bool) →
      RoundExtractor rest.tree (candidateState enc ι (radius enc sec.out) word [claim] active))
    (suffix : ∀ word claim active, BadAnnotation coin schemas (finish word claim active))
    (suffixOrdered : ∀ small large, Whir.MaskLE small large → ∀ left right a b,
      LiveLE left right a b → BadAnnotation.Ordered coin schemas orders _ _
        (suffix small left a) (suffix large right b))
    (lanes : ℕ) (small large : MaskedWord E lanes (2 ^ (vars + enc.rate)))
    (masks : Whir.MaskLE small large) (left right : Claim E (lanes + vars))
    (a b : Bool) (live : LiveLE left right a b) :
    BadAnnotation.Ordered (scalarRoundsPublicCoin (E := E) lanes coin)
      (foldSchemas enc ι sec contract valid decoders correct coin schemas lanes)
      (scalarOrders coin orders lanes) _ _
      (foldAnnotation enc ι sec contract valid decoders correct coin schemas finish suffix lanes small left a)
      (foldAnnotation enc ι sec contract valid decoders correct coin schemas finish suffix lanes large right b) := by
  induction lanes generalizing a b with
  | zero => exact suffixOrdered small large masks left right a b live
  | succ lanes ih =>
      intro q
      constructor
      · change (a && (Sumcheck.compressedOps 1).accept left.value q) = true →
          (b && (Sumcheck.compressedOps 1).accept right.value q) = true ∧
            Whir.MaskLE small large ∧ (left, q) = (right, q)
        intro active
        obtain ⟨ha, accepted⟩ := Bool.and_eq_true_iff.mp active
        obtain ⟨hb, same⟩ := live ha
        cases same
        exact ⟨Bool.and_eq_true_iff.mpr ⟨hb, accepted⟩, masks, rfl⟩
      · intro r
        apply ih _ _ (foldMaskedRowsOne_mono masks r)
        intro active
        obtain ⟨ha, accepted⟩ := Bool.and_eq_true_iff.mp active
        obtain ⟨hb, same⟩ := live ha
        cases same
        exact ⟨Bool.and_eq_true_iff.mpr ⟨hb, accepted⟩, rfl⟩

/-- A schedule's oracle messages retain all previously known columns. -/
abbrev oracleOrder {K E : Type} {n : ℕ} (s : Schedule K n) (small large : oracleMessage E s) : Prop :=
  Whir.MaskLE small large

/-- Each later commitment is ordered by revealing additional consistent columns. -/
def openingOrders {K E : Type} [Field E] [DecidableEq E] [SampleableType E] :
    {n : ℕ} → (s : Schedule K n) → MessageOrders (openingPublicCoin (E := E) s)
  | _, .last lanes tail _ _ => scalarOrders _ (fun _ => scalarOrders .done PUnit.unit tail) lanes
  | _, .more lanes _ _ rest => scalarOrders _
      (oracleOrder rest, fun _ => openingOrders rest) lanes

/-- The OOD input order is exactly the order on the newly revealed oracle columns. -/
theorem entering_ordered {K E : Type} [Field K] [Field E] [DecidableEq E]
    [Finite E] [SampleableType E] (ι : K →+* E) {n : ℕ} (s : Schedule K n)
    (sec : Erased (SecurityParameters s)) (decoders : DecoderFamily (E := E) s)
    (correct : DecoderFamily.Correct ι s decoders sec.out) (valid : s.Valid ι sec.out)
    (small large : oracleMessage E s) (masks : oracleOrder s small large) :
    (enteringOodSchema ι s sec decoders correct valid).MaskLE
      (enteringOodInput ι s sec decoders correct valid small)
      (enteringOodInput ι s sec decoders correct valid large) := by
  cases s <;> exact masks

/-- Every encoded level preserves active carried claims and all authenticated column information. -/
theorem level_ordered {K E : Type} [Field K] [Field E] [DecidableEq E]
    [Finite E] [SampleableType E] (ι : K →+* E) {n : ℕ} (s : Schedule K n)
    (sec : Erased (SecurityParameters s)) (decoders : DecoderFamily (E := E) s)
    (correct : DecoderFamily.Correct ι s decoders sec.out) (valid : s.Valid ι sec.out)
    (small large : oracleMessage E s) (masks : oracleOrder s small large)
    (left right : List (Claim E n)) (a b : Bool) (live : LiveLE left right a b)
    (count : ℕ) (leftLength : left.length ≤ count) (rightLength : right.length ≤ count) :
    BadAnnotation.Ordered (openingPublicCoin s) (openingSchemas ι s sec decoders correct valid count)
      (openingOrders s) _ _
      (levelAnnotation ι s sec decoders correct valid small left a count leftLength)
      (levelAnnotation ι s sec decoders correct valid large right b count rightLength) := by
  induction s generalizing a b count with
  | last lanes tail enc queries =>
      constructor
      · change a = true → b = true ∧ Whir.MaskLE small large ∧ left = right
        intro active
        exact ⟨(live active).1, masks, (live active).2⟩
      · intro r
        apply fold_ordered
        · exact fun small large masks left right a b live =>
            last_ordered lanes queries enc ι sec valid.2.1 (decoders 0) (correct 0) small large masks
              left right a b live
        · exact masks
        · intro active
          exact ⟨(live active).1, congrArg (fun claims => batch claims r) (live active).2⟩
  | more lanes enc queries rest ih =>
      constructor
      · change a = true → b = true ∧ Whir.MaskLE small large ∧ left = right
        intro active
        exact ⟨(live active).1, masks, (live active).2⟩
      · intro r
        have ordered := fold_ordered (rest := transition E (.more lanes enc queries rest)) enc ι (Erased.mk sec.out.1) valid.2.2.2.1
          (by simpa only [Erased.out_mk] using valid.2.1) decoders.1
          (by simpa only [Erased.out_mk] using correct.1)
          (.oracle (.challenge (.sender fun _ => .challenge (openingPublicCoin rest))))
          _ (oracleOrder rest, fun _ => openingOrders rest)
          (boundaryExtractor lanes queries enc ι
            (fun w f => Close (radius enc (Erased.mk sec.out.1).out) w (enc.interleave ι f))
            rest (proximityFamily ι rest (Erased.mk sec.out.2).out) (decoders.1 0) decoders.2
            (levelExtractor ι rest (proximityFamily ι rest (Erased.mk sec.out.2).out) decoders.2))
          (boundaryAnnotation lanes queries enc ι (Erased.mk sec.out.1)
            (by simpa only [Erased.out_mk] using valid.2.1) (decoders.1 0)
            (by simpa only [Erased.out_mk] using correct.1 0) rest (Erased.mk sec.out.2) decoders.2
            (by simpa only [Erased.out_mk] using correct.2)
            (by simpa only [Erased.out_mk] using valid.2.2.2.2)
            (fun word claims active length => levelAnnotation ι rest (Erased.mk sec.out.2)
              decoders.2 (by simpa only [Erased.out_mk] using correct.2)
              (by simpa only [Erased.out_mk] using valid.2.2.2.2) word claims active
              (queries + 2) (Nat.le_of_eq length)))
          (by
            intro small large masks left right a b live nextSmall nextLarge nextMasks
            refine ⟨entering_ordered ι rest _ _ _ _ nextSmall nextLarge nextMasks, ?_⟩
            intro z answer
            refine ⟨fun active => ⟨(live active).1, masks, nextMasks, (live active).2, rfl, rfl⟩,
              fun xs => ?_⟩
            apply ih
            · exact nextMasks
            · change (a && queriesKnown small xs) = true →
                (b && queriesKnown large xs) = true ∧ _
              intro active
              obtain ⟨ha, known⟩ := Bool.and_eq_true_iff.mp active
              obtain ⟨hb, same⟩ := live ha
              cases same
              exact ⟨Bool.and_eq_true_iff.mpr
                  ⟨hb, (queriesKnown_extend small large masks xs known).1⟩,
                nextClaims_mask_eq enc ι _ z answer xs small large masks known⟩)
          lanes small large masks (batch left r) (batch right r) a b
          (fun active => ⟨(live active).1, congrArg (fun claims => batch claims r) (live active).2⟩)
        simp only [levelAnnotation, levelExtractor, openingSchemas,
          proximityFamily_more_head, proximityFamily_more_tail]
        convert ordered using 1
        all_goals try rfl
        all_goals try (simp only [Erased.out_mk])
        all_goals first
          | exact cast_heq _ _
          | (congr 3 <;> rw [Erased.out_mk])

/-- The initial base-field mask extends through scalar conversion and every opening annotation. -/
theorem opening_ordered {K E : Type} [Field K] [Field E] [DecidableEq K] [DecidableEq E]
    [Finite E] [SampleableType E] (ι : K →+* E) {n : ℕ} (s : Schedule K n)
    (sec : Erased (SecurityParameters s)) (decoders : DecoderFamily (E := E) s)
    (correct : DecoderFamily.Correct ι s decoders sec.out) (valid : s.Valid ι sec.out)
    (small large : oracleMessage K s) (masks : oracleOrder s small large)
    (claims : List (Claim E n)) (decoder : InitialDecoder s)
    (decoderCorrect : InitialDecoder.Correct decoder sec.out)
    (count : ℕ) (length : claims.length ≤ count) :
    BadAnnotation.Ordered (openingPublicCoin s) (openingSchemas ι s sec decoders correct valid count)
      (openingOrders s) _ _
      (openingAnnotation ι s sec decoders correct valid small claims decoder decoderCorrect count length)
      (openingAnnotation ι s sec decoders correct valid large claims decoder decoderCorrect count length) := by
  cases s with
  | last lanes tail enc queries =>
      have mapped := mapMasked_mono ι small large masks
      have ordered := level_ordered ι (.last lanes tail enc queries) sec decoders correct valid
        (mapMasked ι small) (mapMasked ι large) mapped claims claims true true
        (fun _ => ⟨rfl, rfl⟩) count length length
      exact ⟨fun _ => ⟨rfl, mapped, rfl⟩, ordered.2⟩
  | more lanes enc queries rest =>
      have mapped := mapMasked_mono ι small large masks
      have ordered := level_ordered ι (.more lanes enc queries rest) sec decoders correct valid
        (mapMasked ι small) (mapMasked ι large) mapped claims claims true true
        (fun _ => ⟨rfl, rfl⟩) count length length
      exact ⟨fun _ => ⟨rfl, mapped, rfl⟩, ordered.2⟩

end LeanVmSecurity.Compiled.WhirOrder

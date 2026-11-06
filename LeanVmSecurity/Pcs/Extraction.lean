/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Pcs.Verifier
public import ArkLib.ProofSystem.Whir.Extractor

/-! Sparse evaluation of the initial WHIR selection, retaining every suffix backward map. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Pcs
open LeanVmSecurity.Field
open Interaction.Oracle.Security

/-- Select the same ordered decoded candidate using sparse numeric claim accumulation. -/
def initialExtractorCached {vars lanes : Nat} {enc : Whir.Encoding K vars}
    (decoder : Whir.ListDecoder (E := K) enc lanes) (ι : K →+* E)
    (word : Whir.Word K lanes (2 ^ (vars + enc.rate)))
    (claims : List (Whir.Claim E (lanes + vars))) : Whir.Table K (lanes + vars) :=
  ((decoder.decode word).find? fun f => claims.all fun claim =>
    decide (innerProduct claim.weight (fun u => ι (f u)) = claim.value)).getD 0

/-- Sparse claim checks preserve the exact original selector, including its zero default. -/
theorem initialExtractorCached_eq {vars lanes : Nat} {enc : Whir.Encoding K vars}
    (decoder : Whir.ListDecoder (E := K) enc lanes) (ι : K →+* E)
    (word : Whir.Word K lanes (2 ^ (vars + enc.rate)))
    (claims : List (Whir.Claim E (lanes + vars))) :
    initialExtractorCached decoder ι word claims = Whir.initialExtractor decoder ι word claims := by
  simp only [initialExtractorCached, innerProduct_eq, Whir.initialExtractor, Whir.Claim.Holds]
  cases (decoder.decode word).find? (fun f => claims.all fun claim =>
    decide ((∑ u, claim.weight u * ι (f u)) = claim.value)) <;> rfl

/-- The schedule-indexed initial selector uses the head encoding's supplied decoder. -/
def selectInitialCached (ι : K →+* E) : {n : Nat} → (s : Whir.Schedule K n) →
    Whir.InitialDecoder s → Whir.oracleMessage K s → List (Whir.Claim E n) → Whir.Table K n
  | _, .last _ _ _ _, decoder, word, claims => initialExtractorCached decoder ι word claims
  | _, .more _ _ _ _, decoder, word, claims => initialExtractorCached decoder ι word claims

/-- Schedule dispatch preserves the original head selection. -/
theorem selectInitialCached_eq (ι : K →+* E) {n : Nat} (s : Whir.Schedule K n)
    (decoder : Whir.InitialDecoder s) (word : Whir.oracleMessage K s) (claims : List (Whir.Claim E n)) :
    selectInitialCached ι s decoder word claims = Whir.selectInitial ι s decoder word claims := by
  cases s <;> exact initialExtractorCached_eq _ _ _ _

/-- The original opening extractor with an equal sparse root selection and the full suffix. -/
def openingExtractorCached (ι : K →+* E) : {n : Nat} → (s : Whir.Schedule K n) →
    (nearby : Whir.ProximityFamily K E) → (input : Whir.Table K n → Prop) →
    (decoders : Whir.DecoderFamily (E := E) s) → (word : Whir.oracleMessage K s) →
    (claims : List (Whir.Claim E n)) → (decoder : Whir.InitialDecoder s) →
    RoundExtractor (Whir.opening E s).tree (⟨Whir.Table K n, input⟩)
  | _, .last lanes tail enc queries, nearby, input, decoders, word, claims, decoder =>
    Whir.rootSelection (Whir.levelExtractor ι (.last lanes tail enc queries) nearby decoders
      (fun x u => ι (word x u)) claims true) ⟨_, input⟩
      (selectInitialCached ι (.last lanes tail enc queries) decoder word claims)
  | _, .more lanes enc queries rest, nearby, input, decoders, word, claims, decoder =>
    Whir.rootSelection (Whir.levelExtractor ι (.more lanes enc queries rest) nearby decoders
      (fun x u => ι (word x u)) claims true) ⟨_, input⟩
      (selectInitialCached ι (.more lanes enc queries rest) decoder word claims)

/-- The cached selector leaves the complete WHIR extractor exactly equal to its specification. -/
theorem openingExtractorCached_eq (ι : K →+* E) {n : Nat} (s : Whir.Schedule K n)
    (nearby : Whir.ProximityFamily K E) (input : Whir.Table K n → Prop)
    (decoders : Whir.DecoderFamily (E := E) s) (word : Whir.oracleMessage K s)
    (claims : List (Whir.Claim E n)) (decoder : Whir.InitialDecoder s) :
    openingExtractorCached ι s nearby input decoders word claims decoder =
      Whir.openingExtractor ι s nearby input decoders word claims decoder := by
  cases s <;> simp only [openingExtractorCached, Whir.openingExtractor, selectInitialCached_eq]

end LeanVmSecurity.Pcs

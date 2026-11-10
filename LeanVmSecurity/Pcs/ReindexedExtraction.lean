/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Pcs.Extraction
public import LeanVmSecurity.Compose.Coordinates
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
open LeanVmSecurity LeanVmSecurity.Field
@[expose] public section
namespace LeanVmSecurity.Pcs
/-- Materialize only the nonzero entries of a candidate in physical coordinate order. -/
def candidateEntries {n : Nat} (ι : K →+* E) (perm : Fin n ≃ Fin n)
    (candidate : Whir.Table K n) (indices : List (Fin (2^n))) : List (Fin (2^n) × E) :=
  indices.filterMap fun i =>
    let value := ι (candidate (mask n i ∘ perm))
    if value = 0 then none else some (i, value)

/-- Direct sparse materialization equals filtering the complete reindexed candidate image. -/
theorem candidateEntries_eq {n : Nat} (ι : K →+* E) (perm : Fin n ≃ Fin n)
    (candidate : Whir.Table K n) (indices : List (Fin (2^n))) :
    candidateEntries ι perm candidate indices = nonzeroEntries
      (Vector.ofFn fun i : Fin (2^n) => ι (candidate (mask n i ∘ perm))) indices := by
  simp only [candidateEntries, nonzeroEntries, Vector.getElem_ofFn, Fin.getElem_fin]

/-- Move a common coordinate permutation from every weight into the shared candidate image. -/
@[macro_inline] def initialExtractorReindexed {vars lanes : Nat} {enc : Whir.Encoding K vars}
    (decoder : Whir.ListDecoder (E := K) enc lanes) (ι : K →+* E)
    (perm : Fin (lanes+vars) ≃ Fin (lanes+vars))
    (word : Whir.MaskedWord K lanes (2^(vars+enc.rate)))
    (claims : List (Whir.Claim E (lanes+vars))) : Whir.Table K (lanes+vars) :=
  firstChecked (decoder.decode word) (fun f =>
    entriesClaimsCheckParallel claims
      (candidateEntries ι perm f (List.finRange (2^(lanes+vars))))) 0
/-- Shared candidate reindexing preserves the ordered initial selection and zero default. -/
theorem initialExtractorReindexed_eq {vars lanes : Nat} {enc : Whir.Encoding K vars}
    (decoder : Whir.ListDecoder (E := K) enc lanes) (ι : K →+* E)
    (perm : Fin (lanes+vars) ≃ Fin (lanes+vars))
    (word : Whir.MaskedWord K lanes (2^(vars+enc.rate)))
    (claims : List (Whir.Claim E (lanes+vars))) :
    initialExtractorReindexed decoder ι perm word claims =
      Whir.initialExtractor decoder ι word (claims.map (Compose.permuteClaim perm)) := by
  have check (f : Whir.Table K (lanes+vars)) :
      imageClaimsCheckParallel claims (Vector.ofFn fun i : Fin (2^(lanes+vars)) =>
        ι (f (mask (lanes+vars) i ∘ perm))) =
      ((claims.map (Compose.permuteClaim perm)).all fun claim =>
        decide ((∑ u, claim.weight u * ι (f u)) = claim.value)) := by
    rw [imageClaimsCheckParallel_eq,
      imageClaimsCheck_ofFn claims (fun u => ι (f (u ∘ perm)))]
    simp only [List.all_map, Function.comp_def]
    apply List.all_congr rfl
    intro claim
    have reindex : (∑ u, (Compose.permuteClaim perm claim).weight u * ι (f u)) =
        innerProduct claim.weight (fun u => ι (f (u ∘ perm))) := by
      rw [innerProduct_eq, ← (Compose.cubePermutation perm).sum_comp]
      simp only [Compose.permuteClaim, Compose.cubePermutation, Equiv.coe_fn_mk,
        Function.comp_def, Equiv.apply_symm_apply]
    rw [reindex]
    rfl
  have sparse (f : Whir.Table K (lanes+vars)) :
      entriesClaimsCheckParallel claims
        (candidateEntries ι perm f (List.finRange (2^(lanes+vars)))) =
      ((claims.map (Compose.permuteClaim perm)).all fun claim =>
        decide ((∑ u, claim.weight u * ι (f u)) = claim.value)) := by
    rw [candidateEntries_eq, ← imageClaimsCheckParallel]
    exact check f
  simp only [initialExtractorReindexed, firstChecked, sparse, Whir.initialExtractor,
    Whir.Claim.Holds]
  cases (decoder.decode word).find? (fun f =>
    (claims.map (Compose.permuteClaim perm)).all fun claim =>
      decide ((∑ u, claim.weight u * ι (f u)) = claim.value)) <;> rfl
/-- Select the original candidate after checking its shared physical-coordinate image. -/
@[noinline, nospecialize] def selectInitialReindexedWith {Result : Type} (ι : K →+* E) :
    {n : Nat} → (s : Whir.Schedule K n) → Whir.InitialDecoder s → (Fin n ≃ Fin n) →
    Whir.oracleMessage K s → List (Whir.Claim E n) → (Whir.Table K n → Result) → Result
  | _, .last _ _ _ _, decoder, perm, word, claims, finish =>
    finish (initialExtractorReindexed decoder ι perm word claims)
  | _, .more _ _ _ _, decoder, perm, word, claims, finish =>
    finish (initialExtractorReindexed decoder ι perm word claims)

/-- Physical-coordinate checking preserves the exact original ordered selector. -/
theorem selectInitialReindexedWith_eq {Result : Type} (ι : K →+* E) {n : Nat}
    (s : Whir.Schedule K n) (decoder : Whir.InitialDecoder s) (perm : Fin n ≃ Fin n)
    (word : Whir.oracleMessage K s) (claims : List (Whir.Claim E n))
    (finish : Whir.Table K n → Result) :
    selectInitialReindexedWith ι s decoder perm word claims finish =
      finish (Whir.selectInitial ι s decoder word (claims.map (Compose.permuteClaim perm))) := by
  cases s <;> simp only [selectInitialReindexedWith, initialExtractorReindexed_eq, Whir.selectInitial]
end LeanVmSecurity.Pcs

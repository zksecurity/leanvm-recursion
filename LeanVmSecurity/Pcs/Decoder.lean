/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Pcs.Encoding
public import CompPoly.Bivariate.GuruswamiSudan.Executable
public import CompPoly.Bivariate.GuruswamiSudan.Interpolation.Dense.Correctness
public import CompPoly.Bivariate.GuruswamiSudan.Root.FieldRoots
public import CompPoly.Bivariate.GuruswamiSudan.Root.RothRuckenstein.Correctness
public import CompPoly.Univariate.ToPoly.Degree
public import ArkLib.ProofSystem.Whir.Coding
public import Mathlib.Data.List.Pi

/-!
# Guruswami–Sudan input and interleaving adapter

CompPoly decodes scalar received words. Each WHIR row is passed through that backend,
converted from monomial polynomials to novel coefficients, and combined by Cartesian
product. A final simultaneous-column filter and deduplication give the required list
semantics, provided the backend covers each close row. Interpolation parameter selection
and the coverage proof at WHIR's real Johnson radius are separate obligations.
-/

@[expose] public section

open LeanVmSecurity.Field CompPoly CompPoly.GuruswamiSudan Polynomial Module
namespace LeanVmSecurity.Pcs

/-- A certified K backend using dense interpolation and exhaustive field-root enumeration.
The enumeration of all `2^64` elements is a mathematical instantiation, not a practical decoder. -/
noncomputable def baseGsContext : GSFilteredCoreContext K := by
  classical
  let elements : Array K := (Finset.univ : Finset K).toList.toArray
  have complete : ContainsAllFieldElements elements := by
    intro a
    simpa only [elements, List.toList_toArray, Finset.mem_toList] using (Finset.mem_univ a)
  exact filteredCoreContextOfInterpRootContexts (denseInterpContext K)
    (rothRuckensteinRootContext K (enumeratingFieldRootContext K elements complete))

/-- A scalar row on the actual additive domain, in numeric column order. -/
def gsReceivedWord {vars lanes : ℕ} (enc : Whir.Encoding K vars)
    (word : Whir.Word K lanes (2 ^ (vars + enc.rate))) (row : Whir.Cube lanes) :
    GSReceivedWord K :=
  ⟨Array.ofFn fun x : enc.Columns => (enc.domain x, word x row)⟩

/-- Recover novel coefficients from a degree-bounded univariate polynomial. -/
noncomputable def polynomialMessage (vars : ℕ) (h : vars ≤ 64)
    (p : degreeLT K (2 ^ vars)) : Whir.Table K vars := fun u =>
  (novelBasis (RingHom.id K) vars h).equivFun p ((cubeEquiv vars).symm u)

/-- Recovering coefficients and interpreting them in the novel basis returns the polynomial. -/
theorem coefficientPolynomial_polynomialMessage (vars : ℕ) (h : vars ≤ 64)
    (p : degreeLT K (2 ^ vars)) :
    coefficientPolynomial (RingHom.id K) vars h (polynomialMessage vars h p) = p := by
  unfold coefficientPolynomial polynomialMessage
  change (novelBasis (RingHom.id K) vars h).equivFun.symm
    (fun j => (novelBasis (RingHom.id K) vars h).equivFun p
      ((cubeEquiv vars).symm (cubeEquiv vars j))) = p
  simp only [Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- Scalar GS outputs converted to novel coefficients, retaining only the message degree. -/
noncomputable def gsRowCandidates (vars rate : ℕ) (h : vars + rate ≤ 64)
    (ctx : GSFilteredCoreContext K) (params : GSExecParams) {lanes : ℕ}
    (word : Whir.Word K lanes (2 ^ (vars + rate))) (row : Whir.Cube lanes) :
    List (Whir.Table K vars) := by
  classical
  exact ((decodeWithParams ctx params (gsReceivedWord (encoding vars rate h) word row)).toList).filterMap fun p => if hp : p.toPoly.degree < ((2 ^ vars : ℕ) : WithBot ℕ) then
      some (polynomialMessage vars (by omega) ⟨p.toPoly, mem_degreeLT.mpr hp⟩) else none

/-- The novel coefficient message in one fixed interleaved row. -/
def rowMessage {vars lanes : ℕ} (f : Whir.Table K (lanes + vars))
    (row : Whir.Cube lanes) : Whir.Table K vars :=
  fun v => f (Fin.addCases row v)

/-- Reassemble an interleaved message from a candidate for every numeric row index. -/
noncomputable def joinRows {vars lanes : ℕ} (rows : Fin (2 ^ lanes) → Whir.Table K vars) :
    Whir.Table K (lanes + vars) := fun u =>
  rows ((cubeEquiv lanes).symm (fun i => u (Fin.castAdd vars i)))
    (fun i => u (Fin.natAdd lanes i))

/-- Cartesian products allow independent scalar backends to supply all interleaved candidates. -/
noncomputable def rowProduct {vars lanes : ℕ}
    (rows : Whir.Cube lanes → List (Whir.Table K vars)) :
    List (Whir.Table K (lanes + vars)) :=
  (List.pi (List.finRange (2 ^ lanes)) (fun i => rows (mask lanes i))).map fun tuple =>
    joinRows (fun i => tuple i (List.mem_finRange i))

/-- The proposed executable-backend initial list: row products filtered by column proximity. -/
noncomputable def gsListDecoder (vars rate lanes : ℕ) (h : vars + rate ≤ 64)
    (ctx : GSFilteredCoreContext K) (params : GSExecParams) (gamma : ℝ) :
    Whir.ListDecoder (E := K) (encoding vars rate h) lanes := by
  classical
  exact ⟨fun word =>
    ((rowProduct (gsRowCandidates vars rate h ctx params word)).filter fun f =>
      decide (Whir.Close gamma word ((encoding vars rate h).interleave (RingHom.id K) f))).dedup⟩

/-- The GS backend's soundness contract applies to each actual initial-oracle row. -/
theorem gsRow_sound {vars lanes : ℕ} (enc : Whir.Encoding K vars)
    (ctx : GSFilteredCoreContext K) (params : GSExecParams)
    (word : Whir.Word K lanes (2 ^ (vars + enc.rate))) (row : Whir.Cube lanes)
    (p : CPolynomial K)
    (hp : p ∈ (decodeWithParams ctx params (gsReceivedWord enc word row)).toList) :
    ∃ Q, ValidInterpolationWitness (gsReceivedWord enc word row).points params.interp Q ∧
      degreeLt p params.interp.messageDegree ∧ CBivariate.composeY Q p = 0 ∧
      candidateMismatchCount (gsReceivedWord enc word row).points p ≤ params.radius :=
  ctx.sound hp

/-- The exact extra premises required by the scalar GS completeness contract. -/
theorem gsRow_complete {vars lanes : ℕ} (enc : Whir.Encoding K vars)
    (ctx : GSFilteredCoreContext K) (params : GSExecParams)
    (word : Whir.Word K lanes (2 ^ (vars + enc.rate))) (row : Whir.Cube lanes)
    (p : CPolynomial K)
    (interpolation : ∃ Q, ValidInterpolationWitness
      (gsReceivedWord enc word row).points params.interp Q)
    (distinct : DistinctXCoordinates (gsReceivedWord enc word row).points)
    (degree : degreeLt p params.interp.messageDegree)
    (enoughMatches : params.interp.weightedDegreeBound < params.interp.multiplicity *
      matchingPointCount (gsReceivedWord enc word row).points p)
    (distance : passesCandidateDistance (gsReceivedWord enc word row).points params.radius p = true) :
    p ∈ (decodeWithParams ctx params (gsReceivedWord enc word row)).toList :=
  ctx.complete interpolation distinct degree enoughMatches distance

/-- The distance filter makes every proposed interleaved decoder output close. -/
theorem gsListDecoder_sound (vars rate lanes : ℕ) (h : vars + rate ≤ 64)
    (ctx : GSFilteredCoreContext K) (params : GSExecParams) (gamma : ℝ)
    (word : Whir.Word K lanes (2 ^ (vars + rate))) (f : Whir.Table K (lanes + vars))
    (hf : f ∈ (gsListDecoder vars rate lanes h ctx params gamma).decode word) :
    Whir.Close gamma word ((encoding vars rate h).interleave (RingHom.id K) f) := by
  classical
  exact of_decide_eq_true ((List.mem_filter.mp (List.mem_dedup.mp hf)).2)

/-- Deduplication is independent of interpolation parameters and the row backend. -/
theorem gsListDecoder_nodup (vars rate lanes : ℕ) (h : vars + rate ≤ 64)
    (ctx : GSFilteredCoreContext K) (params : GSExecParams) (gamma : ℝ)
    (word : Whir.Word K lanes (2 ^ (vars + rate))) :
    ((gsListDecoder vars rate lanes h ctx params gamma).decode word).Nodup := by
  classical
  exact List.nodup_dedup _

end LeanVmSecurity.Pcs

namespace LeanVmSecurity.Pcs
open LeanVmSecurity.Field CompPoly CompPoly.GuruswamiSudan

/-- Every full message whose rows occur in their candidate lists occurs in the product. -/
theorem mem_rowProduct_of_rows {vars lanes : ℕ}
    (rows : Whir.Cube lanes → List (Whir.Table K vars)) (f : Whir.Table K (lanes + vars))
    (hf : ∀ u, (rowMessage (vars := vars) (lanes := lanes) f u) ∈ rows u) : f ∈ rowProduct rows := by
  classical
  let tuple (i : Fin (2 ^ lanes)) (_hi : i ∈ List.finRange (2 ^ lanes)) : Whir.Table K vars :=
    fun v => f (Fin.addCases (mask lanes i) v)
  have htuple : tuple ∈ List.pi (List.finRange (2 ^ lanes)) (fun i => rows (mask lanes i)) :=
    (List.mem_pi _ tuple).mpr (fun i _ => hf (mask lanes i))
  apply List.mem_map.mpr
  refine ⟨tuple, htuple, ?_⟩
  funext u
  change f (Fin.addCases
    (mask lanes ((cubeEquiv lanes).symm (fun i => u (Fin.castAdd vars i))))
    (fun i => u (Fin.natAdd lanes i))) = f u
  have hmask : mask lanes ((cubeEquiv lanes).symm (fun i => u (Fin.castAdd vars i))) =
      (fun i => u (Fin.castAdd vars i)) := (cubeEquiv lanes).apply_symm_apply _
  rw [hmask]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.addCases_left, Fin.addCases_right]

/-- Scalar row proximity implied by the interleaved simultaneous-column condition. -/
def RowClose {vars lanes : ℕ} (enc : Whir.Encoding K vars) (gamma : ℝ)
    (word : Whir.Word K lanes (2 ^ (vars + enc.rate)))
    (row : Whir.Cube lanes) (f : Whir.Table K vars) : Prop :=
  (1 - gamma) * (2 ^ (vars + enc.rate) : ℕ) ≤
    ((Finset.univ.filter fun x => word x row = enc.encode (RingHom.id K) f x).card : ℝ)

/-- A close interleaved message has each row within the same scalar decoding radius. -/
theorem close_implies_rowClose {vars lanes : ℕ} (enc : Whir.Encoding K vars) (gamma : ℝ)
    (word : Whir.Word K lanes (2 ^ (vars + enc.rate))) (f : Whir.Table K (lanes + vars))
    (close : Whir.Close gamma word (enc.interleave (RingHom.id K) f)) (row : Whir.Cube lanes) :
    RowClose enc gamma word row (rowMessage (vars := vars) (lanes := lanes) f row) := by
  have subset : (Finset.univ.filter fun x : enc.Columns =>
      ∀ u, word x u = enc.interleave (RingHom.id K) f x u) ⊆
      (Finset.univ.filter fun x : enc.Columns =>
        word x row = enc.encode (RingHom.id K) (rowMessage (vars := vars) (lanes := lanes) f row) x) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 row⟩
  exact close.trans (by exact_mod_cast Finset.card_le_card subset)

/-- The scalar coverage obligation needed to instantiate CompPoly's GS backend for WHIR.
It concerns scalar row candidates, not an assumed interleaved WHIR decoder contract. -/
def GsRowCoverage (vars rate lanes : ℕ) (h : vars + rate ≤ 64)
    (ctx : GSFilteredCoreContext K) (params : GSExecParams) (gamma : ℝ) : Prop :=
  ∀ (word : Whir.Word K lanes (2 ^ (vars + rate))) (row : Whir.Cube lanes) f, RowClose (encoding vars rate h) gamma word row f →
    f ∈ gsRowCandidates vars rate h ctx params word row

/-- Scalar coverage suffices for exact interleaved coverage, without any row union factor. -/
theorem gsListDecoder_mem_iff (vars rate lanes : ℕ) (h : vars + rate ≤ 64)
    (ctx : GSFilteredCoreContext K) (params : GSExecParams) (gamma : ℝ)
    (coverage : GsRowCoverage vars rate lanes h ctx params gamma)
    (word : Whir.Word K lanes (2 ^ (vars + rate))) (f : Whir.Table K (lanes + vars)) :
    f ∈ (gsListDecoder vars rate lanes h ctx params gamma).decode word ↔
      Whir.Close gamma word ((encoding vars rate h).interleave (RingHom.id K) f) := by
  classical
  constructor
  · exact gsListDecoder_sound vars rate lanes h ctx params gamma word f
  · intro close
    have rows : ∀ row : Whir.Cube lanes,
        (rowMessage (vars := vars) (lanes := lanes) f row) ∈ gsRowCandidates vars rate h ctx params word row := by
      intro row
      have scalar := close_implies_rowClose (vars := vars) (lanes := lanes)
        (encoding vars rate h) gamma word f close row
      exact coverage word row (rowMessage (vars := vars) (lanes := lanes) f row) scalar
    exact List.mem_dedup.mpr (List.mem_filter.mpr
      ⟨mem_rowProduct_of_rows (vars := vars) (lanes := lanes)
        (gsRowCandidates vars rate h ctx params word) f rows, decide_eq_true close⟩)

/-- GS row coverage yields WHIR's complete initial list contract and its real Johnson bound. -/
theorem gsListDecoder_correct (vars rate lanes : ℕ) (h : vars + rate ≤ 64)
    (ctx : GSFilteredCoreContext K) (params : GSExecParams)
    (sec : Whir.LevelSecurity) (valid : sec.Valid (encoding vars rate h))
    (coverage : GsRowCoverage vars rate lanes h ctx params (Whir.radius (encoding vars rate h) sec)) :
    (gsListDecoder vars rate lanes h ctx params (Whir.radius (encoding vars rate h) sec)).Correct
      (RingHom.id K) (Whir.radius (encoding vars rate h) sec)
      (Whir.listBound (encoding vars rate h) sec) := by
  classical
  let reference := Whir.nearbyDecoder_correct (encoding vars rate h) (RingHom.id K)
    (baseEncodingContract vars rate h valid.2.1) sec valid lanes
  refine ⟨gsListDecoder_nodup vars rate lanes h ctx params _,
    gsListDecoder_mem_iff vars rate lanes h ctx params _ coverage, fun word => ?_⟩
  have perm : ((gsListDecoder vars rate lanes h ctx params
      (Whir.radius (encoding vars rate h) sec)).decode word).Perm
      ((Whir.nearbyDecoder (encoding vars rate h) (RingHom.id K)
        (Whir.radius (encoding vars rate h) sec) lanes).decode word) := by
    apply (List.perm_ext_iff_of_nodup
      (gsListDecoder_nodup vars rate lanes h ctx params _ word) (reference.nodup word)).mpr
    intro f
    exact (gsListDecoder_mem_iff vars rate lanes h ctx params _ coverage word f).trans
      (reference.mem_iff word f).symm
  rw [perm.length_eq]
  exact reference.length_le word


/-- GS initial decoder at a final encoded level, with the authored Johnson radius. -/
noncomputable def gsInitialDecoderLast (vars rate lanes queries : ℕ) (h : vars + rate ≤ 64)
    (ctx : GSFilteredCoreContext K) (params : GSExecParams) (sec : Whir.LevelSecurity) :
    Whir.InitialDecoder (.last lanes vars (encoding vars rate h) queries) :=
  gsListDecoder vars rate lanes h ctx params (Whir.radius (encoding vars rate h) sec)

/-- Scalar coverage is the remaining premise of the actual initial-decoder contract. -/
theorem gsInitialDecoderLast_correct (vars rate lanes queries : ℕ) (h : vars + rate ≤ 64)
    (ctx : GSFilteredCoreContext K) (params : GSExecParams)
    (sec : Whir.LevelSecurity) (valid : sec.Valid (encoding vars rate h))
    (coverage : GsRowCoverage vars rate lanes h ctx params (Whir.radius (encoding vars rate h) sec)) :
    Whir.InitialDecoder.Correct (gsInitialDecoderLast vars rate lanes queries h ctx params sec) sec :=
  gsListDecoder_correct vars rate lanes h ctx params sec valid coverage

/-- GS initial decoder at a head level followed by another encoded level. -/
noncomputable def gsInitialDecoderMore (vars rate lanes queries : ℕ) (h : vars + rate ≤ 64)
    (rest : Whir.Schedule K vars) (ctx : GSFilteredCoreContext K) (params : GSExecParams)
    (sec : Whir.LevelSecurity) :
    Whir.InitialDecoder (.more lanes (encoding vars rate h) queries rest) :=
  gsListDecoder vars rate lanes h ctx params (Whir.radius (encoding vars rate h) sec)

/-- The suffix schedule does not change the head decoder's scalar coverage obligation. -/
theorem gsInitialDecoderMore_correct (vars rate lanes queries : ℕ) (h : vars + rate ≤ 64)
    (rest : Whir.Schedule K vars) (ctx : GSFilteredCoreContext K) (params : GSExecParams)
    (sec : Whir.LevelSecurity) (suffixSec : Whir.SecurityParameters rest)
    (valid : sec.Valid (encoding vars rate h))
    (coverage : GsRowCoverage vars rate lanes h ctx params (Whir.radius (encoding vars rate h) sec)) :
    Whir.InitialDecoder.Correct
      (gsInitialDecoderMore vars rate lanes queries h rest ctx params sec) (sec, suffixSec) :=
  gsListDecoder_correct vars rate lanes h ctx params sec valid coverage


/-- The concrete exhaustive K backend meets WHIR's contract once scalar parameters cover the radius. -/
theorem baseGsInitialDecoderLast_correct (vars rate lanes queries : ℕ) (h : vars + rate ≤ 64)
    (params : GSExecParams) (sec : Whir.LevelSecurity)
    (valid : sec.Valid (encoding vars rate h))
    (coverage : GsRowCoverage vars rate lanes h baseGsContext params
      (Whir.radius (encoding vars rate h) sec)) :
    Whir.InitialDecoder.Correct
      (gsInitialDecoderLast vars rate lanes queries h baseGsContext params sec) sec :=
  gsInitialDecoderLast_correct vars rate lanes queries h baseGsContext params sec valid coverage

end LeanVmSecurity.Pcs

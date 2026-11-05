/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.Layout

/-! Exact, unrounded local-error metadata for the conservative composition with no outer list collapse. WHIR carries its own level-local list factors; these are not multiplied by the initial list bound a second time. -/

@[expose] public section

namespace LeanVmSecurity.Compose

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security

noncomputable section

/-- One random verifier message; query vectors and the joint bus fingerprint are each single messages. -/
inductive Challenge where
  /-- Four fingerprint coordinates and beta, jointly sampled. -/
  | busFingerprint
  /-- Three-tree combiner at one product-tree layer. -/
  | busBatch (layer : ℕ)
  /-- A normalized radix-two or radix-four round. -/
  | busRound (layer coordinate : ℕ)
  /-- One actual child-coordinate interpolation draw. -/
  | busInterpolation (layer coordinate : ℕ)
  /-- AIR and three-side batching at the recycled bus point. -/
  | tableXi
  /-- A cubic table round, with the Keccak rider on this same draw. -/
  | tableRound (coordinate : ℕ)
  /-- The public-input line point. -/
  | publicInput
  /-- An Annex C suffix challenge; the initial instance coordinates do not occur here. -/
  | keccak (kind : Keccak.Gkr.Challenge)
  /-- One Frobenius coefficient, shifts 32,16,8,4,2,1. -/
  | ringSwitch (stage : ℕ)
  /-- WHIR's per-level power batch, including the outer lambda at level zero. -/
  | whirBatch (level : ℕ)
  /-- One encoded-level fold coordinate. -/
  | whirFold (level coordinate : ℕ)
  /-- An OOD vector drawn after the next commitment. -/
  | whirOod (enteringLevel : ℕ)
  /-- A vector of independent column queries. -/
  | whirQueries (level : ℕ)
  /-- Final residual and sampled-column batching. -/
  | whirFinalBatch
  /-- One closing plaintext sumcheck coordinate. -/
  | whirClose (coordinate : ℕ)

/-- An actual verifier message and its full local bound. -/
structure ErrorRow where
  /-- Challenge identity and position in the unrolled protocol. -/
  challenge : Challenge
  /-- Exact ENNReal expression for its local error. -/
  error : ENNReal

/-- Outer fixed-candidate degree errors are unioned over the real initial Johnson bound. -/
def outerError (initialList : ℝ) (degree : ℕ) : ENNReal :=
  ENNReal.ofReal initialList * overE degree

/-- Every bus GKR draw, in actual layer order; odd depth has its root-most binary layer. -/
def busErrorRows (initialList : ℝ) : List ℕ → ℕ → ℕ → List ErrorRow
  | [], _, _ => []
  | radix :: rest, used, layer =>
      [⟨.busBatch layer, outerError initialList 2⟩] ++
      (List.range used).map (fun i => ⟨.busRound layer i, outerError initialList (2 ^ radix)⟩) ++
      (List.range radix).map (fun i => ⟨.busInterpolation layer i, outerError initialList 1⟩) ++
      busErrorRows initialList rest (used + radix) (layer + 1)

/-- Full outer error table; no challenge is charged at a hypothetical whole-stack collapse. -/
def outerErrorRows (prog : Program) (layout : Layout) (packs : ℕ) (initialList : ℝ) :
    List ErrorRow :=
  [⟨.busFingerprint, outerError initialList (4 * 2 ^ layout.busDepth prog)⟩] ++
    busErrorRows initialList (GrandProduct.layers (layout.busDepth prog)) 0 0 ++
    [⟨.tableXi, outerError initialList (constraintCount + 2)⟩] ++
    (List.range layout.maxHeight).map (fun i => ⟨.tableRound i, outerError initialList 3⟩) ++
    [⟨.publicInput, outerError initialList 1⟩] ++
    ((Keccak.Gkr.steps packs).drop (packs + 4)).filterMap (fun
      | .message _ => none
      | .challenge kind => some ⟨.keccak kind, outerError initialList kind.numerator⟩) ++
    (List.range 6).map (fun i => ⟨.ringSwitch i, outerError initialList 1⟩)

/-- WHIR's six Annex B error forms, with level-local real Johnson bounds and a single initial lambda. -/
def whirErrorRows : {vars : ℕ} → (schedule : Whir.Schedule K vars) →
    Whir.SecurityParameters schedule → ℕ → ℕ → List ErrorRow
  | _, .last lanes tail encoding queries, security, claims, level =>
      [⟨.whirBatch level, Whir.batchError (E := E) encoding security claims⟩] ++
      (List.range lanes).map (fun i =>
        ⟨.whirFold level i, Whir.foldError (E := E) encoding security⟩) ++
      [⟨.whirQueries level, Whir.queryError encoding security queries⟩,
        ⟨.whirFinalBatch, overE queries⟩] ++
      (List.range tail).map (fun i => ⟨.whirClose i, overE 2⟩)
  | _, .more lanes encoding queries rest, security, claims, level =>
      [⟨.whirBatch level, Whir.batchError (E := E) encoding security.1 claims⟩] ++
      (List.range lanes).map (fun i =>
        ⟨.whirFold level i, Whir.foldError (E := E) encoding security.1⟩) ++
      [⟨.whirOod (level + 1), Whir.enteringOodError (E := E) rest security.2⟩,
        ⟨.whirQueries level, Whir.queryError encoding security.1 queries⟩] ++
      whirErrorRows rest security.2 (queries + 2) (level + 1)

/-- The exact head-level Johnson bound, without rounding it to a natural number. -/
def initialListBound : {vars : ℕ} → (schedule : Whir.Schedule K vars) →
    Whir.SecurityParameters schedule → ℝ
  | _, .last _ _ encoding _, security => Whir.listBound encoding security
  | _, .more _ encoding _ _, security => Whir.listBound encoding security.1

/-- The full per-challenge table, including every initial-list factor and every entering-level OOD pair term. -/
def errorTable (prog : Program) (layout : Layout) (packs : ℕ) {vars : ℕ}
    (schedule : Whir.Schedule K vars) (security : Whir.SecurityParameters schedule)
    (claims : ℕ) : List ErrorRow :=
  outerErrorRows prog layout packs (initialListBound schedule security) ++
    whirErrorRows schedule security claims 0

/-- Interactive error is the sum of the table; this definition is not a Fiat–Shamir security claim. -/
def totalError (prog : Program) (layout : Layout) (packs : ℕ) {vars : ℕ}
    (schedule : Whir.Schedule K vars) (security : Whir.SecurityParameters schedule)
    (claims : ℕ) : ENNReal :=
  ((errorTable prog layout packs schedule security claims).map ErrorRow.error).sum

end
end LeanVmSecurity.Compose

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Messages
public import LeanVmSecurity.Wire.Setup

/-! Production scalar readers, in bus, table, Keccak and WHIR transmission order. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security

section

/-- Recover a digest from the four low limbs of its two transmitted halves. -/
def halvesDigest (halves : E × E) : Commit.Digest :=
  Vector.ofFn fun i =>
    let word := if h : i.val < 16 then halves.1.limb ⟨i.val / 8, by omega⟩
      else halves.2.limb ⟨(i.val - 16) / 8, by omega⟩
    (Commit.wordBytes word)[i.val % 8]?.getD 0

/-- Reassembling the two scalar halves recovers every digest byte. -/
theorem halvesDigest_digestScalars (digest : Commit.Digest) :
    halvesDigest ((Commit.digestScalars digest)[0]!, (Commit.digestScalars digest)[1]!) = digest := by
  apply Vector.ext
  intro i hi
  have byte := Commit.readWord_byte ⟨digest.toArray⟩ (8 * (i / 8))
    ⟨i % 8, Nat.mod_lt _ (by decide)⟩
  rw [show 8 * (i / 8) + i % 8 = i by omega,
    getElem!_pos _ i (by simpa only [ByteArray.size, Vector.size_toArray] using hi)] at byte
  interval_cases i <;>
    norm_num [halvesDigest, Commit.digestScalars, limb_ofLimbs, Commit.wordBytes,
      show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,
      Semantics.laneWord_wordLane] at byte ⊢ <;> exact byte

/-- Root reads reject a nonzero third limb in either 128-bit digest half. -/
def digest : Codec Commit.Digest E := (atom.prod atom).refine
  (fun value => ((Commit.digestScalars value)[0]!, (Commit.digestScalars value)[1]!))
  (fun halves => if halves.1.limb 2 = 0 ∧ halves.2.limb 2 = 0 then
    some (halvesDigest halves) else none)
  (fun value => by
    simp only [Commit.digestScalars, List.getElem!_cons_zero, List.getElem!_cons_succ,
      limb_ofLimbs, Matrix.cons_val_two]
    exact congrArg some (halvesDigest_digestScalars value))

/-- The two transmitted coefficients of a compressed quadratic. -/
def quadratic : Codec (Whir.Quadratic E) E := atom.prod (vector atom 1)

/-- The boundary values' production order: three memory limbs, then the two counters. -/
def boundary : Codec BoundaryValues E := (vector atom 5).map
  { toFun := fun values column => match column with
      | .memory i => values ⟨i.val, by omega⟩
      | .memoryFinalize => values 3
      | .bytecodeFinalize => values 4
    invFun := fun values => ![values (.memory 0), values (.memory 1), values (.memory 2),
      values .memoryFinalize, values .bytecodeFinalize]
    left_inv := fun values => by funext i; fin_cases i <;> rfl
    right_inv := fun values => by
      funext column
      cases column with
      | memory i => fin_cases i <;> rfl
      | memoryFinalize | bytecodeFinalize => rfl }

/-- Numeric Boolean-index order for the last WHIR table. -/
def table (n : ℕ) : Codec (Whir.Table E n) E :=
  (vector atom (2 ^ n)).map
    { toFun := fun values bits => values (finFunctionFinEquiv ((Whir.cubeFinTwoEquiv n).symm bits))
      invFun := fun values i => values ((Whir.cubeFinTwoEquiv n) (finFunctionFinEquiv.symm i))
      left_inv := fun values => by funext i; simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      right_inv := fun values => by funext i; simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] }

/-- Scalar readers for one product-tree sumcheck block. -/
def grandRoundsReaders {tail : Protocol} (suffix : Presentation tail) (readers : Readers suffix)
    (degree : ℕ) : (count : ℕ) → Readers (grandRounds degree suffix count)
  | 0 => readers
  | count + 1 => (vector atom degree, grandRoundsReaders suffix readers degree count)

/-- Scalar readers for child interpolation, which transmits no additional values. -/
def interpolationReaders {tail : Protocol} (suffix : Presentation tail) (readers : Readers suffix) :
    (count : ℕ) → Readers (interpolation suffix count)
  | 0 => readers
  | count + 1 => interpolationReaders suffix readers count

/-- Tree-major, child-major production reader for every bus layer. -/
def grandProductReaders {tail : Protocol} (suffix : Presentation tail) (readers : Readers suffix) :
    (layers : List ℕ) → (used : ℕ) → Readers (grandProduct suffix layers used)
  | [], _ => readers
  | lanes :: rest, used => grandRoundsReaders _
      (vector (vector atom (2 ^ lanes)) 3, fun _ =>
        interpolationReaders _ (grandProductReaders suffix readers rest (used + lanes)) lanes)
      (2 ^ lanes) used

/-- Bus roots, cofactor tails, child values and boundary values in read order. -/
def busReaders (prog : Semantics.Program) (layout : Layout) : Readers (busPresentation prog layout) :=
  (atom.prod atom, fun _ => grandProductReaders _ (boundary, fun _ => PUnit.unit)
    (GrandProduct.layers (layout.busDepth prog)) 0)

/-- Three compressed cubic coefficients per table round, then all transmitted table values. -/
def tableRoundsReaders : (count : ℕ) → Readers (tableRounds count)
  | 0 => (dependentVector 6 (fun t => vector atom (tableValueWidth t)), fun _ => PUnit.unit)
  | count + 1 => (atom.prod (vector atom 2), tableRoundsReaders count)

/-- Keccak GKR vectors, in each authored message's fixed coordinate order. -/
def gkrReaders : (steps : List Keccak.Gkr.WireStep) → Readers (gkrPresentation steps)
  | [] => PUnit.unit
  | .message width :: rest => (vector atom width, fun _ => gkrReaders rest)
  | .challenge _ :: rest => gkrReaders rest

/-- Ring switching has no prover messages. -/
def ringReaders : (count : ℕ) → Readers (ringPresentation count)
  | 0 => PUnit.unit
  | count + 1 => ringReaders count

/-- Readers compose across presentations without adding framing fields. -/
def appendReaders {first second : Protocol} (presentation : Presentation first)
    (suffix : Presentation second) (head : Readers presentation) (tail : Readers suffix) :
    Readers (presentation.append suffix) :=
  match presentation with
  | .refine wire _ => appendReaders wire suffix head tail
  | .done => tail
  | @Presentation.sender _ _ _ _ next =>
      (head.1, fun move => appendReaders (next move) suffix (head.2 move) tail)
  | @Presentation.reveal _ _ _ _ _ next => (head.1, appendReaders next suffix head.2 tail)
  | @Presentation.merkle _ _ _ _ _ next => (head.1, appendReaders next suffix head.2 tail)
  | @Presentation.announce _ _ _ _ _ next =>
      (head.1, head.2.1, fun move => appendReaders (next move) suffix (head.2.2 move) tail)
  | .grind _ next => appendReaders next suffix head tail
  | @Presentation.challenge _ _ _ _ _ _ _ _ next => appendReaders next suffix head tail

/-- The production outer protocol's scalar readers. -/
def outerReaders (prog : Semantics.Program) (layout : Layout) (packs : ℕ) :
    Readers (outerPresentation prog layout packs) :=
  appendReaders _ _
    (appendReaders _ _
      (appendReaders _ _
        (appendReaders _ _ (busReaders prog layout) (tableRoundsReaders layout.maxHeight))
        PUnit.unit)
      (gkrReaders (Compose.gkrSteps packs)))
    (ringReaders 6)

/-- Compressed quadratic scalar readers through a sumcheck block. -/
def whirRoundsReaders {tail : Protocol} (suffix : Presentation tail) (readers : Readers suffix) :
    (count : ℕ) → Readers (whirRounds suffix count)
  | 0 => readers
  | count + 1 => (quadratic, fun _ => whirRoundsReaders suffix readers count)

/-- Production WHIR reader, including retained residual and introduction polynomials. -/
def whirReaders : {n : ℕ} → (schedule : Whir.Schedule K n) → Readers (whirPresentation schedule)
  | _, .last lanes tail encoding queries => by
      let suffix : Presentation (.public .sender (Whir.Quadratic E) fun _ =>
          whirWireTransition (.last lanes tail encoding queries)) :=
        .sender quadraticEvents fun _ =>
          .sender (fun values => fieldEvents fun i : Fin (2 ^ tail) =>
            values (fun bit => i.val.testBit bit.val)) (fun _ =>
              .grind 17 (.challenge id (fun _ => rfl) (queryDraw queries (tail + encoding.rate))
                (.challenge id (fun _ => rfl) scalarDraw (whirRounds .done tail))))
      exact whirRoundsReaders suffix
        (quadratic, fun _ => (table tail, fun _ => whirRoundsReaders .done PUnit.unit tail)) lanes
  | _, .more lanes _ _ rest => whirRoundsReaders _
      (quadratic, fun _ => (digest, (atom, fun _ => (quadratic, fun _ => whirReaders rest)))) lanes

/-- Decide an announcement using only its scalar data and checked layout caps. -/
def announcementDecidable (expected : Fin 8 → E) (layout : Layout) (rate : ℕ)
    (scalars : Fin 8 → E) :
    Decidable (scalars = expected ∧ layout.Valid ∧ 1 ≤ rate ∧ rate ≤ 4) := by
  unfold Layout.Valid
  infer_instance

/-- Every read in the compiled presentation has its production scalar decoder. -/
def readers {prog : Semantics.Program} {M p : ℕ}
    (setup : SetupData prog M p) : Readers setup.presentation :=
  (vector atom 8, (fun scalars =>
    announcementDecidable setup.scalars setup.layout (Compose.initialRate setup.schedule) scalars), fun _ => (digest, appendReaders _ _
    (outerReaders prog setup.layout p) (whirReaders setup.schedule)))

end
end LeanVmSecurity.Wire

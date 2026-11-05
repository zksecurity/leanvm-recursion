/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Tables.Basic
public import Clean.Circuit.Formal

/-! The 115-column Keccak table of specification §7.6. The last 25 coordinates are virtual output lanes. The permutation relation is supplied by the separate Keccak GKR component. -/

@[expose] public section

namespace LeanVmSecurity.Arithmetization

open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The 40 metadata/count columns, 25 input lanes, 25 committed middle lanes, and 25 virtual output lanes. -/
structure KeccakRow (F : Type) where
  /-- Program counter. -/
  pc : F
  /-- Frame pointer. -/
  fp : F
  /-- Four independently addressed message cells. -/
  om : Vector F 4
  /-- Base offset of the four tail cells. -/
  otail : F
  /-- Offset of the last rate cell. -/
  ob8 : F
  /-- Base offset of the four capacity cells. -/
  ocap : F
  /-- Base offset of the thirteen output cells. -/
  oout : F
  /-- Input layout flag, bound to a Boolean by the public bytecode lookup. -/
  oddIn : F
  /-- Output layout flag, bound to a Boolean by the public bytecode lookup. -/
  oddOut : F
  /-- Unused half-cell of the input; its value is unrestricted. -/
  free : F
  /-- Thirteen input counts, thirteen output counts, then the bytecode count. -/
  counts : Vector F 27
  /-- Input lanes in `x + 5*y` order. -/
  input : Vector F 25
  /-- Committed state after the first twelve rounds. -/
  middle : Vector F 25
  /-- Virtual lanes after all twenty-four rounds. -/
  output : Vector F 25
  deriving ProvableStruct

/-- Polynomial packing: even alignment at flag zero, odd alignment at flag one, zero top limb. The unused input half-cell is `free`; output packing supplies zero there. -/
def keccakCell {F : Type} [Zero F] [Add F] [Mul F] (lanes : Vector F 25) (odd free : F)
    (c : Fin 13) : Vector F 3 :=
  if h : c.val < 9 then
    let evenLo := lanes[2 * c.val]
    let oddLo := if h0 : c.val = 0 then free else lanes[2 * c.val - 1]
    let evenHi := if h8 : c.val < 8 then lanes[2 * c.val + 1] else free
    let oddHi := lanes[2 * c.val]
    #v[evenLo + odd * (evenLo + oddLo), evenHi + odd * (evenHi + oddHi), 0]
  else #v[lanes[2 * c.val - 1], lanes[2 * c.val], 0]

/-- Input-cell address, with independent message cells and consecutive tail/capacity segments. -/
def keccakInputAddress {F : Type} [Mul F] (power : ℕ → F) (r : KeccakRow F)
    (c : Fin 13) : F :=
  if h : c.val < 4 then r.fp * r.om[c.val]
  else if c.val < 8 then power (c.val - 4) * r.fp * r.otail
  else if c.val = 8 then r.fp * r.ob8
  else power (c.val - 9) * r.fp * r.ocap

/-- The first twelve Keccak rounds, using exactly the first twelve round constants. -/
def keccakMiddle (state : KeccakState) : KeccakState := fun i ↦
  ((List.range 12).foldl (fun s r ↦ VCVio.Algorithms.Keccak.round s
    VCVio.Algorithms.Keccak.roundConstants[r]!) (Array.ofFn state))[i.val]!

/-- Interpret 25 field lanes through their exact 64-bit wire representation. -/
def keccakLaneState (lanes : Vector K 25) : KeccakState := fun i ↦ laneWord lanes[i.val]

/-- The permutation specification discharged by Keccak GKR: the middle is round twelve and the virtual output is Keccak-f of the input. This relation adds no AIR residual. -/
def KeccakRelation (r : KeccakRow K) : Prop :=
  keccakLaneState r.middle = keccakMiddle (keccakLaneState r.input) ∧
    keccakLaneState r.output = keccakState (keccakLaneState r.input)

/-- The row's input cells, operands, and flags agree with the image, and the current Keccak instruction executes to `next`. -/
def KeccakRefines {κ : ℕ} (mem : MemImage κ) (r : KeccakRow K) (next : Regs K) : Prop :=
  ∃ oddIn oddOut : Bool,
    r.oddIn = (if oddIn then 1 else 0) ∧ r.oddOut = (if oddOut then 1 else 0) ∧
    (∀ c : Fin 13, mem.read (keccakInputAddress gpow r c) =
      some (let v := keccakCell r.input r.oddIn r.free c; E.ofLimbs v[0] v[1] v[2])) ∧
    execute mem ⟨r.pc, r.fp⟩ (.keccak (fun i ↦ r.om[i.val]) r.otail r.ob8 r.ocap
      r.oout oddIn oddOut) = some next

/-- Clean's local specification over the single image in prover data. -/
def KeccakSpec (r : KeccakRow K) (next : Regs K) (data : ProverData K) : Prop :=
  KeccakRefines (imageOf data).2 r next

/-- Keccak's state and bytecode flushes and its thirteen input/thirteen output memory lookups. Outputs are virtual variables whose claims must be reduced by GKR to committed input/middle lanes. -/
def keccakTable : GeneralFormalCircuit K KeccakRow Regs where
  name := "keccak"
  main r := do
    let next : Var Regs K := ⟨Expression.const g * r.pc, r.fp⟩
    instructionStep r.pc r.fp r.counts[26] next .keccak
      #v[r.om[0], r.om[1], r.om[2], r.om[3], r.otail, r.ob8, r.ocap, r.oout,
        r.oddIn, r.oddOut]
    memRead (keccakInputAddress (fun n ↦ Expression.const (gpow n)) r 0) r.counts[0]
      (keccakCell r.input r.oddIn r.free 0)
    memRead (keccakInputAddress (fun n ↦ Expression.const (gpow n)) r 1) r.counts[1]
      (keccakCell r.input r.oddIn r.free 1)
    memRead (keccakInputAddress (fun n ↦ Expression.const (gpow n)) r 2) r.counts[2]
      (keccakCell r.input r.oddIn r.free 2)
    memRead (keccakInputAddress (fun n ↦ Expression.const (gpow n)) r 3) r.counts[3]
      (keccakCell r.input r.oddIn r.free 3)
    memRead (keccakInputAddress (fun n ↦ Expression.const (gpow n)) r 4) r.counts[4]
      (keccakCell r.input r.oddIn r.free 4)
    memRead (keccakInputAddress (fun n ↦ Expression.const (gpow n)) r 5) r.counts[5]
      (keccakCell r.input r.oddIn r.free 5)
    memRead (keccakInputAddress (fun n ↦ Expression.const (gpow n)) r 6) r.counts[6]
      (keccakCell r.input r.oddIn r.free 6)
    memRead (keccakInputAddress (fun n ↦ Expression.const (gpow n)) r 7) r.counts[7]
      (keccakCell r.input r.oddIn r.free 7)
    memRead (keccakInputAddress (fun n ↦ Expression.const (gpow n)) r 8) r.counts[8]
      (keccakCell r.input r.oddIn r.free 8)
    memRead (keccakInputAddress (fun n ↦ Expression.const (gpow n)) r 9) r.counts[9]
      (keccakCell r.input r.oddIn r.free 9)
    memRead (keccakInputAddress (fun n ↦ Expression.const (gpow n)) r 10) r.counts[10]
      (keccakCell r.input r.oddIn r.free 10)
    memRead (keccakInputAddress (fun n ↦ Expression.const (gpow n)) r 11) r.counts[11]
      (keccakCell r.input r.oddIn r.free 11)
    memRead (keccakInputAddress (fun n ↦ Expression.const (gpow n)) r 12) r.counts[12]
      (keccakCell r.input r.oddIn r.free 12)
    memRead (Expression.const (gpow 0) * r.fp * r.oout) r.counts[13]
      (keccakCell r.output r.oddOut 0 0)
    memRead (Expression.const (gpow 1) * r.fp * r.oout) r.counts[14]
      (keccakCell r.output r.oddOut 0 1)
    memRead (Expression.const (gpow 2) * r.fp * r.oout) r.counts[15]
      (keccakCell r.output r.oddOut 0 2)
    memRead (Expression.const (gpow 3) * r.fp * r.oout) r.counts[16]
      (keccakCell r.output r.oddOut 0 3)
    memRead (Expression.const (gpow 4) * r.fp * r.oout) r.counts[17]
      (keccakCell r.output r.oddOut 0 4)
    memRead (Expression.const (gpow 5) * r.fp * r.oout) r.counts[18]
      (keccakCell r.output r.oddOut 0 5)
    memRead (Expression.const (gpow 6) * r.fp * r.oout) r.counts[19]
      (keccakCell r.output r.oddOut 0 6)
    memRead (Expression.const (gpow 7) * r.fp * r.oout) r.counts[20]
      (keccakCell r.output r.oddOut 0 7)
    memRead (Expression.const (gpow 8) * r.fp * r.oout) r.counts[21]
      (keccakCell r.output r.oddOut 0 8)
    memRead (Expression.const (gpow 9) * r.fp * r.oout) r.counts[22]
      (keccakCell r.output r.oddOut 0 9)
    memRead (Expression.const (gpow 10) * r.fp * r.oout) r.counts[23]
      (keccakCell r.output r.oddOut 0 10)
    memRead (Expression.const (gpow 11) * r.fp * r.oout) r.counts[24]
      (keccakCell r.output r.oddOut 0 11)
    memRead (Expression.const (gpow 12) * r.fp * r.oout) r.counts[25]
      (keccakCell r.output r.oddOut 0 12)
    pure next
  channelsWithRequirements := [StatePush.toRaw, MemPush.toRaw, BytecodePush.toRaw]
  requirementsChannelsLawful := by sorry
  Assumptions r _ := KeccakRelation r
  Spec := KeccakSpec
  ProverAssumptions r data _ := KeccakRelation r ∧ ∃ next, KeccakSpec r next data
  soundness := by sorry
  completeness := by sorry

/-- The full semantic row width, including virtual outputs, is 115. -/
theorem keccakRow_width : size KeccakRow = 115 := by decide

/-- The committed prefix excludes the 25 virtual output lanes. -/
def keccakCommittedColumns : ℕ := 90

/-- Boolean polynomial packing agrees with the semantics' even/odd output-cell layout. -/
theorem keccakCell_output (lanes : Vector K 25) (odd : Bool) (c : Fin 13) :
    (let v := keccakCell lanes (if odd then 1 else 0) 0 c; E.ofLimbs v[0] v[1] v[2]) =
      stateToCells odd (keccakLaneState lanes) c := by
  sorry

end LeanVmSecurity.Arithmetization

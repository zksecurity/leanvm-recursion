/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Tables.Basic
public import Clean.Circuit.Formal
public import Clean.Utils.Tactics.CircuitProofStart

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

/-- Boolean polynomial packing agrees with the semantics' even/odd output-cell layout. -/
theorem keccakCell_output (lanes : Vector K 25) (odd : Bool) (c : Fin 13) :
    (let v := keccakCell lanes (if odd then 1 else 0) 0 c; E.ofLimbs v[0] v[1] v[2]) =
      stateToCells odd (keccakLaneState lanes) c := by
  cases odd <;> fin_cases c <;> simp [keccakCell, stateToCells, keccakLaneState,
    CharTwo.add_self_eq_zero, ← add_assoc]

/-- Input polynomial packing recovers every lane, independently of the unused half-cell. -/
theorem keccakCell_input (lanes : Vector K 25) (odd : Bool) (free : K) :
    cellsToState odd (fun c ↦ let v := keccakCell lanes (if odd then 1 else 0) free c;
      E.ofLimbs v[0] v[1] v[2]) = keccakLaneState lanes := by
  funext i
  cases odd <;> fin_cases i <;> simp [cellsToState, keccakCell, keccakLaneState,
    CharTwo.add_self_eq_zero, ← add_assoc]

/-- Consecutive exponent-addressed reads succeed exactly when every indexed cell is present. -/
theorem readCells_eq_some_iff (read : K → Option E) (fp base : K) (n : ℕ)
    (values : Fin n → E) :
    readCells read fp base n = some values ↔
      ∀ i, read (gpow i.val * fp * base) = some (values i) := by
  induction n generalizing base with
  | zero => simp only [readCells, Option.some.injEq]; exact ⟨by intros; exact Fin.elim0 ‹_›,
      fun _ ↦ Subsingleton.elim _ _⟩
  | succ n ih =>
    simp only [readCells, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq]
    constructor
    · rintro ⟨head, hh, tail, ht, rfl⟩ i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa only [Fin.val_zero, pow_zero, one_mul, Fin.cases_zero] using hh
      · simpa only [Fin.val_succ, pow_succ', mul_assoc, mul_left_comm, Fin.cases_succ] using
          (ih (g * base) tail).mp ht j
    · intro h
      refine ⟨values 0, ?_, (fun i ↦ values i.succ), ?_, ?_⟩
      · simpa only [Fin.val_zero, pow_zero, one_mul] using h 0
      · apply (ih (g * base) _).mpr
        intro i
        simpa only [Fin.val_succ, pow_succ', mul_assoc, mul_left_comm] using h i.succ
      · funext i
        exact Fin.cases rfl (fun _ ↦ rfl) i

set_option maxRecDepth 2048 in
/-- The independent, tail, rate-end, and capacity reads agree with the thirteen table addresses. -/
theorem readKeccakInputs_eq_some_iff (read : K → Option E) (r : KeccakRow K)
    (values : Fin 13 → E) :
    readKeccakInputs read r.fp (fun i ↦ r.om[i.val]) r.otail r.ob8 r.ocap = some values ↔
      ∀ i, read (keccakInputAddress gpow r i) = some (values i) := by
  simp only [readKeccakInputs, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨m0, h0, m1, h1, m2, h2, m3, h3, tail, ht, b8, h8, cap, hc, rfl⟩ i
    have htail := (readCells_eq_some_iff read r.fp r.otail 4 tail).mp ht
    have hcap := (readCells_eq_some_iff read r.fp r.ocap 4 cap).mp hc
    fin_cases i
    · simpa [keccakInputAddress] using h0
    · simpa [keccakInputAddress] using h1
    · simpa [keccakInputAddress] using h2
    · simpa [keccakInputAddress] using h3
    · simpa [keccakInputAddress] using htail 0
    · simpa [keccakInputAddress] using htail 1
    · simpa [keccakInputAddress] using htail 2
    · simpa [keccakInputAddress] using htail 3
    · simpa [keccakInputAddress] using h8
    · simpa [keccakInputAddress] using hcap 0
    · simpa [keccakInputAddress] using hcap 1
    · simpa [keccakInputAddress] using hcap 2
    · simpa [keccakInputAddress] using hcap 3
  · intro h
    refine ⟨values 0, ?_, values 1, ?_, values 2, ?_, values 3, ?_,
      (fun i : Fin 4 ↦ values ⟨i.val + 4, by omega⟩), ?_, values 8, ?_,
      (fun i : Fin 4 ↦ values ⟨i.val + 9, by omega⟩), ?_, ?_⟩
    · simpa [keccakInputAddress] using h 0
    · simpa [keccakInputAddress] using h 1
    · simpa [keccakInputAddress] using h 2
    · simpa [keccakInputAddress] using h 3
    · apply (readCells_eq_some_iff _ _ _ _ _).mpr
      intro i
      fin_cases i
      · simpa [keccakInputAddress] using h 4
      · simpa [keccakInputAddress] using h 5
      · simpa [keccakInputAddress] using h 6
      · simpa [keccakInputAddress] using h 7
    · simpa [keccakInputAddress] using h 8
    · apply (readCells_eq_some_iff _ _ _ _ _).mpr
      intro i
      fin_cases i
      · simpa [keccakInputAddress] using h 9
      · simpa [keccakInputAddress] using h 10
      · simpa [keccakInputAddress] using h 11
      · simpa [keccakInputAddress] using h 12
    · funext i
      fin_cases i <;> rfl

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

/-- A canonically decoded Keccak entry has Boolean input and output layout flags. -/
theorem decoded_keccak_flags (operands : Vector K 10)
    (h : ∃ ins, decode (#v[Opcode.keccak.code] ++ operands) = some ins) :
    (operands[8] = 0 ∨ operands[8] = 1) ∧ (operands[9] = 0 ∨ operands[9] = 1) := by
  obtain ⟨ins, hi⟩ := h
  have he := decode_eq_some_iff.mp hi
  have hcode : ins.opcode = .keccak := by
    apply Opcode.code_injective
    have hc := congrArg (fun v : Vector K 11 ↦ v[0]) he
    have hc' : (entry ins)[0] = ins.opcode.code := by cases ins <;> rfl
    rw [hc', Vector.getElem_append] at hc
    simpa using hc.symm
  cases ins <;> try cases hcode
  case keccak om otail ob8 ocap oout oi oo =>
    have hi := congrArg (fun v : Vector K 11 ↦ v[9]) he
    have ho := congrArg (fun v : Vector K 11 ↦ v[10]) he
    rw [Vector.getElem_append] at hi ho
    simp only [Nat.reduceLT, dite_false, Nat.reduceSub, entry, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at hi ho
    rw [hi, ho]
    cases oi <;> cases oo <;> simp

/-- The Keccak flush tuple is the canonical entry selected by its Boolean flags. -/
theorem keccak_entry (r : KeccakRow K) (oi oo : Bool)
    (hi : r.oddIn = if oi then 1 else 0) (ho : r.oddOut = if oo then 1 else 0) :
    #v[Opcode.keccak.code] ++ #v[r.om[0], r.om[1], r.om[2], r.om[3], r.otail,
      r.ob8, r.ocap, r.oout, r.oddIn, r.oddOut] =
    entry (.keccak (fun i ↦ r.om[i.val]) r.otail r.ob8 r.ocap r.oout oi oo) := by
  apply Vector.ext
  intro i hi'
  rw [Vector.getElem_append]
  interval_cases i <;> simp [entry, hi, ho]

/-- Under the separate permutation relation, Keccak execution is exactly the thirteen input/output lookups and fall-through state. -/
theorem keccak_refines_iff {κ : ℕ} (mem : MemImage κ) (r : KeccakRow K)
    (next : Regs K) (hrel : KeccakRelation r) :
    KeccakRefines mem r next ↔ ∃ oddIn oddOut : Bool,
      r.oddIn = (if oddIn then 1 else 0) ∧ r.oddOut = (if oddOut then 1 else 0) ∧
      (∀ c : Fin 13, mem.read (keccakInputAddress gpow r c) =
        some (let v := keccakCell r.input r.oddIn r.free c; E.ofLimbs v[0] v[1] v[2])) ∧
      (∀ c : Fin 13, mem.read (gpow c.val * r.fp * r.oout) =
        some (let v := keccakCell r.output r.oddOut 0 c; E.ofLimbs v[0] v[1] v[2])) ∧
      next = Regs.next ⟨r.pc, r.fp⟩ := by
  have packing (oi oo : Bool) (hi : r.oddIn = if oi then 1 else 0)
      (ho : r.oddOut = if oo then 1 else 0) :
      (fun c ↦ let v := keccakCell r.output r.oddOut 0 c; E.ofLimbs v[0] v[1] v[2]) =
        stateToCells oo (keccakState (cellsToState oi (fun c ↦
          let v := keccakCell r.input r.oddIn r.free c; E.ofLimbs v[0] v[1] v[2]))) := by
    rw [hi, keccakCell_input, ← hrel.2, ho]
    funext c
    exact keccakCell_output _ _ _
  constructor
  · rintro ⟨oi, oo, hi, ho, hin, hexec⟩
    refine ⟨oi, oo, hi, ho, hin, ?_⟩
    simp only [execute, executeWith,
      (readKeccakInputs_eq_some_iff _ r _).mpr hin, Option.bind_eq_bind,
      Option.bind_some] at hexec
    obtain ⟨outputs, hr, hexec⟩ := Option.bind_eq_some_iff.mp hexec
    rw [guard_bind_eq_some_iff] at hexec
    obtain ⟨hc, hn⟩ := hexec
    simp only [Option.pure_def, Option.some.injEq] at hn
    refine ⟨?_, hn.symm⟩
    intro c
    rw [(readCells_eq_some_iff _ _ _ _ _).mp hr c]
    congr 1
    exact (hc.2 c).trans (congrFun (packing oi oo hi ho).symm c)
  · rintro ⟨oi, oo, hi, ho, hin, hout, rfl⟩
    refine ⟨oi, oo, hi, ho, hin, ?_⟩
    simp only [execute, executeWith,
      (readKeccakInputs_eq_some_iff _ r _).mpr hin,
      (readCells_eq_some_iff _ _ _ _ _).mpr hout, Option.bind_eq_bind,
      Option.bind_some, guard_bind_eq_some_iff, Option.pure_def, and_true]
    refine ⟨?_, ?_⟩
    · intro c
      simp only [IsCanonical128, keccakCell]
      split <;> exact limb_ofLimbs _ _ _ 2
    · exact fun c ↦ congrFun (packing oi oo hi ho) c

set_option maxHeartbeats 1600000 in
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
  requirementsChannelsLawful input offset := by
    simp only [circuit_norm, instructionStep, memRead, bytecodeRead, -BitVec.reduceNeg]
    tauto
  Assumptions r _ := KeccakRelation r
  Spec := KeccakSpec
  ProverAssumptions r data _ := KeccakRelation r ∧ ∃ next, KeccakSpec r next data
  soundness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      instructionStep, memRead, bytecodeRead, keccakCell, keccakInputAddress]
    obtain ⟨hpc, hfp, hvom, hotail, hob8, hocap, hoout, hoi, hoo, hfree, _, hvin, _, hvout⟩ := h_input
    subst input_om input_input input_output
    simp only [Nat.reduceMod, Nat.reduceLT, Nat.reduceSub, Nat.reduceMul,
      Nat.reduceEqDiff, dite_true, dite_false, circuit_norm, hfp, hotail, hob8, hocap, hoi, hoo, hfree] at h_holds
    obtain ⟨hbc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩ := h_holds
    have hflags := decoded_keccak_flags _ hbc
    obtain ⟨oi, hi⟩ : ∃ b : Bool, input_oddIn = if b then 1 else 0 := by
      rcases hflags.1 with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨oo, ho⟩ : ∃ b : Bool, input_oddOut = if b then 1 else 0 := by
      rcases hflags.2 with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    apply (keccak_refines_iff _ _ _ h_assumptions).mpr
    refine ⟨oi, oo, hi, ho, ?_, ?_, rfl⟩
    · intro c
      fin_cases c
      · simpa [keccakInputAddress, keccakCell] using h0
      · simpa [keccakInputAddress, keccakCell] using h1
      · simpa [keccakInputAddress, keccakCell] using h2
      · simpa [keccakInputAddress, keccakCell] using h3
      · simpa [keccakInputAddress, keccakCell] using h4
      · simpa [keccakInputAddress, keccakCell] using h5
      · simpa [keccakInputAddress, keccakCell] using h6
      · simpa [keccakInputAddress, keccakCell] using h7
      · simpa [keccakInputAddress, keccakCell] using h8
      · simpa [keccakInputAddress, keccakCell] using h9
      · simpa [keccakInputAddress, keccakCell] using h10
      · simpa [keccakInputAddress, keccakCell] using h11
      · simpa [keccakInputAddress, keccakCell] using h12
    · intro c
      fin_cases c
      · simpa [keccakCell] using h13
      · simpa [keccakCell] using h14
      · simpa [keccakCell] using h15
      · simpa [keccakCell] using h16
      · simpa [keccakCell] using h17
      · simpa [keccakCell] using h18
      · simpa [keccakCell] using h19
      · simpa [keccakCell] using h20
      · simpa [keccakCell] using h21
      · simpa [keccakCell] using h22
      · simpa [keccakCell] using h23
      · simpa [keccakCell] using h24
      · simpa [keccakCell] using h25

  completeness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      instructionStep, memRead, bytecodeRead, keccakCell, keccakInputAddress]
    obtain ⟨hrel, next, href⟩ := h_assumptions
    obtain ⟨oi, oo, hi, ho, hin, hout, _⟩ := (keccak_refines_iff _ _ _ hrel).mp href
    obtain ⟨hpc, hfp, hvom, hotail, hob8, hocap, hoout, hoi, hoo, hfree, _, hvin, _, hvout⟩ := h_input
    subst input_om input_input input_output
    simp only [Nat.reduceMod, Nat.reduceLT, Nat.reduceSub, Nat.reduceMul,
      Nat.reduceEqDiff, dite_true, dite_false, circuit_norm, hfp, hotail, hob8, hocap, hoi, hoo, hfree]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨_, (keccak_entry _ oi oo hi ho).symm ▸ decode_entry _⟩
    · simpa [keccakInputAddress, keccakCell] using hin 0
    · simpa [keccakInputAddress, keccakCell] using hin 1
    · simpa [keccakInputAddress, keccakCell] using hin 2
    · simpa [keccakInputAddress, keccakCell] using hin 3
    · simpa [keccakInputAddress, keccakCell] using hin 4
    · simpa [keccakInputAddress, keccakCell] using hin 5
    · simpa [keccakInputAddress, keccakCell] using hin 6
    · simpa [keccakInputAddress, keccakCell] using hin 7
    · simpa [keccakInputAddress, keccakCell] using hin 8
    · simpa [keccakInputAddress, keccakCell] using hin 9
    · simpa [keccakInputAddress, keccakCell] using hin 10
    · simpa [keccakInputAddress, keccakCell] using hin 11
    · simpa [keccakInputAddress, keccakCell] using hin 12
    · simpa [keccakCell] using hout 0
    · simpa [keccakCell] using hout 1
    · simpa [keccakCell] using hout 2
    · simpa [keccakCell] using hout 3
    · simpa [keccakCell] using hout 4
    · simpa [keccakCell] using hout 5
    · simpa [keccakCell] using hout 6
    · simpa [keccakCell] using hout 7
    · simpa [keccakCell] using hout 8
    · simpa [keccakCell] using hout 9
    · simpa [keccakCell] using hout 10
    · simpa [keccakCell] using hout 11
    · simpa [keccakCell] using hout 12


/-- The full semantic row width, including virtual outputs, is 115. -/
theorem keccakRow_width : size KeccakRow = 115 := by decide

/-- The committed prefix excludes the 25 virtual output lanes. -/
def keccakCommittedColumns : ℕ := 90

end LeanVmSecurity.Arithmetization

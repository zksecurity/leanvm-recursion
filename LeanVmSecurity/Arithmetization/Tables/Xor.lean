/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6.
-/
module

public import LeanVmSecurity.Arithmetization.Tables.Basic
public import Clean.Circuit.Formal
public import Clean.Utils.Tactics.CircuitProofStart

@[expose] public section

namespace LeanVmSecurity.Arithmetization

open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The `XOR` columns, in the order of `tables.rs:436-456`. -/
structure XorRow (F : Type) where
  /-- The program counter. -/
  pc : F
  /-- The frame pointer. -/
  fp : F
  /-- The operand `o_A`. -/
  oA : F
  /-- The operand `o_B`. -/
  oB : F
  /-- The operand `o_C`. -/
  oC : F
  /-- The word read at `fp · o_A`, as limbs. -/
  vA : Vector F 3
  /-- The word read at `fp · o_B`, as limbs. -/
  vB : Vector F 3
  /-- The read count of the cell `fp · o_A`. -/
  rA : F
  /-- The read count of the cell `fp · o_B`. -/
  rB : F
  /-- The read count of the cell `fp · o_C`. -/
  rC : F
  /-- The read count of the bytecode entry at `pc`. -/
  rbc : F
  deriving ProvableStruct

/-- The row's bindings to an image: the operand cells hold the row's words. -/
structure XorBindings {κ : ℕ} (mem : MemImage κ) (r : XorRow K) : Prop where
  /-- The cell `fp · o_A` holds the row's word `v_A`. -/
  readA_eq : mem.read (r.fp * r.oA) = some (E.ofLimbs r.vA[0] r.vA[1] r.vA[2])
  /-- The cell `fp · o_B` holds the row's word `v_B`. -/
  readB_eq : mem.read (r.fp * r.oB) = some (E.ofLimbs r.vB[0] r.vB[1] r.vB[2])

/-- The relation an `XOR` row refines: it is bound to the image, and from its registers the
machine executes the instruction it names, `XOR o_A o_B o_C`, to `next` (the semantics'
`execute`). -/
structure XorRefines {κ : ℕ} (mem : MemImage κ) (r : XorRow K) (next : Regs K) : Prop where
  /-- The row is bound to the image. -/
  bindings : XorBindings mem r
  /-- From the row's registers the machine executes `XOR o_A o_B o_C` to `next`. -/
  exec_eq : execute mem ⟨r.pc, r.fp⟩ (.xor r.oA r.oB r.oC) = some next

/-- `XorRefines`, expanded: the bindings, the result cell holds the sum in `E`, and the
successor is the fall-through `(g·pc, fp)`. -/
theorem xor_refines_iff {κ : ℕ} (mem : MemImage κ) (r : XorRow K) (next : Regs K) :
    XorRefines mem r next ↔
      XorBindings mem r ∧
        mem.read (r.fp * r.oC) =
          some (E.ofLimbs r.vA[0] r.vA[1] r.vA[2] + E.ofLimbs r.vB[0] r.vB[1] r.vB[2]) ∧
        next = Regs.next ⟨r.pc, r.fp⟩ := by
  constructor
  · rintro ⟨⟨hA, hB⟩, hexec⟩
    refine ⟨⟨hA, hB⟩, ?_⟩
    simp only [execute, executeWith, hA, hB, Option.bind_eq_bind, Option.bind_some] at hexec
    cases hc : mem.read (r.fp * r.oC) with
    | none => rw [hc] at hexec; exact absurd hexec (by simp)
    | some c =>
      rw [hc, Option.bind_some, guard_bind_eq_some_iff] at hexec
      obtain ⟨rfl, h⟩ := hexec
      simp only [Option.pure_def, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  · rintro ⟨⟨hA, hB⟩, hC, rfl⟩
    refine ⟨⟨hA, hB⟩, ?_⟩
    simp only [execute, executeWith, hA, hB, hC, Option.bind_eq_bind, Option.bind_some,
      guard_bind_eq_some_iff, Option.pure_def, true_and]

/-- The table's `Spec`: the row refines `XorRefines` over the image the prover data names
(the channels' `imageOf`). No program: the table is program-free. -/
def XorSpec (r : XorRow K) (next : Regs K) (data : ProverData K) : Prop :=
  XorRefines (imageOf data).2 r next

set_option maxHeartbeats 800000 in
/-- The `XOR` table (specification §7.1; `tables.rs:436-521`): state step, bytecode read of
`(XOR, o_A, o_B, o_C, 0, 0, 0, 0, 0, 0, 0)`, the two operand reads, and the result read carrying the
limb-wise sum. Returns the pushed successor `(g·pc, fp)`. -/
def xorTable : GeneralFormalCircuit K XorRow Regs where
  main r := do
    let next : Var Regs K := ⟨Expression.const g * r.pc, r.fp⟩
    instructionStep r.pc r.fp r.rbc next .xor #v[r.oA, r.oB, r.oC, 0, 0, 0, 0, 0, 0, 0]
    memRead (r.fp * r.oA) r.rA r.vA
    memRead (r.fp * r.oB) r.rB r.vB
    memRead (r.fp * r.oC) r.rC #v[r.vA[0] + r.vB[0], r.vA[1] + r.vB[1], r.vA[2] + r.vB[2]]
    pure next
  channelsWithRequirements := [StatePush.toRaw, MemPush.toRaw, BytecodePush.toRaw]
  requirementsChannelsLawful input offset := by

    simp only [circuit_norm, instructionStep, memRead, bytecodeRead, -BitVec.reduceNeg]
    tauto
  Spec := XorSpec
  ProverAssumptions r data _ := ∃ next, XorSpec r next data
  soundness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      instructionStep, memRead, bytecodeRead]

    obtain ⟨-, hA, hB, hC⟩ := h_holds
    obtain ⟨_, _, _, _, _, hvA, hvB, _, _, _, _⟩ := h_input
    subst hvA hvB
    refine (xor_refines_iff _ _ _).mpr ⟨⟨?_, ?_⟩, ?_, rfl⟩
    · simpa only [Vector.getElem_map] using hA
    · simpa only [Vector.getElem_map] using hB
    · simpa only [add_limbs, Vector.getElem_map] using hC
  completeness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      instructionStep, memRead, bytecodeRead]

    obtain ⟨next, h⟩ := h_assumptions
    obtain ⟨⟨hA, hB⟩, hC, -⟩ := (xor_refines_iff _ _ _).mp h
    rw [add_limbs] at hC
    obtain ⟨_, _, _, _, _, hvA, hvB, _, _, _, _⟩ := h_input
    subst hvA hvB
    exact ⟨⟨_, decode_entry (.xor _ _ _)⟩, hA, hB, hC⟩

/-- The row of an execution of `XOR oA oB oC` from `(pc, fp)` over the image `mem`: the
registers, the operands, the two operand words read back from the image, and the counts as
parameters. Noncomputable: it reads the image. -/
noncomputable def xorRowOf {κ : ℕ} (mem : MemImage κ) (pc fp oA oB oC rA rB rC rbc : K) :
    XorRow K :=
  ⟨pc, fp, oA, oB, oC, mem.limbsAt (fp * oA), mem.limbsAt (fp * oB), rA, rB, rC, rbc⟩

/-- A valid execution of `XOR oA oB oC` is represented by `xorRowOf`, with any counts: the
honest prover's row refines the relation, which is `ProverAssumptions` over the data. -/
theorem xorRowOf_refines {κ : ℕ} {mem : MemImage κ} {pc fp oA oB oC : K} {next : Regs K}
    (hexec : execute mem ⟨pc, fp⟩ (.xor oA oB oC) = some next) (rA rB rC rbc : K) :
    XorRefines mem (xorRowOf mem pc fp oA oB oC rA rB rC rbc) next := by
  have h := hexec
  simp only [execute, executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, -⟩ := h
  refine ⟨⟨?_, ?_⟩, hexec⟩
  · show mem.read (fp * oA) = some (E.ofLimbs (mem.limbsAt (fp * oA))[0]
      (mem.limbsAt (fp * oA))[1] (mem.limbsAt (fp * oA))[2])
    rw [MemImage.ofLimbs_limbsAt ha]; exact ha
  · show mem.read (fp * oB) = some (E.ofLimbs (mem.limbsAt (fp * oB))[0]
      (mem.limbsAt (fp * oB))[1] (mem.limbsAt (fp * oB))[2])
    rw [MemImage.ofLimbs_limbsAt hb]; exact hb

/-- Every valid `XOR` execution has a satisfying row, from the execution alone: the constraints
of `main` hold of `xorRowOf` in the row environment over the data. A step of a program that
fetches `XOR oA oB oC` is such an execution (the semantics' `execute_of_step`). -/
theorem xor_exec_complete {data : ProverData K} {pc fp oA oB oC : K} {next : Regs K}
    (hexec : execute (imageOf data).2 ⟨pc, fp⟩ (.xor oA oB oC) = some next) (rA rB rC rbc : K) :
    ConstraintsHold.Completeness (rowEnv data)
      ((xorTable.main (const (xorRowOf (imageOf data).2 pc fp oA oB oC rA rB rC rbc))).operations
        0) :=
  (xorTable.completeness 0 (rowEnv data) (const _)

    (by simp only [circuit_norm, xorTable, instructionStep, memRead, bytecodeRead,
      -BitVec.reduceNeg]) _
    ProvableType.eval_const_prover ⟨_, xorRowOf_refines hexec rA rB rC rbc⟩).1

end LeanVmSecurity.Arithmetization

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

/-- The `SET_CONSTANT` columns, in the order of `tables.rs:527-538`. -/
structure SetRow (F : Type) where
  /-- The program counter. -/
  pc : F
  /-- The frame pointer. -/
  fp : F
  /-- The operand `o`. -/
  o : F
  /-- The immediate `k = k₀ + k₁·y + k₂·y²`, as limbs. -/
  k : Vector F 3
  /-- The read count of the cell `fp · o`. -/
  r : F
  /-- The read count of the bytecode entry at `pc`. -/
  rbc : F
  deriving ProvableStruct

/-- The relation a `SET_CONSTANT` row refines: from its registers the machine executes the
instruction it names, `SET_CONSTANT o k` with the row's immediate, to `next` (the semantics'
`execute`). -/
structure SetRefines {κ : ℕ} (mem : MemImage κ) (r : SetRow K) (next : Regs K) : Prop where
  /-- From the row's registers the machine executes `SET_CONSTANT o k` to `next`. -/
  exec_eq :
    execute mem ⟨r.pc, r.fp⟩ (.setConstant r.o (E.ofLimbs r.k[0] r.k[1] r.k[2])) = some next

/-- `SetRefines`, expanded: the cell `fp·o` holds the immediate, and the successor is the
fall-through `(g·pc, fp)`. -/
theorem set_refines_iff {κ : ℕ} (mem : MemImage κ) (r : SetRow K) (next : Regs K) :
    SetRefines mem r next ↔
      mem.read (r.fp * r.o) = some (E.ofLimbs r.k[0] r.k[1] r.k[2]) ∧
        next = Regs.next ⟨r.pc, r.fp⟩ := by
  constructor
  · rintro ⟨hexec⟩
    simp only [execute, executeWith, Option.bind_eq_bind] at hexec
    cases hc : mem.read (r.fp * r.o) with
    | none => rw [hc] at hexec; exact absurd hexec (by simp)
    | some c =>
      rw [hc, Option.bind_some, guard_bind_eq_some_iff] at hexec
      obtain ⟨rfl, h⟩ := hexec
      simp only [Option.pure_def, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  · rintro ⟨hk, rfl⟩
    refine ⟨?_⟩
    simp only [execute, executeWith, hk, Option.bind_eq_bind, Option.bind_some, guard_bind_eq_some_iff,
      Option.pure_def, true_and]

/-- The table's `Spec`: the row refines `SetRefines` over the image the prover data names. No
program: the table is program-free. -/
def SetSpec (r : SetRow K) (next : Regs K) (data : ProverData K) : Prop :=
  SetRefines (imageOf data).2 r next

/-- The literal SET bytecode tuple decodes to its three-limb immediate. -/
private theorem decode_set_immediate (o c0 c1 c2 : K) :
    decode (#v[Opcode.setConstant.code] ++ #v[o, c0, c1, c2, 0, 0, 0, 0, 0, 0]) =
      some (.setConstant o (E.ofLimbs c0 c1 c2)) := by
  change decode #v[Opcode.setConstant.code, o, c0, c1, c2, 0, 0, 0, 0, 0, 0] = _
  simp [decode, opcode?_code]

set_option maxHeartbeats 800000 in
/-- The `SET_CONSTANT` table (specification §7.3; `tables.rs:527-580`): state step, bytecode
read of `(SET, o, k₀, k₁, k₂, 0, 0, 0, 0, 0, 0)`, and the read of `fp·o` carrying the immediate. Returns
the pushed successor `(g·pc, fp)`. -/
def setTable : GeneralFormalCircuit K SetRow Regs where
  main r := do
    let next : Var Regs K := ⟨Expression.const g * r.pc, r.fp⟩
    instructionStep r.pc r.fp r.rbc next .setConstant #v[r.o, r.k[0], r.k[1], r.k[2], 0, 0, 0, 0, 0, 0]
    memRead (r.fp * r.o) r.r r.k
    pure next
  channelsWithRequirements := [StatePush.toRaw, MemPush.toRaw, BytecodePush.toRaw]
  requirementsChannelsLawful input offset := by

    simp only [circuit_norm, instructionStep, memRead, bytecodeRead, -BitVec.reduceNeg]
    tauto
  Spec := SetSpec
  ProverAssumptions r data _ := ∃ next, SetSpec r next data
  soundness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      instructionStep, memRead, bytecodeRead]

    obtain ⟨-, hk⟩ := h_holds
    obtain ⟨_, _, _, hvk, _, _⟩ := h_input
    subst hvk
    refine (set_refines_iff _ _ _).mpr ⟨?_, rfl⟩
    simpa only [Vector.getElem_map] using hk
  completeness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      instructionStep, memRead, bytecodeRead]

    obtain ⟨next, h⟩ := h_assumptions
    obtain ⟨hk, -⟩ := (set_refines_iff _ _ _).mp h
    obtain ⟨_, _, _, hvk, _, _⟩ := h_input
    subst hvk
    exact ⟨⟨_, decode_set_immediate _ _ _ _⟩, hk⟩

/-- The row of an execution of `SET_CONSTANT o k` from `(pc, fp)`: the registers, the operand,
the immediate's limbs, and the counts as parameters. -/
def setRowOf (pc fp o : K) (k : E) (rc rbc : K) : SetRow K :=
  ⟨pc, fp, o, #v[k.limb 0, k.limb 1, k.limb 2], rc, rbc⟩

/-- A valid execution of `SET_CONSTANT o k` is represented by `setRowOf`, with any counts: the
honest prover's row refines the relation, which is `ProverAssumptions` over the data. -/
theorem setRowOf_refines {κ : ℕ} {mem : MemImage κ} {pc fp o : K} {k : E} {next : Regs K}
    (hexec : execute mem ⟨pc, fp⟩ (.setConstant o k) = some next) (rc rbc : K) :
    SetRefines mem (setRowOf pc fp o k rc rbc) next :=
  ⟨by
    show execute mem ⟨pc, fp⟩ (.setConstant o (E.ofLimbs (k.limb 0) (k.limb 1) (k.limb 2))) =
      some next
    rw [ofLimbs_limb]; exact hexec⟩

/-- Every valid `SET_CONSTANT` execution has a satisfying row, from the execution alone: the
constraints of `main` hold of `setRowOf` in the row environment over the data. -/
theorem set_exec_complete {data : ProverData K} {pc fp o : K} {k : E} {next : Regs K}
    (hexec : execute (imageOf data).2 ⟨pc, fp⟩ (.setConstant o k) = some next) (rc rbc : K) :
    ConstraintsHold.Completeness (rowEnv data)
      ((setTable.main (const (setRowOf pc fp o k rc rbc))).operations 0) :=
  (setTable.completeness 0 (rowEnv data) (const _)

    (by simp only [circuit_norm, setTable, instructionStep, memRead, bytecodeRead,
      -BitVec.reduceNeg]) _
    ProvableType.eval_const_prover ⟨_, setRowOf_refines hexec rc rbc⟩).1

end LeanVmSecurity.Arithmetization

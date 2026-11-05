/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6.
-/
module

public import LeanVmSecurity.Arithmetization.Tables.Xor
public import Clean.Circuit.Formal
public import Clean.Utils.Tactics.CircuitProofStart

@[expose] public section

namespace LeanVmSecurity.Arithmetization

open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The `MUL_NATIVE` columns: the `XOR` columns, as both tables share the one `mod arith`
layout (`tables.rs:436-456`). -/
abbrev MulRow := XorRow

/-- The row's bindings to an image: the `XOR` row's, the operand cells hold the row's words. -/
abbrev MulBindings {κ : ℕ} (mem : MemImage κ) (r : MulRow K) : Prop := XorBindings mem r

/-- The relation a `MUL_NATIVE` row refines: it is bound to the image, and from its registers
the machine executes the instruction it names, `MUL_NATIVE o_A o_B o_C`, to `next`. -/
structure MulRefines {κ : ℕ} (mem : MemImage κ) (r : MulRow K) (next : Regs K) : Prop where
  /-- The row is bound to the image. -/
  bindings : MulBindings mem r
  /-- From the row's registers the machine executes `MUL_NATIVE o_A o_B o_C` to `next`. -/
  exec_eq : execute mem ⟨r.pc, r.fp⟩ (.mulNative r.oA r.oB r.oC) = some next

/-- `MulRefines`, expanded: the bindings, the result cell holds the product in `E`, and the
successor is the fall-through `(g·pc, fp)`. -/
theorem mul_refines_iff {κ : ℕ} (mem : MemImage κ) (r : MulRow K) (next : Regs K) :
    MulRefines mem r next ↔
      MulBindings mem r ∧
        mem.read (r.fp * r.oC) =
          some (E.ofLimbs r.vA[0] r.vA[1] r.vA[2] * E.ofLimbs r.vB[0] r.vB[1] r.vB[2]) ∧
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

/-- The table's `Spec`: the row refines `MulRefines` over the image the prover data names. No
program: the table is program-free. -/
def MulSpec (r : MulRow K) (next : Regs K) (data : ProverData K) : Prop :=
  MulRefines (imageOf data).2 r next

set_option maxHeartbeats 800000 in
/-- The `MUL_NATIVE` table (specification §7.2; `tables.rs:436-521`): state step, bytecode read
of `(MUL, o_A, o_B, o_C, 0, 0, 0, 0, 0, 0, 0)`, the two operand reads, and the result read carrying the
tower product's three lanes. Returns the pushed successor `(g·pc, fp)`. -/
def mulTable : GeneralFormalCircuit K MulRow Regs where
  main r := do
    let next : Var Regs K := ⟨Expression.const g * r.pc, r.fp⟩
    instructionStep r.pc r.fp r.rbc next .mulNative #v[r.oA, r.oB, r.oC, 0, 0, 0, 0, 0, 0, 0]
    memRead (r.fp * r.oA) r.rA r.vA
    memRead (r.fp * r.oB) r.rB r.vB

    memRead (r.fp * r.oC) r.rC
      #v[r.vA[0] * r.vB[0] + r.vA[1] * r.vB[2] + r.vA[2] * r.vB[1],
         r.vA[0] * r.vB[1] + r.vA[1] * r.vB[0] + r.vA[1] * r.vB[2] + r.vA[2] * r.vB[1] +
           r.vA[2] * r.vB[2],
         r.vA[0] * r.vB[2] + r.vA[1] * r.vB[1] + r.vA[2] * r.vB[0] + r.vA[2] * r.vB[2]]
    pure next
  channelsWithRequirements := [StatePush.toRaw, MemPush.toRaw, BytecodePush.toRaw]
  requirementsChannelsLawful input offset := by

    simp only [circuit_norm, instructionStep, memRead, bytecodeRead, -BitVec.reduceNeg]
    tauto
  Spec := MulSpec
  ProverAssumptions r data _ := ∃ next, MulSpec r next data
  soundness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      instructionStep, memRead, bytecodeRead]

    obtain ⟨-, hA, hB, hC⟩ := h_holds
    obtain ⟨_, _, _, _, _, hvA, hvB, _, _, _, _⟩ := h_input
    subst hvA hvB
    refine (mul_refines_iff _ _ _).mpr ⟨⟨?_, ?_⟩, ?_, rfl⟩
    · simpa only [Vector.getElem_map] using hA
    · simpa only [Vector.getElem_map] using hB
    · simpa only [mul_limbs, Vector.getElem_map] using hC
  completeness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      instructionStep, memRead, bytecodeRead]

    obtain ⟨next, h⟩ := h_assumptions
    obtain ⟨⟨hA, hB⟩, hC, -⟩ := (mul_refines_iff _ _ _).mp h
    rw [mul_limbs] at hC
    obtain ⟨_, _, _, _, _, hvA, hvB, _, _, _, _⟩ := h_input
    subst hvA hvB
    exact ⟨⟨_, decode_entry (.mulNative _ _ _)⟩, hA, hB, hC⟩

/-- The row of an execution of `MUL_NATIVE oA oB oC` from `(pc, fp)` over the image `mem`: the
registers, the operands, the two operand words read back from the image, and the counts as
parameters. Noncomputable: it reads the image. -/
noncomputable def mulRowOf {κ : ℕ} (mem : MemImage κ) (pc fp oA oB oC rA rB rC rbc : K) :
    MulRow K :=
  ⟨pc, fp, oA, oB, oC, mem.limbsAt (fp * oA), mem.limbsAt (fp * oB), rA, rB, rC, rbc⟩

/-- A valid execution of `MUL_NATIVE oA oB oC` is represented by `mulRowOf`, with any counts:
the honest prover's row refines the relation, which is `ProverAssumptions` over the data. -/
theorem mulRowOf_refines {κ : ℕ} {mem : MemImage κ} {pc fp oA oB oC : K} {next : Regs K}
    (hexec : execute mem ⟨pc, fp⟩ (.mulNative oA oB oC) = some next) (rA rB rC rbc : K) :
    MulRefines mem (mulRowOf mem pc fp oA oB oC rA rB rC rbc) next := by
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

/-- Every valid `MUL_NATIVE` execution has a satisfying row, from the execution alone: the
constraints of `main` hold of `mulRowOf` in the row environment over the data. -/
theorem mul_exec_complete {data : ProverData K} {pc fp oA oB oC : K} {next : Regs K}
    (hexec : execute (imageOf data).2 ⟨pc, fp⟩ (.mulNative oA oB oC) = some next)
    (rA rB rC rbc : K) :
    ConstraintsHold.Completeness (rowEnv data)
      ((mulTable.main (const (mulRowOf (imageOf data).2 pc fp oA oB oC rA rB rC rbc))).operations
        0) :=
  (mulTable.completeness 0 (rowEnv data) (const _)

    (by simp only [circuit_norm, mulTable, instructionStep, memRead, bytecodeRead,
      -BitVec.reduceNeg]) _
    ProvableType.eval_const_prover ⟨_, mulRowOf_refines hexec rA rB rC rbc⟩).1

end LeanVmSecurity.Arithmetization

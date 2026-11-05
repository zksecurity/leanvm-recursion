/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6.
-/
module

public import LeanVmSecurity.Arithmetization.Tables.Basic
public import Clean.Circuit.Formal
public import Clean.Utils.Tactics.CircuitProofStart
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace LeanVmSecurity.Arithmetization

open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The `DEREF` columns, in the order of `tables.rs:586-609`. -/
structure DerefRow (F : Type) where
  /-- The program counter. -/
  pc : F
  /-- The frame pointer. -/
  fp : F
  /-- The operand `o₁`, naming the pointer cell. -/
  o1 : F
  /-- The operand `o₂`, the pointer-relative offset of the target. -/
  o2 : F
  /-- The operand `o₃`, naming the local cell. -/
  o3 : F
  /-- The flag `f_pc`. -/
  fpc : F
  /-- The flag `f_fp`. -/
  ffp : F
  /-- The pointer `p`, the low limb of the word at `fp · o₁`. -/
  p : F
  /-- The local word at `fp · o₃`, as limbs. -/
  v3 : Vector F 3
  /-- The read count of the pointer cell. -/
  r1 : F
  /-- The read count of the target cell. -/
  r2 : F
  /-- The read count of the local cell. -/
  r3 : F
  /-- The read count of the bytecode entry at `pc`. -/
  rbc : F
  deriving ProvableStruct

/-- The store coordinates evaluate to the semantics' `derefSource` at each flag setting
(specification §7.4; `tables.rs:616-623`): the local word in `cell` mode, `g²·pc` in `pc` mode,
`fp` in `fp` mode. -/
theorem storeCoords_eval (mode : DerefMode) (pc fp v30 v31 v32 : K) :
    E.ofLimbs
        ((1 + (derefFlags mode).1 + (derefFlags mode).2) * v30 +
          (derefFlags mode).1 * (g ^ 2 * pc) + (derefFlags mode).2 * fp)
        ((1 + (derefFlags mode).1 + (derefFlags mode).2) * v31)
        ((1 + (derefFlags mode).1 + (derefFlags mode).2) * v32) =
      derefSource mode ⟨pc, fp⟩ (E.ofLimbs v30 v31 v32) := by
  cases mode <;>
    simp only [derefFlags, derefSource, ofK_eq_ofLimbs, add_zero, zero_add, one_mul, zero_mul,
      CharTwo.add_self_eq_zero]

/-- The row's bindings to an image for a store mode: the flags are the mode's, the pointer cell
holds `p` in `K`, and the local cell holds the row's word. -/
structure DerefBindings {κ : ℕ} (mem : MemImage κ) (r : DerefRow K) (mode : DerefMode) :
    Prop where
  /-- The row's flags are the mode's. -/
  flags_eq : derefFlags mode = (r.fpc, r.ffp)
  /-- The pointer cell `fp · o₁` holds `p`, a word in `K`. -/
  ptr_eq : mem.read (r.fp * r.o1) = some (E.ofLimbs r.p 0 0)
  /-- The local cell `fp · o₃` holds the row's word `v₃`. -/
  local_eq : mem.read (r.fp * r.o3) = some (E.ofLimbs r.v3[0] r.v3[1] r.v3[2])

/-- The relation a `DEREF` row refines: for some store mode, the row is bound to the image and
from its registers the machine executes the instruction it names in that mode,
`DEREF o₁ o₂ o₃ mode`, to `next` (the semantics' `execute`). One mode for both: the flags determine
it (`flags_eq`), and nothing outside the row fixes it. -/
def DerefRefines {κ : ℕ} (mem : MemImage κ) (r : DerefRow K) (next : Regs K) : Prop :=
  ∃ mode, DerefBindings mem r mode ∧
    execute mem ⟨r.pc, r.fp⟩ (.deref r.o1 r.o2 r.o3 mode) = some next

/-- `DerefRefines`, expanded with the same mode: the bindings, the target cell `p·o₂` holds the
source the mode selects, and the successor is the fall-through `(g·pc, fp)`. -/
theorem deref_refines_iff {κ : ℕ} (mem : MemImage κ) (r : DerefRow K) (next : Regs K) :
    DerefRefines mem r next ↔
      ∃ mode, DerefBindings mem r mode ∧
        mem.read (r.p * r.o2) =
          some (derefSource mode ⟨r.pc, r.fp⟩ (E.ofLimbs r.v3[0] r.v3[1] r.v3[2])) ∧
        next = Regs.next ⟨r.pc, r.fp⟩ := by
  constructor
  · rintro ⟨mode, ⟨hflags, h1, h3⟩, hexec⟩
    refine ⟨mode, ⟨hflags, h1, h3⟩, ?_⟩
    simp only [execute, executeWith, h1, h3, Option.bind_eq_bind, Option.bind_some, guard_bind_eq_some_iff,
      isInK_ofLimbs, true_and, limb_ofLimbs, Matrix.cons_val_zero] at hexec
    cases hc : mem.read (r.p * r.o2) with
    | none => rw [hc] at hexec; exact absurd hexec (by simp)
    | some c =>
      rw [hc, Option.bind_some, guard_bind_eq_some_iff] at hexec
      obtain ⟨rfl, h⟩ := hexec
      simp only [Option.pure_def, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  · rintro ⟨mode, ⟨hflags, h1, h3⟩, h2, rfl⟩
    refine ⟨mode, ⟨hflags, h1, h3⟩, ?_⟩
    simp only [execute, executeWith, h1, h3, h2, Option.bind_eq_bind, Option.bind_some,
      guard_bind_eq_some_iff, isInK_ofLimbs, true_and, limb_ofLimbs, Matrix.cons_val_zero,
      Option.pure_def]

/-- The table's `Spec`: the row refines `DerefRefines` over the image the prover data names. No
program: the table is program-free. -/
def DerefSpec (r : DerefRow K) (next : Regs K) (data : ProverData K) : Prop :=
  DerefRefines (imageOf data).2 r next

set_option maxHeartbeats 800000 in
/-- The `DEREF` table (specification §7.4; `tables.rs:586-682`): state step, bytecode read of
`(DRF, o₁, o₂, o₃, f_pc, f_fp, 0, 0, 0, 0, 0)`, the pointer read `(p, 0, 0)` at `fp·o₁`, the local read
at `fp·o₃`, and the target read at `p·o₂` carrying the flag-selected source. Returns the
pushed successor `(g·pc, fp)`. -/
def derefTable : GeneralFormalCircuit K DerefRow Regs where
  main r := do
    let next : Var Regs K := ⟨Expression.const g * r.pc, r.fp⟩

    let fbar : Expression K := 1 + r.fpc + r.ffp
    instructionStep r.pc r.fp r.rbc next .deref #v[r.o1, r.o2, r.o3, r.fpc, r.ffp, 0, 0, 0, 0, 0]
    memRead (r.fp * r.o1) r.r1 #v[r.p, 0, 0]
    memRead (r.fp * r.o3) r.r3 r.v3
    memRead (r.p * r.o2) r.r2
      #v[fbar * r.v3[0] + r.fpc * (Expression.const (g ^ 2) * r.pc) + r.ffp * r.fp,
         fbar * r.v3[1], fbar * r.v3[2]]
    pure next
  channelsWithRequirements := [StatePush.toRaw, MemPush.toRaw, BytecodePush.toRaw]
  requirementsChannelsLawful input offset := by

    simp only [circuit_norm, instructionStep, memRead, bytecodeRead, -BitVec.reduceNeg]
    tauto
  Spec := DerefSpec
  ProverAssumptions r data _ := ∃ next, DerefSpec r next data
  soundness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      instructionStep, memRead, bytecodeRead]
    obtain ⟨⟨ins, hdec⟩, h1, h3, h2⟩ := h_holds
    obtain ⟨_, _, _, _, _, _, _, _, hv3, _, _, _, _⟩ := h_input
    subst hv3

    obtain ⟨mode, rfl, hflags⟩ := decode_deref_eq_some_iff.mp hdec
    obtain ⟨h4, h5⟩ := Prod.ext_iff.mp hflags
    subst h4 h5
    rw [storeCoords_eval] at h2
    refine (deref_refines_iff _ _ _).mpr ⟨mode, ⟨rfl, h1, ?_⟩, ?_, rfl⟩
    · simpa only [Vector.getElem_map] using h3
    · simpa only [Vector.getElem_map] using h2
  completeness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      instructionStep, memRead, bytecodeRead]

    obtain ⟨next, h⟩ := h_assumptions
    obtain ⟨mode, ⟨hflags, h1, h3⟩, h2, -⟩ := (deref_refines_iff _ _ _).mp h
    obtain ⟨_, _, _, _, _, _, _, _, hv3, _, _, _, _⟩ := h_input
    subst hv3
    obtain ⟨h4, h5⟩ := Prod.ext_iff.mp hflags
    subst h4 h5
    rw [← storeCoords_eval] at h2
    exact ⟨⟨_, decode_entry (.deref _ _ _ mode)⟩, h1, h3, h2⟩

/-- The row of an execution of `DEREF o₁ o₂ o₃ mode` from `(pc, fp)` over the image `mem`: the
registers, the operands, the mode's flags, the pointer's low limb and the local word read back
from the image, and the counts as parameters. Noncomputable: it reads the image. -/
noncomputable def derefRowOf {κ : ℕ} (mem : MemImage κ) (pc fp o1 o2 o3 : K) (mode : DerefMode)
    (r1 r2 r3 rbc : K) : DerefRow K :=
  ⟨pc, fp, o1, o2, o3, (derefFlags mode).1, (derefFlags mode).2,
    (mem.limbsAt (fp * o1))[0], mem.limbsAt (fp * o3), r1, r2, r3, rbc⟩

/-- A valid execution of `DEREF o₁ o₂ o₃ mode` is represented by `derefRowOf`, with any counts:
the honest prover's row refines the relation, which is `ProverAssumptions` over the data. -/
theorem derefRowOf_refines {κ : ℕ} {mem : MemImage κ} {pc fp o1 o2 o3 : K} {mode : DerefMode}
    {next : Regs K} (hexec : execute mem ⟨pc, fp⟩ (.deref o1 o2 o3 mode) = some next)
    (r1 r2 r3 rbc : K) :
    DerefRefines mem (derefRowOf mem pc fp o1 o2 o3 mode r1 r2 r3 rbc) next := by
  have h := hexec
  simp only [execute, executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, u, hu, v3, hv3, -⟩ := h
  have hin := guard_eq_some hu
  refine ⟨mode, ⟨rfl, ?_, ?_⟩, hexec⟩
  · show mem.read (fp * o1) = some (E.ofLimbs (mem.limbsAt (fp * o1))[0] 0 0)
    rw [MemImage.limbsAt_getElem_zero hp, ofLimbs_of_isInK hin]; exact hp
  · show mem.read (fp * o3) = some (E.ofLimbs (mem.limbsAt (fp * o3))[0]
      (mem.limbsAt (fp * o3))[1] (mem.limbsAt (fp * o3))[2])
    rw [MemImage.ofLimbs_limbsAt hv3]; exact hv3

/-- Every valid `DEREF` execution has a satisfying row, from the execution alone: the
constraints of `main` hold of `derefRowOf` in the row environment over the data. -/
theorem deref_exec_complete {data : ProverData K} {pc fp o1 o2 o3 : K} {mode : DerefMode}
    {next : Regs K} (hexec : execute (imageOf data).2 ⟨pc, fp⟩ (.deref o1 o2 o3 mode) = some next)
    (r1 r2 r3 rbc : K) :
    ConstraintsHold.Completeness (rowEnv data)
      ((derefTable.main
        (const (derefRowOf (imageOf data).2 pc fp o1 o2 o3 mode r1 r2 r3 rbc))).operations 0) :=
  (derefTable.completeness 0 (rowEnv data) (const _)

    (by simp only [circuit_norm, derefTable, instructionStep, memRead, bytecodeRead,
      -BitVec.reduceNeg]) _
    ProvableType.eval_const_prover ⟨_, derefRowOf_refines hexec r1 r2 r3 rbc⟩).1

end LeanVmSecurity.Arithmetization

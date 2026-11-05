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

/-- The `JUMP` columns, in the order of `tables.rs:688-712`; the witnesses `w` and `b` are
local to the component. -/
structure JumpRow (F : Type) where
  /-- The program counter. -/
  pc : F
  /-- The frame pointer. -/
  fp : F
  /-- The operand `o_c`, naming the condition cell. -/
  oc : F
  /-- The operand `o_d`, naming the destination cell. -/
  od : F
  /-- The operand `o_f`, naming the frame cell. -/
  of : F
  /-- The condition `v_cond`, the low limb of the word at `fp · o_c`. -/
  vcond : F
  /-- The destination `v_pc`, the low limb of the word at `fp · o_d`. -/
  vpc : F
  /-- The frame `v_fp`, the low limb of the word at `fp · o_f`. -/
  vfp : F
  /-- The read count of the condition cell. -/
  rc : F
  /-- The read count of the destination cell. -/
  rd : F
  /-- The read count of the frame cell. -/
  rf : F
  /-- The read count of the bytecode entry at `pc`. -/
  rbc : F
  deriving ProvableStruct

/-- The two residuals force the indicator: `b = [c ≠ 0]` (specification §7.5). -/
theorem flags_sound {c w b : K} (h1 : b + c * w = 0) (h2 : c * (b + 1) = 0) :
    b = if c = 0 then 0 else 1 := by
  split_ifs with hc
  · subst hc
    rwa [zero_mul, add_zero] at h1
  · exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hc)

/-- The honest witnesses satisfy the two residuals: `w = c⁻¹` (or `0`) and `b = [c ≠ 0]`. -/
theorem flags_complete (c : K) :
    (if c = 0 then 0 else 1) + c * (if c = 0 then 0 else c⁻¹) = 0 ∧
      c * ((if c = 0 then 0 else 1) + 1) = 0 := by
  split_ifs with hc
  · subst hc
    exact ⟨by rw [zero_mul, add_zero], by rw [zero_mul]⟩
  · exact ⟨by rw [mul_inv_cancel₀ hc, CharTwo.add_self_eq_zero],
      by rw [CharTwo.add_self_eq_zero, mul_zero]⟩

/-- The row's bindings to an image: the three cells hold the row's `K` words. -/
structure JumpBindings {κ : ℕ} (mem : MemImage κ) (r : JumpRow K) : Prop where
  /-- The condition cell `fp · o_c` holds `v_cond`, a word in `K`. -/
  cond_eq : mem.read (r.fp * r.oc) = some (E.ofLimbs r.vcond 0 0)
  /-- The destination cell `fp · o_d` holds `v_pc`, a word in `K`. -/
  dest_eq : mem.read (r.fp * r.od) = some (E.ofLimbs r.vpc 0 0)
  /-- The frame cell `fp · o_f` holds `v_fp`, a word in `K`. -/
  frame_eq : mem.read (r.fp * r.of) = some (E.ofLimbs r.vfp 0 0)

/-- The relation a `JUMP` row refines: it is bound to the image, and from its registers the
machine executes the instruction it names, `JUMP o_c o_d o_f`, to `next` (the semantics'
`execute`). -/
structure JumpRefines {κ : ℕ} (mem : MemImage κ) (r : JumpRow K) (next : Regs K) : Prop where
  /-- The row is bound to the image. -/
  bindings : JumpBindings mem r
  /-- From the row's registers the machine executes `JUMP o_c o_d o_f` to `next`. -/
  exec_eq : execute mem ⟨r.pc, r.fp⟩ (.jump r.oc r.od r.of) = some next

/-- `JumpRefines`, expanded: the bindings, and the successor is `(v_pc, v_fp)` when the
condition is nonzero and the fall-through `(g·pc, fp)` otherwise. -/
theorem jump_refines_iff {κ : ℕ} (mem : MemImage κ) (r : JumpRow K) (next : Regs K) :
    JumpRefines mem r next ↔
      JumpBindings mem r ∧
        next = if r.vcond = 0 then Regs.next ⟨r.pc, r.fp⟩ else ⟨r.vpc, r.vfp⟩ := by
  constructor
  · rintro ⟨⟨hc, hd, hf⟩, hexec⟩
    refine ⟨⟨hc, hd, hf⟩, ?_⟩
    simp only [execute, executeWith, hc, hd, hf, Option.bind_eq_bind, Option.bind_some,
      guard_bind_eq_some_iff, isInK_ofLimbs, and_self, true_and, Option.pure_def,
      Option.some.injEq, ofLimbs_eq_zero_iff, limb_ofLimbs, Matrix.cons_val_zero] at hexec
    exact hexec.symm
  · rintro ⟨⟨hc, hd, hf⟩, rfl⟩
    refine ⟨⟨hc, hd, hf⟩, ?_⟩
    simp only [execute, executeWith, hc, hd, hf, Option.bind_eq_bind, Option.bind_some,
      guard_bind_eq_some_iff, isInK_ofLimbs, and_self, Option.pure_def, ofLimbs_eq_zero_iff,
      limb_ofLimbs, Matrix.cons_val_zero]

/-- The table's `Spec`: the row refines `JumpRefines` over the image the prover data names. No
program: the table is program-free. -/
def JumpSpec (r : JumpRow K) (next : Regs K) (data : ProverData K) : Prop :=
  JumpRefines (imageOf data).2 r next

set_option maxHeartbeats 800000 in
/-- The `JUMP` table (specification §7.5; `tables.rs:688-810`): the witnesses `w`, `b`, the two
residual constraints, the state pull and the push of the derived successor, the bytecode read
of `(JMP, o_c, o_d, o_f, 0, 0, 0, 0, 0, 0, 0)`, and the three single-limb reads. Returns the pushed
successor. -/
def jumpTable : GeneralFormalCircuit K JumpRow Regs where
  main r := do

    let w ← witness (.ite (r.vcond =? 0) 0 r.vcond⁻¹)
    let b ← witness (.ite (r.vcond =? 0) 0 1)
    assertZero (b + r.vcond * w)
    assertZero (r.vcond * (b + 1))
    let next : Var Regs K :=
      ⟨b * r.vpc + b * (Expression.const g * r.pc) + Expression.const g * r.pc,
        b * r.vfp + b * r.fp + r.fp⟩
    instructionStep r.pc r.fp r.rbc next .jump #v[r.oc, r.od, r.of, 0, 0, 0, 0, 0, 0, 0]
    memRead (r.fp * r.oc) r.rc #v[r.vcond, 0, 0]
    memRead (r.fp * r.od) r.rd #v[r.vpc, 0, 0]
    memRead (r.fp * r.of) r.rf #v[r.vfp, 0, 0]
    pure next
  channelsWithRequirements := [StatePush.toRaw, MemPush.toRaw, BytecodePush.toRaw]
  requirementsChannelsLawful input offset := by

    simp only [circuit_norm, instructionStep, memRead, bytecodeRead, -BitVec.reduceNeg]
    tauto
  Spec := JumpSpec
  ProverAssumptions r data _ := ∃ next, JumpSpec r next data
  soundness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      instructionStep, memRead, bytecodeRead]

    obtain ⟨hw, hb, -, hc, hd, hf⟩ := h_holds
    have hind := flags_sound hw hb
    refine (jump_refines_iff _ _ _).mpr ⟨⟨hc, hd, hf⟩, ?_⟩
    split_ifs at hind ⊢ with hc0
    · -- Not taken: `b = 0`, the successor is `(g·pc, fp)`.
      simp only [hind, zero_mul, zero_add, Regs.next]
    · -- Taken: `b = 1`, the successor is `(v_pc, v_fp)` since `x + x = 0`.
      simp only [hind, one_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  completeness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      instructionStep, memRead, bytecodeRead]

    obtain ⟨next, h⟩ := h_assumptions
    obtain ⟨hc, hd, hf⟩ := h.bindings
    obtain ⟨hw, hb⟩ := h_env
    rw [hw, hb]
    exact ⟨(flags_complete _).1, (flags_complete _).2, ⟨_, decode_entry (.jump _ _ _)⟩,
      hc, hd, hf⟩

/-- A witness program's conditional on a decided field equality is the conditional on the
equality of the evaluations. Applied before `circuit_norm` descends into the `decide` (the `↓`
below): rewriting underneath a `decide` leaves its `Decidable` instance behind, an ill-typed
term no later rewrite can touch. -/
private theorem ite_feq {α : Type} (ctx : Witgen.Ctx K) (x y : Witgen.FExpr K) (a b : α) :
    (if (Witgen.BExpr.feq x y).eval ctx = true then a else b) =
      if x.eval ctx = y.eval ctx then a else b := by
  simp only [Witgen.BExpr.eval_feq_iff]

/-- A prover environment uses the two local witnesses of a `JUMP` row exactly when slot
`offset` is the honest inverse and slot `offset + 1` the honest indicator of the condition. -/
theorem jump_env_iff (env : ProverEnvironment K) (offset : ℕ) (r : Var JumpRow K) :
    env.UsesLocalWitnessesCompleteness offset ((jumpTable.main r).operations offset) ↔
      env.get offset = (if (eval env r).vcond = 0 then 0 else (eval env r).vcond⁻¹) ∧
        env.get (offset + 1) = (if (eval env r).vcond = 0 then 0 else 1) := by

  obtain ⟨pc, fp, oc, od, of, vcond, vpc, vfp, rc, rd, rf, rbc⟩ := r
  dsimp only [jumpTable]
  simp only [↓ite_feq, circuit_norm, instructionStep, memRead, bytecodeRead, -BitVec.reduceNeg]

  exact Iff.rfl

/-- The honest prover environment of a `JUMP` row over `data`: slot `0` the inverse `w`, slot
`1` the indicator `b`, as the two witness programs compute them; the data; no hints. -/
def jumpEnv (data : ProverData K) (r : JumpRow K) : ProverEnvironment K :=
  ⟨⟨fun j ↦ if j = 0 then (if r.vcond = 0 then 0 else r.vcond⁻¹)
      else if j = 1 then (if r.vcond = 0 then 0 else 1) else 0, data⟩, default⟩

/-- The row of an execution of `JUMP o_c o_d o_f` from `(pc, fp)` over the image `mem`: the
registers, the operands, the three low limbs read back from the image, and the counts as
parameters. Noncomputable: it reads the image. -/
noncomputable def jumpRowOf {κ : ℕ} (mem : MemImage κ) (pc fp oc od of rc rd rf rbc : K) :
    JumpRow K :=
  ⟨pc, fp, oc, od, of, (mem.limbsAt (fp * oc))[0], (mem.limbsAt (fp * od))[0],
    (mem.limbsAt (fp * of))[0], rc, rd, rf, rbc⟩

/-- A valid execution of `JUMP o_c o_d o_f` is represented by `jumpRowOf`, with any counts: the
honest prover's row refines the relation, which is `ProverAssumptions` over the data. -/
theorem jumpRowOf_refines {κ : ℕ} {mem : MemImage κ} {pc fp oc od of : K} {next : Regs K}
    (hexec : execute mem ⟨pc, fp⟩ (.jump oc od of) = some next) (rc rd rf rbc : K) :
    JumpRefines mem (jumpRowOf mem pc fp oc od of rc rd rf rbc) next := by
  have h := hexec
  simp only [execute, executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, d, hd, f, hf, u, hu, -⟩ := h
  obtain ⟨hcK, hdK, hfK⟩ := guard_eq_some hu
  refine ⟨⟨?_, ?_, ?_⟩, hexec⟩
  · show mem.read (fp * oc) = some (E.ofLimbs (mem.limbsAt (fp * oc))[0] 0 0)
    rw [MemImage.limbsAt_getElem_zero hc, ofLimbs_of_isInK hcK]; exact hc
  · show mem.read (fp * od) = some (E.ofLimbs (mem.limbsAt (fp * od))[0] 0 0)
    rw [MemImage.limbsAt_getElem_zero hd, ofLimbs_of_isInK hdK]; exact hd
  · show mem.read (fp * of) = some (E.ofLimbs (mem.limbsAt (fp * of))[0] 0 0)
    rw [MemImage.limbsAt_getElem_zero hf, ofLimbs_of_isInK hfK]; exact hf

/-- Every valid `JUMP` execution has a satisfying row, witnesses included, from the execution
alone: the constraints of `main` hold of `jumpRowOf` in its honest environment over the data. -/
theorem jump_exec_complete {data : ProverData K} {pc fp oc od of : K} {next : Regs K}
    (hexec : execute (imageOf data).2 ⟨pc, fp⟩ (.jump oc od of) = some next) (rc rd rf rbc : K) :
    ConstraintsHold.Completeness
      (jumpEnv data (jumpRowOf (imageOf data).2 pc fp oc od of rc rd rf rbc))
      ((jumpTable.main
        (const (jumpRowOf (imageOf data).2 pc fp oc od of rc rd rf rbc))).operations 0) :=
  (jumpTable.completeness 0 (jumpEnv data _) (const _)

    (by rw [jump_env_iff, ProvableType.eval_const_prover]; exact ⟨rfl, rfl⟩) _
    ProvableType.eval_const_prover ⟨_, jumpRowOf_refines hexec rc rd rf rbc⟩).1

end LeanVmSecurity.Arithmetization

/-
Copyright (c) 2026 zkSecurity.
Adapted from leanerVM (Apache-2.0).
  LeanVmSecurity.Semantics.Step

  The registers, the source a `DEREF` stores, and one step of the machine.
-/

module

public import LeanVmSecurity.Semantics.Keccak
public import LeanVmSecurity.Semantics.Instruction

/-!
# Instruction execution

Every instruction checks its relation against one committed memory image. `executeWith`
is shared by the reference semantics and its executable checker. A failed read or relation has no successor.
-/

namespace LeanVmSecurity.Semantics

open LeanVmSecurity.Field

@[expose] public section

/-! ## Registers -/

/-- The program counter and frame pointer over a carrier `F`. -/
structure Regs (F : Type) where
  /-- The program counter: the address of the instruction to execute. -/
  pc : F
  /-- The frame pointer: the base of the current frame, an operand `o` naming `fp · o`. -/
  fp : F
  deriving Repr

/-- Register equality is decided coordinatewise without dependent transports. -/
instance {F : Type} [DecidableEq F] : DecidableEq (Regs F) := fun x y ↦
  decidable_of_iff (x.pc = y.pc ∧ x.fp = y.fp) (by cases x; cases y; simp)

/-- The fall-through successor `(g · pc, fp)`: the next bytecode slot, same frame (§2,
execution loop step 2). -/
def Regs.next (r : Regs K) : Regs K := ⟨g * r.pc, r.fp⟩

/-! ## `DEREF` -/

/-- The value a `DEREF` stores, by mode: the local cell `[o₃]`, the return address `g² · pc`,
or the frame pointer `fp`, the registers embedded in `E` (§2, `src(mode)`). -/
def derefSource : DerefMode → Regs K → E → E
  | .cell, _, v3 => v3
  | .pc, r, _ => ofK (g ^ 2 * r.pc)
  | .fp, r, _ => ofK r.fp

/-! ## The step -/

/-- The six arms of one instruction over a named reader `read`: read the cells the instruction
names, check its relation, and return the next registers; `none` on a failed read or a false
relation (§2, execution loop step 2, "execute inst"). The machine's step is `execute`, this
function at the image's reader `L.read`; the computable carrier (`LeanVmSecurity.Semantics.Executable`)
instantiates the same arms with its own reader, so the arms exist once. -/
def executeWith (read : K → Option E) (r : Regs K) : Instr → Option (Regs K)
  | .xor oA oB oC => do
    let vA ← read (r.fp * oA)
    let vB ← read (r.fp * oB)
    let vC ← read (r.fp * oC)
    guard (vC = vA + vB)
    pure r.next
  | .mulNative oA oB oC => do
    let vA ← read (r.fp * oA)
    let vB ← read (r.fp * oB)
    let vC ← read (r.fp * oC)
    guard (vC = vA * vB)
    pure r.next
  | .setConstant o k => do
    let v ← read (r.fp * o)
    guard (v = k)
    pure r.next
  | .deref o1 o2 o3 mode => do
    let p ← read (r.fp * o1)
    guard (IsInK p)
    let v3 ← read (r.fp * o3)
    let v2 ← read (p.limb 0 * o2)
    guard (v2 = derefSource mode r v3)
    pure r.next
  | .jump oc od of => do
    let c ← read (r.fp * oc)
    let d ← read (r.fp * od)
    let f ← read (r.fp * of)
    guard (IsInK c ∧ IsInK d ∧ IsInK f)
    pure (if c = 0 then r.next else ⟨d.limb 0, f.limb 0⟩)
  | .keccak om otail ob8 ocap oout oddIn oddOut => do
    let inputs ← readKeccakInputs read r.fp om otail ob8 ocap
    let outputs ← readCells read r.fp oout 13
    guard (KeccakCells oddIn oddOut inputs outputs)
    pure r.next

/-- Execute one instruction from registers `r` over the committed image `L`: the arms of
`executeWith` at the image's reader `MemImage.read`, which is what makes the specification
noncomputable (§2, execution loop step 2). -/
noncomputable def execute {κ : ℕ} (L : MemImage κ) (r : Regs K) : Instr → Option (Regs K) :=
  executeWith L.read r

/-- One step of the machine: fetch the instruction at `pc` and execute it (§2, execution loop
steps 1–2); `none` when the counter fetches nothing. -/
noncomputable def step {κ : ℕ} (prog : Program) (L : MemImage κ) (r : Regs K) :
    Option (Regs K) :=
  prog.fetch r.pc >>= execute L r

/-! ## Load-bearing lemmas -/

/-- A counter that fetches nothing steps nowhere. -/
theorem step_eq_none_of_fetch_eq_none {κ : ℕ} {prog : Program} {L : MemImage κ} {r : Regs K}
    (h : prog.fetch r.pc = none) : step prog L r = none := by
  rw [step, h]; rfl

/-- A step from a counter that fetches `ins` executes `ins`. -/
theorem step_of_fetch_eq_some {κ : ℕ} {prog : Program} {L : MemImage κ} {r : Regs K}
    {ins : Instr} (h : prog.fetch r.pc = some ins) : step prog L r = execute L r ins := by
  rw [step, h]; rfl

/-- A successful program step with a known fetched instruction executes that instruction. -/
theorem execute_of_step {κ : ℕ} {prog : Program} {L : MemImage κ} {r : Regs K} {ins : Instr}
    {next : Regs K} (hfetch : prog.fetch r.pc = some ins) (hstep : step prog L r = some next) :
    execute L r ins = some next := by
  rwa [step_of_fetch_eq_some hfetch] at hstep

end
end LeanVmSecurity.Semantics

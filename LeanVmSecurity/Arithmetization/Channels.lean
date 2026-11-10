/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6.
-/
module

public import LeanVmSecurity.Arithmetization.CleanField
public import LeanVmSecurity.Semantics.Step
public import LeanVmSecurity.Arithmetization.Bytecode
public import Clean.Circuit.Basic
public import Clean.Utils.Tactics.ProvableStructDeriving
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace LeanVmSecurity.Semantics

deriving instance ProvableStruct for Regs

end LeanVmSecurity.Semantics

namespace LeanVmSecurity.Arithmetization

open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The memory tuple after its separator: `(addr, count, v₀, v₁, v₂)`, a read of the word
`v = v₀ + v₁·y + v₂·y²` at address `addr` with count `count` (specification §6.2, §6.3). -/
structure MemMsg (F : Type) where
  /-- The address, `fp · o` for an operand `o`. -/
  addr : F
  /-- The read count, a power of `g`. -/
  count : F
  /-- The three limbs of the word. -/
  v : Vector F 3
  deriving ProvableStruct, DecidableEq

/-- The bytecode tuple after its separator: `(pc, count, opcode, op₁, …, op₁₀)`, a read of the
entry `(opcode, op₁, …, op₁₀)` of the canonical encoding at counter `pc` (specification §6.4). -/
structure BytecodeMsg (F : Type) where
  /-- The program counter, the entry's address. -/
  pc : F
  /-- The read count. -/
  count : F
  /-- The opcode, coordinate 3 of the tuple. -/
  opcode : F
  /-- The ten operand slots. -/
  op : Vector F 10
  deriving ProvableStruct, DecidableEq

/-- The prover-data table holding the memory image: one row of three limbs per word. The
program has no table: it is public. -/
def memDataName : String := "mem"

/-- The rows of the `"mem"` table. -/
def memRows (data : ProverData K) : Array (Vector K 3) := data.tables memDataName 3

/-- The memory image named by the prover data: `κ` is the floor logarithm of the `"mem"` row
count, capped at `maxLogMem`, word `i` is row `i` as limbs `(c₀, c₁, c₂)`, and a missing row
reads as `0`. Rows at indices from `2^κ` on are dropped; `WellShapedData` is the shape under
which there are none. -/
def imageOf (data : ProverData K) : (κ : ℕ) × MemImage κ :=
  ⟨min (Nat.log 2 (memRows data).size) maxLogMem,
    fun i ↦ (((memRows data)[(i : ℕ)]?).map fun v ↦ E.ofLimbs v[0] v[1] v[2]).getD 0⟩

/-- The prover data is well shaped: the `"mem"` table has exactly the `2^κ` rows of its image,
that is, its row count is a power of two within the cap `2^maxLogMem` (`wellShapedData_iff`),
so that `imageOf` drops nothing. -/
structure WellShapedData (data : ProverData K) : Prop where
  /-- The `"mem"` table has `2^κ` rows. -/
  memRows_size : (memRows data).size = 2 ^ (imageOf data).1

/-- The state pull, separator `g^0`. A pulled state need not be reachable. -/
def StatePull : Channel K Regs where
  name := "st.pull"
  Guarantees _ _ := True

/-- The state push, separator `g^0`. -/
def StatePush : Channel K Regs where
  name := "st.push"
  Guarantees _ _ := True

/-- The memory pull, separator `g^1`: a pulled tuple is a correct read of the image named by
the prover data (specification Theorem 6.4 and Corollary 6.5). -/
def MemPull : Channel K MemMsg where
  name := "mem.pull"
  Guarantees m data := (imageOf data).2.read m.addr = some (E.ofLimbs m.v[0] m.v[1] m.v[2])

/-- The memory push, separator `g^1`. -/
def MemPush : Channel K MemMsg where
  name := "mem.push"
  Guarantees _ _ := True

/-- The bytecode pull, separator `g^2`: the tuple canonically decodes, enforcing legal DEREF modes and Boolean Keccak layouts. The global bytecode lookup additionally binds it to the public program at the pulled counter. -/
def BytecodePull : Channel K BytecodeMsg where
  name := "bc.pull"
  Guarantees b _ := ∃ ins, decode (#v[b.opcode] ++ b.op) = some ins

/-- The bytecode push, separator `g^2`. -/
def BytecodePush : Channel K BytecodeMsg where
  name := "bc.push"
  Guarantees _ _ := True

/-- A memory read of the word `v` at `addr` with count `count`: pull `(addr, count, v)`, push
`(addr, g·count, v)` (specification §6.2 "Flush rules"; `tables.rs:159-166`). The pull is a
`Channel.pull`, so that a soundness proof may assume `MemPull.Guarantees` of it. -/
def memRead (addr count : Expression K) (v : Vector (Expression K) 3) : Circuit K Unit := do
  MemPull.pull ⟨addr, count, v⟩
  MemPush.push ⟨addr, Expression.const g * count, v⟩

/-- A bytecode read of the entry `(opcode, op)` at counter `pc` with count `count`: pull
`(pc, count, opcode, op)`, push `(pc, g·count, opcode, op)` (specification §6.2, §6.4;
`tables.rs:145-152`). -/
def bytecodeRead (pc count opcode : Expression K) (op : Vector (Expression K) 10) :
    Circuit K Unit := do
  BytecodePull.pull ⟨pc, count, opcode, op⟩
  BytecodePush.push ⟨pc, Expression.const g * count, opcode, op⟩

/-- The domain separator of a channel (specification §5.1 "Domain separation";
`tables.rs:90-92`): `g^0` for the state pair, `g^1` for memory, `g^2` for bytecode, and `0`,
which is no separator, for any other channel. -/
def channelSep (c : RawChannel K) : K :=
  if c.name = StatePull.name ∨ c.name = StatePush.name then gpow 0
  else if c.name = MemPull.name ∨ c.name = MemPush.name then gpow 1
  else if c.name = BytecodePull.name ∨ c.name = BytecodePush.name then gpow 2
  else 0

/-- The sixteen-slot bus tuple of a message on a channel: the channel's separator, then the
message's elements in order, then zeros (specification §5.1, `05-arithmetization.tex:12`). -/
def busTuple (c : RawChannel K) (msg : List K) : Vector K 16 :=
  let m := fun j : ℕ ↦ msg.getD j 0
  #v[channelSep c, m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8, m 9, m 10, m 11, m 12, m 13,
    m 14]

/-- A state message flattens to `[pc, fp]` (specification §6.1). -/
theorem regs_toElements (s : Regs K) : (toElements s).toList = [s.pc, s.fp] := by
  obtain ⟨pc, fp⟩ := s
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]

/-- A memory message flattens to `[addr, count, v₀, v₁, v₂]` (specification §6.2). -/
theorem memMsg_toElements (m : MemMsg K) :
    (toElements m).toList = [m.addr, m.count] ++ m.v.toList := by
  obtain ⟨addr, count, v⟩ := m
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]

/-- A bytecode message flattens to `[pc, count, opcode, op₁, …, op₁₀]` (specification §6.4). -/
theorem bytecodeMsg_toElements (b : BytecodeMsg K) :
    (toElements b).toList = [b.pc, b.count, b.opcode] ++ b.op.toList := by
  obtain ⟨pc, count, opcode, op⟩ := b
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]

/-- Slot `0` of a bus tuple is the separator and slot `j + 1` is element `j` of the message,
`0` past its end. -/
theorem busTuple_getElem (c : RawChannel K) (msg : List K) (j : ℕ) (hj : j < 16) :
    (busTuple c msg)[j] = if j = 0 then channelSep c else msg.getD (j - 1) 0 := by
  interval_cases j <;> simp [busTuple]

/-- Well shaped means: the `"mem"` table's row count is a power of two within its cap,
`2^maxLogMem`. -/
theorem wellShapedData_iff (data : ProverData K) :
    WellShapedData data ↔ ∃ κ ≤ maxLogMem, (memRows data).size = 2 ^ κ := by
  constructor
  · rintro ⟨hm⟩
    exact ⟨_, Nat.min_le_right _ _, hm⟩
  · rintro ⟨κ, hκ, hκm⟩
    refine ⟨?_⟩
    show (memRows data).size = 2 ^ min (Nat.log 2 (memRows data).size) maxLogMem
    rw [hκm, Nat.log_pow (by norm_num), Nat.min_eq_left hκ]

/-- Under the shape, every index of the image is a row of the `"mem"` table. -/
theorem WellShapedData.memIndex_lt {data : ProverData K} (h : WellShapedData data)
    (i : Fin (2 ^ (imageOf data).1)) : (i : ℕ) < (memRows data).size := by
  rw [h.memRows_size]; exact i.isLt

/-- Under the shape, word `i` of the image is row `i` of the `"mem"` table, as limbs. -/
theorem imageOf_apply {data : ProverData K} (h : WellShapedData data)
    (i : Fin (2 ^ (imageOf data).1)) {v : Vector K 3}
    (hv : (memRows data)[(i : ℕ)]'(h.memIndex_lt i) = v) :
    (imageOf data).2 i = E.ofLimbs v[0] v[1] v[2] := by
  simp [imageOf, Array.getElem?_eq_getElem (h.memIndex_lt i), hv]

end LeanVmSecurity.Arithmetization

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeFullBufferRefinement
public import LeanVmSecurity.Prover.Fast.NativePackedExt

/-! Complete native-builder equality, including its packed representation and stable placements. -/

set_option backward.isDefEq.respectTransparency true

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance BF64
attribute [local irreducible] List.foldl

/-- Decode the native builder's contiguous little-endian words into reference field coordinates. -/
def wordArray (bytes : ByteArray) : Array K :=
  Array.ofFn fun i : Fin (bytes.size / 8) =>
    (Word.mk ((bytes.getUInt32LE! (8 * i.val)).toUInt64 |||
      ((bytes.getUInt32LE! (8 * i.val + 4)).toUInt64 <<< 32))).toField

/-- The complete transition model retains its explicit committed byte capacity. -/
theorem fullBuffer_size (memoryLog capacity : Nat) (prog : Program) (machine : Machine n)
    (fits : (ByteArray.zeros (8 * capacity)).size < USize.size) :
    (fullBuffer memoryLog capacity prog machine fits).data.size = 8 * capacity := by
  unfold fullBuffer
  rw [emitSteps_size, preparePieces_size, ByteArray.size_zeros]

/-- The actual native builder equals the complete transition model at the exact reference committed capacity. -/
theorem stack_eq_fullBuffer (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) :
    stack memoryLog prog machine =
      if fits : (ByteArray.zeros (8 * committedLength ((machine.view memoryLog).witness prog))).size < USize.size then
        .ok (fullBuffer memoryLog (committedLength ((machine.view memoryLog).witness prog)) prog machine fits).data
      else .error .shape := by
  rw [stack_eq_builderModel]
  simp only [builderModel, builder_layout_get! prog machine cap, Fast.stackLog_eq,
    ← liveWords_length _ (view_wellShaped machine cap)]
  rfl

/-- Every decoded word and padding word of the actual direct builder equals the specification's committed stack. -/
theorem stack_eq_packedStack (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (built : WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (addressed : machine.Addressed machine.book) (bytes : ByteArray)
    (success : stack memoryLog prog machine = .ok bytes) :
    wordArray bytes = packedStack ((machine.view memoryLog).witness prog) := by
  rw [stack_eq_fullBuffer prog machine cap] at success
  split at success
  · next fits =>
    cases success
    unfold wordArray
    rw [fullBuffer_size, Nat.mul_div_right _ (by decide : 0 < 8)]
    exact fullBuffer_eq_packedStack prog machine cap hf bound built addressed fits
  · cases success

/-- The native builder's bytes are exactly the canonical little-endian packing of the reference stack. -/
theorem stack_eq_packedBytes (prog : Program) (machine : Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (built : WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (addressed : machine.Addressed machine.book) (bytes : ByteArray)
    (success : stack memoryLog prog machine = .ok bytes) :
    let w := (machine.view memoryLog).witness prog
    bytes = (Packed.ofFn (committedLength w)
      (fun i => Word.ofField ((packedStack w)[i.val]?.getD 0))).val.bytes := by
  rw [stack_eq_fullBuffer prog machine cap] at success
  split at success
  · next fits =>
    cases success
    let result := fullBuffer memoryLog (committedLength ((machine.view memoryLog).witness prog)) prog machine fits
    let actual : Packed.Buffer (committedLength ((machine.view memoryLog).witness prog)) :=
      ⟨⟨_, result.data, fullBuffer_size ..⟩, rfl⟩
    change actual.val.bytes = _
    apply packed_bytes_ext actual
    intro i
    apply Word.toField_injective
    rw [Packed.read_ofFn, Word.toField_ofField]
    have bounded : 8 * committedLength ((machine.view memoryLog).witness prog) < USize.size := by
      simpa only [ByteArray.size_zeros] using fits
    have represented : asBytes actual bounded = result := asBytes_repack result (fullBuffer_size ..)
    rw [← wordAt_asBytes actual bounded i, represented]
    have equal := congrArg (fun a : Array K => a[i.val]?.getD 0)
      (fullBuffer_eq_packedStack prog machine cap hf bound built addressed fits)
    simpa only [Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some] using equal
  · cases success

/-- Every stack built from a successful native execution equals the complete specification stack. -/
theorem execute_stack_eq (code : Executable) (input : PublicInput) (memoryLog fuel : Nat)
    (hf : 24 * 2 ^ memoryLog < USize.size) (machine : Machine (2 ^ memoryLog))
    (executed : execute code input memoryLog fuel = .ok machine) (bytes : ByteArray)
    (stacked : stack memoryLog code.program machine = .ok bytes) :
    wordArray bytes = packedStack ((machine.view memoryLog).witness code.program) := by
  obtain ⟨built, addressed⟩ := execute_addressed code input memoryLog fuel hf machine executed
  have admitted := execute_admitted code input memoryLog fuel machine executed
  simp only [Bool.and_eq_true, decide_eq_true_eq] at admitted
  have cap := admitted.1.1.1.2
  have bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1 := by
    have small : 2 ^ memoryLog ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) cap
    omega
  exact stack_eq_packedStack code.program machine cap hf bound built addressed bytes stacked

end LeanVmSecurity.Prover.Fast.Native

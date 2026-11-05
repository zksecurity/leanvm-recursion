/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Soundness
meta import LeanVmSecurity.Arithmetization.Soundness

/-! Bytecode width, legal store/layout flags, and all Keccak cell coordinates are checked against the semantic layouts. -/

namespace LeanVmSecurityTests.Arithmetization

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

#guard (entry (.xor 1 g (gpow 2))).toArray.size = 11
#guard (encodeSlots (.xor 1 g (gpow 2)))[14] = 0
#guard decode #v[Opcode.deref.code, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] = none
#guard decode #v[Opcode.xor.code, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1] = none
#guard decode #v[Opcode.keccak.code, 1, 1, 1, 1, 1, 1, 1, 1, g, 0] = none
#guard ([false, true].all fun oddIn ↦ [false, true].all fun oddOut ↦
  let ins := Instr.keccak (fun i ↦ gpow i) (gpow 4) (gpow 8) (gpow 9) (gpow 16) oddIn oddOut
  decode (entry ins) = some ins)
#guard (List.range 14).map jumpCircuitColumn = [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 8, 9]
#guard size KeccakRow = 115
#guard keccakCommittedColumns = 90
#guard ([false, true].all fun odd ↦ (List.finRange 13).all fun c ↦
  let lanes := Vector.ofFn (fun i : Fin 25 ↦ K.ofBits (i.val + 1))
  let v := keccakCell lanes (if odd then 1 else 0) 0 c
  E.ofLimbs v[0] v[1] v[2] = stateToCells odd (keccakLaneState lanes) c)

#guard ([false, true].all fun odd ↦ (List.finRange 25).all fun i ↦
  let lanes := Vector.ofFn (fun j : Fin 25 ↦ K.ofBits (j.val + 1))
  let cells := fun c ↦
    let v := keccakCell lanes (if odd then 1 else 0) (K.ofBits 99) c
    E.ofLimbs v[0] v[1] v[2]
  cellsToState odd cells i = keccakLaneState lanes i)

end LeanVmSecurityTests.Arithmetization

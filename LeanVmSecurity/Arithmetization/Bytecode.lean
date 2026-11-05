/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6.
-/
module

public import LeanVmSecurity.Semantics.Instruction

namespace LeanVmSecurity.Arithmetization

open LeanVmSecurity.Field LeanVmSecurity.Semantics

@[expose] public section

/-- The `DEREF` store-mode flags `(f_pc, f_fp)`: `cell ↦ (0, 0)`, `pc ↦ (1, 0)`, `fp ↦ (0, 1)`
(`isa.rs:69-78`; specification §7.4). -/
def derefFlags : DerefMode → K × K
  | .cell => (0, 0)
  | .pc => (1, 0)
  | .fp => (0, 1)

/-- The store mode of a flag pair, if it is one of the three. -/
def derefMode? (fpc ffp : K) : Option DerefMode :=
  [DerefMode.cell, .pc, .fp].find? (derefFlags · = (fpc, ffp))

/-- The bus entry of an instruction, `(opcode, op₁, …, op₁₀)`: slots 3–13 of specification §8.1,
the eleven public bytecode coordinates of §6.4. -/
def entry : Instr → Vector K 11
  | .xor oA oB oC => #v[Opcode.xor.code, oA, oB, oC, 0, 0, 0, 0, 0, 0, 0]
  | .mulNative oA oB oC => #v[Opcode.mulNative.code, oA, oB, oC, 0, 0, 0, 0, 0, 0, 0]
  | .setConstant o k => #v[Opcode.setConstant.code, o, k.limb 0, k.limb 1, k.limb 2, 0, 0, 0, 0, 0, 0]
  | .deref o1 o2 o3 mode =>
      #v[Opcode.deref.code, o1, o2, o3, (derefFlags mode).1, (derefFlags mode).2, 0, 0, 0, 0, 0]
  | .jump oc od of => #v[Opcode.jump.code, oc, od, of, 0, 0, 0, 0, 0, 0, 0]
  | .keccak om otail ob8 ocap oout oddIn oddOut =>
      #v[Opcode.keccak.code, om 0, om 1, om 2, om 3, otail, ob8, ocap, oout,
        if oddIn then 1 else 0, if oddOut then 1 else 0]

/-- The sixteen slots of an instruction (specification §8.1): the entry at slots 3–13, zero
elsewhere. -/
def encodeSlots (i : Instr) : Vector K 16 :=
  let e := entry i
  #v[0, 0, 0, e[0], e[1], e[2], e[3], e[4], e[5], e[6], e[7], e[8], e[9], e[10], 0, 0]

/-- The opcode of a code, if it is one of the six. -/
def opcode? (a : K) : Option Opcode :=
  [Opcode.xor, .mulNative, .setConstant, .deref, .jump, .keccak].find? (·.code = a)

/-- Read an entry back as an instruction: the exact inverse of `entry` (`decode_eq_some_iff`);
`none` on an unknown opcode, on a flag pair that is no mode, or on a nonzero spare slot. -/
def decode (v : Vector K 11) : Option Instr :=
  match opcode? v[0] with
  | some .xor =>
      if v[4] = 0 ∧ v[5] = 0 ∧ v[6] = 0 ∧ v[7] = 0 ∧ v[8] = 0 ∧ v[9] = 0 ∧ v[10] = 0 then some (.xor v[1] v[2] v[3]) else none
  | some .mulNative =>
      if v[4] = 0 ∧ v[5] = 0 ∧ v[6] = 0 ∧ v[7] = 0 ∧ v[8] = 0 ∧ v[9] = 0 ∧ v[10] = 0 then some (.mulNative v[1] v[2] v[3])
      else none
  | some .setConstant =>
      if v[5] = 0 ∧ v[6] = 0 ∧ v[7] = 0 ∧ v[8] = 0 ∧ v[9] = 0 ∧ v[10] = 0 then some (.setConstant v[1] (E.ofLimbs v[2] v[3] v[4]))
      else none
  | some .deref =>
      match derefMode? v[4] v[5] with
      | some mode => if v[6] = 0 ∧ v[7] = 0 ∧ v[8] = 0 ∧ v[9] = 0 ∧ v[10] = 0 then some (.deref v[1] v[2] v[3] mode) else none
      | none => none
  | some .jump =>
      if v[4] = 0 ∧ v[5] = 0 ∧ v[6] = 0 ∧ v[7] = 0 ∧ v[8] = 0 ∧ v[9] = 0 ∧ v[10] = 0 then some (.jump v[1] v[2] v[3]) else none
  | some .keccak =>
      if (v[9] = 0 ∨ v[9] = 1) ∧ (v[10] = 0 ∨ v[10] = 1) then
        some (.keccak ![v[1], v[2], v[3], v[4]] v[5] v[6] v[7] v[8]
          (decide (v[9] = 1)) (decide (v[10] = 1)))
      else none
  | none => none

/-- A four-vector is its four entries. -/
private theorem vecCons_apply (om : Fin 4 → K) : ![om 0, om 1, om 2, om 3] = om := by
  funext i
  fin_cases i <;> rfl

/-- The flags of a mode decode to that mode. -/
theorem derefMode?_flags (m : DerefMode) :
    derefMode? (derefFlags m).1 (derefFlags m).2 = some m := by
  cases m <;> simp [derefMode?, derefFlags]

/-- A flag pair decodes to a mode exactly when it is that mode's flags. -/
theorem derefMode?_eq_some_iff {fpc ffp : K} {m : DerefMode} :
    derefMode? fpc ffp = some m ↔ (fpc, ffp) = derefFlags m := by
  constructor
  · intro h
    unfold derefMode? at h
    have hm := List.find?_some h
    exact (of_decide_eq_true hm).symm
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    exact derefMode?_flags m

/-- The code of an opcode decodes to that opcode. -/
theorem opcode?_code (o : Opcode) : opcode? o.code = some o := by
  cases o <;> simp [opcode?, Opcode.code_injective.eq_iff]

/-- A word decodes to an opcode exactly when it is that opcode's code. -/
theorem opcode?_eq_some_iff {a : K} {o : Opcode} : opcode? a = some o ↔ a = o.code := by
  constructor
  · intro h
    unfold opcode? at h
    have hm := List.find?_some h
    exact (of_decide_eq_true hm).symm
  · rintro rfl
    exact opcode?_code o

/-- Slot 3 is the opcode. -/
theorem entry_getElem_zero (i : Instr) : (entry i)[0] = i.opcode.code := by
  cases i <;> rfl

/-- Every instruction's entry decodes to it. -/
theorem decode_entry (i : Instr) : decode (entry i) = some i := by
  cases i with
  | keccak om otail ob8 ocap oout oddIn oddOut =>
    have h := vecCons_apply om
    cases oddIn <;> cases oddOut <;> simp [decode, entry, opcode?_code, h]
  | _ => simp [decode, entry, opcode?_code, derefMode?_flags, ofLimbs_limb]

/-- `decode` is the exact inverse of `entry`: a vector decodes to an instruction only when it is
that instruction's entry. -/
theorem decode_eq_some_iff {v : Vector K 11} {i : Instr} : decode v = some i ↔ v = entry i := by
  constructor
  · intro h
    unfold decode at h
    rcases hop : opcode? v[0] with _ | op
    · rw [hop] at h
      cases h
    · rw [hop] at h
      rw [opcode?_eq_some_iff] at hop
      cases op <;> dsimp only at h
      case deref =>
        rcases hm : derefMode? v[4] v[5] with _ | mode
        · rw [hm] at h
          cases h
        · rw [hm] at h
          dsimp only at h
          rw [derefMode?_eq_some_iff, Prod.mk.injEq] at hm
          split_ifs at h with hz
          cases h
          refine Vector.ext fun j hj ↦ ?_
          interval_cases j <;> simp [entry, hop, hm.1, hm.2, hz]
      case keccak =>
        split_ifs at h with hz
        obtain ⟨h9, h10⟩ := hz
        rcases h9 with h9 | h9 <;> rcases h10 with h10 | h10
        all_goals
          cases h
          refine Vector.ext fun j hj ↦ ?_
          interval_cases j <;> simp [entry, hop, h9, h10]
      all_goals
        split_ifs at h with hz
        cases h
        refine Vector.ext fun j hj ↦ ?_
        interval_cases j <;> simp [entry, hop, hz]
  · rintro rfl
    exact decode_entry i

/-- A vector decodes to nothing exactly when it is no instruction's entry. -/
theorem decode_eq_none_iff {v : Vector K 11} : decode v = none ↔ ∀ i, v ≠ entry i := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, decode_eq_some_iff]

/-- A `DEREF` tuple with free flags decodes exactly to the `DEREF` with its operands and the store
mode whose flags it carries; a pair that is no mode's decodes to nothing. -/
theorem decode_deref_eq_some_iff {o1 o2 o3 fpc ffp : K} {i : Instr} :
    decode #v[Opcode.deref.code, o1, o2, o3, fpc, ffp, 0, 0, 0, 0, 0] = some i ↔
      ∃ mode, i = .deref o1 o2 o3 mode ∧ (fpc, ffp) = derefFlags mode := by
  simp only [decode, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, opcode?_code, and_self, ite_true]
  constructor
  · intro h
    rcases hm : derefMode? fpc ffp with _ | mode
    · rw [hm] at h
      cases h
    · rw [hm, Option.some.injEq] at h
      exact ⟨mode, h.symm, derefMode?_eq_some_iff.mp hm⟩
  · rintro ⟨mode, rfl, hf⟩
    rw [derefMode?_eq_some_iff.mpr hf]

/-- Distinct instructions have distinct entries. -/
theorem entry_injective : Function.Injective entry := by
  intro i j h
  have hi := decode_entry i
  rw [h, decode_entry] at hi
  exact (Option.some.inj hi).symm

/-- The sixteen slots: the entry at slots 3–13, zero elsewhere (specification §8.1). -/
theorem encodeSlots_getElem (i : Instr) (j : ℕ) (hj : j < 16) :
    (encodeSlots i)[j] = if h : 3 ≤ j ∧ j < 14 then (entry i)[j - 3] else 0 := by
  interval_cases j <;> simp [encodeSlots]

end
end LeanVmSecurity.Arithmetization

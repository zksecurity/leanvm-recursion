/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Commit.Bytes
public import LeanVmSecurity.Arithmetization.Bytecode

/-! The seed commits the sixteen coordinate-major bytecode columns, including every zero slot. -/

namespace LeanVmSecurity.Commit
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
set_option autoImplicit false
@[expose] public section

/-- The public bytecode table, with instruction indices varying before the sixteen slot indices. -/
def programWords (prog : Program) : List K :=
  (List.ofFn fun slot : Fin 16 =>
    List.ofFn fun row : Fin (2 ^ prog.logSize) => (encodeSlots (prog.code row))[slot.val]).flatten

/-- The seed's program bytes: all stacked words, each in eight-byte little-endian order. -/
def programBytes (prog : Program) : ByteArray := leafBytes (programWords prog)

/-- Read one instruction coordinate without constructing either encoding vector. -/
def entryWord (instruction : Instr) (coordinate : Fin 11) : K :=
  match instruction with
  | .xor a b c => match coordinate.val with
    | 0 => Opcode.xor.code | 1 => a | 2 => b | 3 => c | _ => 0
  | .mulNative a b c => match coordinate.val with
    | 0 => Opcode.mulNative.code | 1 => a | 2 => b | 3 => c | _ => 0
  | .setConstant a k => match coordinate.val with
    | 0 => Opcode.setConstant.code | 1 => a | 2 => k.limb 0 | 3 => k.limb 1
    | 4 => k.limb 2 | _ => 0
  | .deref a b c mode => match coordinate.val with
    | 0 => Opcode.deref.code | 1 => a | 2 => b | 3 => c
    | 4 => (derefFlags mode).1 | 5 => (derefFlags mode).2 | _ => 0
  | .jump a b c => match coordinate.val with
    | 0 => Opcode.jump.code | 1 => a | 2 => b | 3 => c | _ => 0
  | .keccak om tail b8 cap out oddIn oddOut => match coordinate.val with
    | 0 => Opcode.keccak.code | 1 => om 0 | 2 => om 1 | 3 => om 2 | 4 => om 3
    | 5 => tail | 6 => b8 | 7 => cap | 8 => out
    | 9 => if oddIn then 1 else 0 | _ => if oddOut then 1 else 0

/-- Direct instruction-coordinate reads retain all opcode, operand and flag encodings. -/
theorem entryWord_eq (instruction : Instr) (coordinate : Fin 11) :
    entryWord instruction coordinate = (entry instruction)[coordinate.val] := by
  fin_cases coordinate <;> cases instruction <;> rfl

/-- Read one public bytecode slot, including its five padding coordinates. -/
def programSlot (instruction : Instr) (slot : Fin 16) : K :=
  if h : 3 ≤ slot.val ∧ slot.val < 14 then entryWord instruction ⟨slot.val-3, by omega⟩ else 0

/-- Direct slot reads preserve the sixteen-column public table. -/
theorem programSlot_eq (instruction : Instr) (slot : Fin 16) :
    programSlot instruction slot = (encodeSlots instruction)[slot.val] := by
  fin_cases slot <;> simp only [programSlot, entryWord_eq] <;> rfl

/-- Serialize the column-major program image directly into its output buffer. -/
def programBytesStream (prog : Program) : ByteArray :=
  Fin.foldl 16 (fun out slot =>
    Fin.foldl (2^prog.logSize) (fun out row =>
      appendWord out (laneWord (programSlot (prog.code row) slot))) out) ByteArray.empty

/-- Direct column traversal preserves the exact statement-bound program image. -/
@[csimp] theorem programBytes_code : programBytes = programBytesStream := by
  funext prog
  have foldOfFn {α β : Type} {n : Nat} (f : β → α → β) (xs : Fin n → α) (out : β) :
      (List.ofFn xs).foldl f out = Fin.foldl n (fun out i => f out (xs i)) out := by
    rw [Fin.foldl_eq_finRange_foldl, List.finRange]
    have mapped : List.ofFn xs = (List.ofFn (fun i : Fin n => i)).map xs := by
      rw [List.map_ofFn]; rfl
    rw [mapped, List.foldl_map]
  simp only [programBytes, leafBytes_code, leafBytesStream, programWords,
    List.foldl_flatten, foldOfFn, programBytesStream, programSlot_eq]

/-- The public table includes sixteen complete columns. -/
theorem programWords_length (prog : Program) : (programWords prog).length = 16 * 2 ^ prog.logSize := by
  simp only [programWords, List.length_flatten, List.map_ofFn, Function.comp_def, List.length_ofFn,
    List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Serialized bytecode has exactly 128 bytes per instruction. -/
theorem programBytes_size (prog : Program) : (programBytes prog).size = 128 * 2 ^ prog.logSize := by
  simp only [programBytes, leafBytes, ByteArray.size, List.size_toArray, List.length_flatMap,
    wordBytes_length, List.map_const', List.sum_replicate, smul_eq_mul, programWords_length]
  omega

/-- Fixed-width rectangular tables retain both coordinate orders under flattening. -/
theorem rectangular_injective {α : Type} (columns rows : ℕ) : Function.Injective
    (fun values : Fin columns → Fin rows → α =>
      (List.ofFn fun column => List.ofFn (values column)).flatten) := by
  induction columns with
  | zero => intro a b _; exact Subsingleton.elim _ _
  | succ columns ih =>
      intro a b equal
      simp only [List.ofFn_succ, List.flatten_cons] at equal
      obtain ⟨head, tail⟩ := List.append_inj equal (by simp only [List.length_ofFn])
      have head := List.ofFn_injective head
      have tail := ih tail
      funext column
      exact Fin.cases head (fun i => congrFun tail i) column

/-- Index a concatenation of blocks of one fixed width. -/
theorem flatMap_getD {α β : Type} (encode : α → List β) (width : ℕ)
    (length : ∀ a, (encode a).length = width) (xs : List α) (i : Fin xs.length)
    (j : Fin width) (zero : β) :
    (xs.flatMap encode).getD (width * i.val + j.val) zero = (encode xs[i.val]).getD j.val zero := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero,
          List.flatMap_cons, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simpa only [length a] using j.isLt)]
      · simp only [Fin.val_succ, List.getElem_cons_succ, List.flatMap_cons,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [length a]; exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_right width (Nat.succ_pos _))), length a]
        have index : width * (i.val + 1) + j.val - width = width * i.val + j.val := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [index]
        exact ih i

/-- Little-endian reads recover every serialized field word. -/
theorem readWord_leafBytes (xs : List K) (i : Fin xs.length) :
    readWord (leafBytes xs) (8 * i.val) = laneWord xs[i.val] := by
  apply word_eq_of_bytes
  intro j
  rw [readWord_byte]
  have byte := flatMap_getD wordBytes 8 wordBytes_length xs i j 0
  have bound : 8 * i.val + j.val < (leafBytes xs).size := by
    simp only [leafBytes, ByteArray.size, List.size_toArray, List.length_flatMap,
      wordBytes_length, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  simp only [leafBytes, ByteArray.size] at bound ⊢
  rw [getElem!_pos _ (8 * i.val + j.val) bound]
  change ((xs.flatMap wordBytes).toArray)[8 * i.val + j.val] = _
  rw [List.getElem_toArray]
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      simpa only [List.size_toArray] using bound), Option.getD_some, wordBytes,
    List.getElem?_map, List.getElem?_range j.isLt, Option.map_some] using byte

/-- Coordinate-major indexing recovers the specified instruction slot. -/
theorem programWords_getD (prog : Program) (slot : Fin 16) (row : Fin (2 ^ prog.logSize)) :
    (programWords prog).getD (slot.val * 2 ^ prog.logSize + row.val) 0 =
      (encodeSlots (prog.code row))[slot.val] := by
  unfold programWords
  have value := flatMap_getD (fun f : Fin (2 ^ prog.logSize) → K => List.ofFn f)
    (2 ^ prog.logSize) (fun _ => List.length_ofFn) (List.ofFn fun s : Fin 16 =>
      fun r : Fin (2 ^ prog.logSize) => (encodeSlots (prog.code r))[s.val])
    ⟨slot.val, by simp only [List.length_ofFn]; exact slot.isLt⟩ row 0
  simpa only [List.flatMap_def, List.map_ofFn, Function.comp_def, Nat.mul_comm, List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, row.isLt, ↓reduceDIte, Option.getD_some, Fin.eta] using value

/-- The stacked public table uniquely determines the semantic program, including its dimension. -/
theorem programWords_injective : Function.Injective programWords := by
  intro a b equal
  have sizes := congrArg List.length equal
  rw [programWords_length, programWords_length] at sizes
  have logs : a.logSize = b.logSize := by
    have powers : 2 ^ a.logSize = 2 ^ b.logSize := by omega
    exact Nat.pow_right_injective (by decide : 1 < 2) powers
  cases a with
  | mk ka capa codea => cases b with
    | mk kb capb codeb =>
      dsimp only at logs
      subst kb
      have columns := rectangular_injective 16 (2 ^ ka) equal
      have codes : codea = codeb := by
        funext row
        apply entry_injective
        apply Vector.ext
        intro j hj
        have value := congrFun (congrFun columns ⟨j + 3, by omega⟩) row
        simpa only [encodeSlots_getElem, show 3 ≤ j + 3 ∧ j + 3 < 14 by omega,
          and_self, dite_true, Nat.add_sub_cancel] using value
      subst codeb
      rfl

/-- The exact program bytes are injective before hashing. -/
theorem programBytes_injective : Function.Injective programBytes := by
  intro a b equal
  exact programWords_injective (leafBytes_injective equal)

/-- Decode the eleven semantic instruction coordinates from their stacked word offsets. -/
def programEntry (bytes : ByteArray) (logSize : ℕ) (row : Fin (2 ^ logSize)) : Vector K 11 :=
  Vector.ofFn fun coordinate =>
    wordLane (readWord bytes (8 * ((coordinate.val + 3) * 2 ^ logSize + row.val)))

/-- Serialized program entries recover the same semantic instructions. -/
theorem programEntry_programBytes (prog : Program) (row : Fin (2 ^ prog.logSize)) :
    programEntry (programBytes prog) prog.logSize row = entry (prog.code row) := by
  apply Vector.ext
  intro j hj
  simp only [programEntry, Vector.getElem_ofFn, programBytes]
  have index : (j + 3) * 2 ^ prog.logSize + row.val < (programWords prog).length := by
    rw [programWords_length]
    nlinarith [row.isLt, Nat.two_pow_pos prog.logSize]
  rw [readWord_leafBytes _ ⟨_, index⟩, wordLane_laneWord]
  have word := programWords_getD prog ⟨j + 3, by omega⟩ row
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem index,
    Option.getD_some] at word
  rw [word, encodeSlots_getElem]
  simp only [show 3 ≤ j + 3 ∧ j + 3 < 14 by omega, and_self, dite_true, Nat.add_sub_cancel]

/-- Decode every instruction at a fixed bytecode dimension; invalid opcodes and flags reject. -/
def programCandidate (bytes : ByteArray) (logSize : ℕ) (cap : logSize ≤ maxLogBytecode) :
    Option Program :=
  if bytes.size = 128 * 2 ^ logSize then
    let parsed := Vector.ofFn fun row : Fin (2 ^ logSize) => decode (programEntry bytes logSize row)
    let instructions := fun row : Fin (2 ^ logSize) => parsed[row.val]
    if valid : ∀ row, (instructions row).isSome then
      some ⟨logSize, cap, fun row => (instructions row).get (valid row)⟩
    else none
  else none

/-- Materializing decoded entries preserves the direct parser for every accepted or rejected byte array. -/
theorem programCandidate_eq_direct (bytes : ByteArray) (logSize : ℕ) (cap : logSize ≤ maxLogBytecode) :
    programCandidate bytes logSize cap =
      (let instructions := fun row : Fin (2 ^ logSize) => decode (programEntry bytes logSize row)
       if bytes.size = 128 * 2 ^ logSize then
         if valid : ∀ row, (instructions row).isSome then
           some ⟨logSize, cap, fun row => (instructions row).get (valid row)⟩
         else none
       else none) := by
  simp only [programCandidate, Vector.getElem_ofFn]

/-- Parsing the stacked entries of an encoded program recovers that program. -/
theorem programCandidate_programBytes (prog : Program) :
    programCandidate (programBytes prog) prog.logSize prog.logSize_le = some prog := by
  have instructions (row : Fin (2 ^ prog.logSize)) :
      decode (programEntry (programBytes prog) prog.logSize row) = some (prog.code row) := by
    rw [programEntry_programBytes, decode_entry]
  simp only [programCandidate, Vector.getElem_ofFn, programBytes_size, ↓reduceIte, instructions, Option.isSome_some, implies_true, dite_true, Option.get_some]

/-- Canonical semantic decoding derives the dimension from the byte length, checks the cap,
parses all instructions, and rejects any noncanonical byte or spare coordinate. -/
def decodeProgram (bytes : ByteArray) : Option Program :=
  let logSize := (bytes.size / 128).log2
  if cap : logSize ≤ maxLogBytecode then
    match programCandidate bytes logSize cap with
    | none => none
    | some prog => if programBytes prog = bytes then some prog else none
  else none

/-- Every semantic program round-trips through its exact production byte encoding. -/
theorem decodeProgram_programBytes (prog : Program) : decodeProgram (programBytes prog) = some prog := by
  have dimension : ((programBytes prog).size / 128).log2 = prog.logSize := by
    rw [programBytes_size, Nat.mul_div_right _ (by decide), Nat.log2_two_pow]
  simp only [decodeProgram, dimension, prog.logSize_le, dite_true, programCandidate_programBytes,
    ite_true]

/-- Successful semantic decoding characterizes exactly one canonical bytecode image. -/
theorem decodeProgram_eq_some_iff (bytes : ByteArray) (prog : Program) :
    decodeProgram bytes = some prog ↔ bytes = programBytes prog := by
  constructor
  · intro decoded
    dsimp only [decodeProgram] at decoded
    split at decoded
    · split at decoded
      · cases decoded
      · split at decoded
        · cases decoded
          exact ‹programBytes prog = bytes›.symm
        · cases decoded
    · cases decoded
  · rintro rfl
    exact decodeProgram_programBytes prog

end
end LeanVmSecurity.Commit

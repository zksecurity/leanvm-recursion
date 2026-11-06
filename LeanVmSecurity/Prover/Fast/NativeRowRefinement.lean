/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeInitializationRefinement
public import LeanVmSecurity.Prover.Fast.NativeStackRefinement

/-! Final memory reads and logical rows of the direct native builder. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization BF64

/-- The native row builder's default extension word is the canonical field zero. -/
@[simp] theorem defaultWord_eq : (WordExt3.mk ⟨0⟩ ⟨0⟩ ⟨0⟩).toField = (0 : E) :=
  WordExt3.toField_ofField 0

/-- Final zero-filled reads agree with the specification at every checked address, including misses. -/
theorem finalWord_peek (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (memory : WordMemory (2 ^ memoryLog)) (address : Word) :
    Prover.finalWord (memoryView memoryLog memory) address.toField =
      ((memory.peek ((book.lookup address).getD (2 ^ memoryLog))).getD ⟨⟨0⟩, ⟨0⟩, ⟨0⟩⟩).toField := by
  unfold Prover.finalWord
  rw [← resolve_memoryView memoryLog hf bound book built]
  cases found : book.lookup address with
  | none =>
    simp only [resolve, found, WordMemory.peek, Option.getD_none, lt_self_iff_false, ↓reduceDIte,
      Except.toOption, Option.bind_none, defaultWord_eq]
  | some i =>
    have inside := (WordBook.lookup_sound book address i found).1
    simp only [resolve, found, Except.toOption, Option.bind_some, Option.getD_some]
    rw [← read_memoryView]
    rw [read_of_peek memory i inside]
    cases memory.peek i <;> rfl

/-- Checked record indices recover exactly the field-address read used by logical row expansion. -/
theorem row_read_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (memory : WordMemory (2 ^ memoryLog)) (cells : Array Nat) (slot : Nat) (address : Word)
    (found : book.lookup address = some (cells[slot]?.getD (2 ^ memoryLog))) :
    ((memory.peek (cells[slot]?.getD (2 ^ memoryLog))).getD ⟨⟨0⟩, ⟨0⟩, ⟨0⟩⟩).toField =
      Prover.finalWord (memoryView memoryLog memory) address.toField := by
  rw [finalWord_peek memoryLog hf bound book built, found]
  rfl

/-- Static input coordinates of a record resolve to the cached cell indices used by its row builder. -/
def WordStep.Addressed (book : WordBook n) (step : WordStep) : Prop :=
  let read := fun slot offset => book.lookup (addressProduct step.fp offset) =
    some (step.cells[slot]?.getD n)
  match step.instruction with
  | .xor a b _ | .mulNative a b _ => read 0 a ∧ read 1 b
  | .setConstant _ _ => True
  | .deref a _ c _ => read 0 a ∧ read 2 c
  | .jump c d f => read 0 c ∧ read 1 d ∧ read 2 f
  | .keccak om tail b8 cap _ _ _ =>
    ∀ c : Fin 13, book.lookup ((Array.ofFn fun c : Fin 13 =>
      if h : c.val < 4 then addressProduct step.fp om[c.val]
      else if c.val < 8 then Word.mulMasked (Word.mulMasked (book.power (c.val - 4)) step.fp) tail
      else if c.val = 8 then addressProduct step.fp b8
      else Word.mulMasked (Word.mulMasked (book.power (c.val - 9)) step.fp) cap)[c.val]) =
      some (step.cells[c.val]?.getD n)

/-- Default-zero count reads commute with the word interpretation. -/
theorem word_getD_map (words : Array Word) (i : Nat) :
    (words.map Word.toField)[i]?.getD 0 = (words[i]?.getD ⟨0⟩).toField := by
  simp only [Array.getElem?_map]
  cases words[i]? <;> rfl

/-- Coordinate zero of a native extension word has the reference limb value. -/
@[simp] theorem limb_zero (value : WordExt3) : E.limb value.toField 0 = value.c0.toField := rfl

/-- Coordinate one of a native extension word has the reference limb value. -/
@[simp] theorem limb_one (value : WordExt3) : E.limb value.toField 1 = value.c1.toField := rfl

/-- Coordinate two of a native extension word has the reference limb value. -/
@[simp] theorem limb_two (value : WordExt3) : E.limb value.toField 2 = value.c2.toField := rfl

/-- The native three-limb row fragment is exactly the reference extension-field fragment. -/
theorem limbs_eq (value : WordExt3) :
    (#[value.c0, value.c1, value.c2].map Word.toField) = (Prover.limbs value.toField).toArray := by
  simp only [List.map_toArray, List.map_cons, List.map_nil]
  rfl

/-- Native arithmetic row expansion retains the complete reference row, including every count. -/
theorem arithmetic_row_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (machine : Machine (2 ^ memoryLog)) (pc fp a b c : Word) (counts : Array Word)
    (cells : Array Nat) (bc : Word) (isXor : Bool)
    (first : book.lookup (addressProduct fp a) = some (cells[0]?.getD (2 ^ memoryLog)))
    (second : book.lookup (addressProduct fp b) = some (cells[1]?.getD (2 ^ memoryLog))) :
    (row machine ⟨pc, fp, if isXor then .xor a b c else .mulNative a b c, counts, cells, bc⟩).map Word.toField =
      Prover.Step.row (memoryView memoryLog machine.memory)
        (WordStep.view ⟨pc, fp, if isXor then .xor a b c else .mulNative a b c, counts, cells, bc⟩) := by
  have va := row_read_eq memoryLog hf bound book built machine.memory cells 0 (addressProduct fp a) first
  have vb := row_read_eq memoryLog hf bound book built machine.memory cells 1 (addressProduct fp b) second
  rw [addressProduct_eq] at va vb
  cases isXor <;>
    simp only [row, Prover.Step.row, WordStep.view, WordInstr.view, Id.run_pure, Bool.false_eq_true, ↓reduceIte,
      List.map_toArray, List.map_cons, List.map_nil, ← va, ← vb, Prover.limbs,
      limb_zero, limb_one, limb_two, word_getD_map] <;> rfl

/-- Native SET row expansion is exactly the reference row for every stored constant. -/
theorem set_row_eq (machine : Machine n) (pc fp offset : Word) (value : WordExt3)
    (counts : Array Word) (cells : Array Nat) (bc : Word) (memoryLog : Nat) :
    (row machine ⟨pc, fp, .setConstant offset value, counts, cells, bc⟩).map Word.toField =
      Prover.Step.row (memoryView memoryLog machine.memory)
        (WordStep.view ⟨pc, fp, .setConstant offset value, counts, cells, bc⟩) := by
  simp only [row, Prover.Step.row, WordStep.view, WordInstr.view, Id.run_pure,
    List.map_toArray, List.map_cons, List.map_nil, word_getD_map, setRowOf, circuit_norm,
    limb_zero, limb_one, limb_two]
  apply Array.toList_inj.mp
  simp only [Vector.toList_toArray, circuit_norm]
  rfl

/-- Native DEREF rows use the same final pointer and value cells for every addressing mode. -/
theorem deref_row_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (machine : Machine (2 ^ memoryLog)) (pc fp a b c : Word) (mode : DerefMode) (counts : Array Word)
    (cells : Array Nat) (bc : Word)
    (first : book.lookup (addressProduct fp a) = some (cells[0]?.getD (2 ^ memoryLog)))
    (third : book.lookup (addressProduct fp c) = some (cells[2]?.getD (2 ^ memoryLog))) :
    (row machine ⟨pc, fp, .deref a b c mode, counts, cells, bc⟩).map Word.toField =
      Prover.Step.row (memoryView memoryLog machine.memory)
        (WordStep.view ⟨pc, fp, .deref a b c mode, counts, cells, bc⟩) := by
  have va := row_read_eq memoryLog hf bound book built machine.memory cells 0 (addressProduct fp a) first
  have vc := row_read_eq memoryLog hf bound book built machine.memory cells 2 (addressProduct fp c) third
  rw [addressProduct_eq] at va vc
  cases mode <;>
    simp only [row, Prover.Step.row, WordStep.view, WordInstr.view, Id.run_pure, derefFlags,
      List.map_toArray, List.map_cons, List.map_nil, ← va, ← vc, Prover.limbs,
      limb_zero, limb_one, limb_two, word_getD_map] <;> rfl

/-- Native JUMP rows retain the reference branch flag, inverse witness and final register words. -/
theorem jump_row_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (machine : Machine (2 ^ memoryLog)) (pc fp c d f : Word) (counts : Array Word)
    (cells : Array Nat) (bc : Word)
    (first : book.lookup (addressProduct fp c) = some (cells[0]?.getD (2 ^ memoryLog)))
    (second : book.lookup (addressProduct fp d) = some (cells[1]?.getD (2 ^ memoryLog)))
    (third : book.lookup (addressProduct fp f) = some (cells[2]?.getD (2 ^ memoryLog))) :
    (row machine ⟨pc, fp, .jump c d f, counts, cells, bc⟩).map Word.toField =
      Prover.Step.row (memoryView memoryLog machine.memory)
        (WordStep.view ⟨pc, fp, .jump c d f, counts, cells, bc⟩) := by
  have va := row_read_eq memoryLog hf bound book built machine.memory cells 0 (addressProduct fp c) first
  have vb := row_read_eq memoryLog hf bound book built machine.memory cells 1 (addressProduct fp d) second
  have vc := row_read_eq memoryLog hf bound book built machine.memory cells 2 (addressProduct fp f) third
  rw [addressProduct_eq] at va vb vc
  simp only [row, Prover.Step.row, WordStep.view, WordInstr.view, Id.run_pure,
    List.map_toArray, List.map_cons, List.map_nil, ← va, ← vb, ← vc,
    limb_zero, word_getD_map, Word.toField_invMasked, word_zero_iff]
  split <;> rfl

/-- Reading a total image through consecutive Keccak addresses succeeds at every position. -/
theorem readCells_total (read : K → E) (fp : K) (count : Nat) (base : K) :
    readCells (fun address => some (read address)) fp base count =
      some (fun i : Fin count => read (gpow i.val * fp * base)) := by
  induction count generalizing base with
  | zero =>
    apply congrArg some
    funext i
    exact Fin.elim0 i
  | succ count ih =>
    simp only [readCells, ih, pure]
    apply congrArg some
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero, Fin.val_zero, gpow, pow_zero, one_mul]
    · simp only [Fin.cases_succ, Fin.val_succ, gpow_succ]
      apply congrArg read
      ac_rfl

/-- Reading the thirteen Keccak inputs from a total final image preserves their canonical address order. -/
theorem readKeccakInputs_total (read : K → E) (fp : K) (om : Fin 4 → K)
    (tail b8 cap : K) :
    readKeccakInputs (fun address => some (read address)) fp om tail b8 cap =
      some (fun c : Fin 13 =>
        if h : c.val < 4 then read (fp * om ⟨c.val, h⟩)
        else if c.val < 8 then read (gpow (c.val - 4) * fp * tail)
        else if c.val = 8 then read (fp * b8)
        else read (gpow (c.val - 9) * fp * cap)) := by
  simp only [readKeccakInputs, readCells_total, pure]
  apply congrArg some
  funext c
  split_ifs
  · next h =>
    have equal : ![read (fp * om 0), read (fp * om 1), read (fp * om 2), read (fp * om 3)] =
        (fun i => read (fp * om i)) := by
      funext i
      fin_cases i <;> rfl
    rw [equal]
  all_goals rfl

/-- Interpreting a complete native lane array is its exact indexed field-lane array. -/
theorem lane_array_eq (lanes : Array UInt64) (size : lanes.size = 25) :
    (lanes.map Word.mk).map Word.toField =
      Array.ofFn (fun i : Fin 25 => wordLane (lanes[i.val]!)) := by
  apply Array.ext
  · simp only [Array.size_map, Array.size_ofFn, size]
  · intro i hi hi'
    simp only [Array.getElem_map, Array.getElem_ofFn]
    rw [getElem!_pos lanes i (by simpa only [Array.size_map] using hi)]
    rfl

/-- Every sequence of specification Keccak rounds retains exactly twenty-five lanes. -/
theorem rounds_size (rounds : List Nat) (state : Array UInt64) (size : state.size = 25) :
    (rounds.foldl (fun s r => VCVio.Algorithms.Keccak.round s
      VCVio.Algorithms.Keccak.roundConstants[r]!) state).size = 25 := by
  induction rounds generalizing state with
  | nil => exact size
  | cons r rounds ih => exact ih _ (CompStark.Keccak.size_round state _)

/-- Native middle-state emission retains the exact reference lane shape. -/
theorem middleState_size (state : KeccakState) : (middleState (Array.ofFn state)).size = 25 := by
  simp only [middleState, CompStark.Keccak.permute_eq _ _ _ Array.size_ofFn]
  exact rounds_size _ _ Array.size_ofFn

/-- Native middle-state field words are precisely the reference row's middle-state words. -/
theorem middleState_words (state : KeccakState) :
    ((middleState (Array.ofFn state)).map Word.mk).map Word.toField =
      Array.ofFn (fun i : Fin 25 => wordLane (keccakMiddle state i)) := by
  rw [lane_array_eq _ (middleState_size state)]
  change Array.ofFn (fun i : Fin 25 => wordLane (Fast.middle state i)) = _
  rw [Fast.middle_eq]

/-- Native permutation field words are precisely the reference row's output words. -/
theorem permutation_words (state : KeccakState) :
    ((CompStark.Keccak.f1600 (Array.ofFn state)).map Word.mk).map Word.toField =
      Array.ofFn (fun i : Fin 25 => wordLane (keccakState state i)) := by
  have size : (CompStark.Keccak.f1600 (Array.ofFn state)).size = 25 := by
    rw [CompStark.Keccak.f1600_eq]
    exact keccakArray_size state
  rw [lane_array_eq _ size]
  change Array.ofFn (fun i : Fin 25 => wordLane (Fast.keccak state i)) = _
  rw [Fast.keccak_eq]

/-- Checked Keccak input indices recover the complete thirteen-cell reference read. -/
theorem keccak_inputs_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (memory : WordMemory (2 ^ memoryLog)) (fp : Word) (om : Vector Word 4)
    (tail b8 cap : Word) (cells : Array Nat)
    (addressed : ∀ c : Fin 13, book.lookup ((Array.ofFn fun c : Fin 13 =>
      if h : c.val < 4 then addressProduct fp om[c.val]
      else if c.val < 8 then Word.mulMasked (Word.mulMasked (book.power (c.val - 4)) fp) tail
      else if c.val = 8 then addressProduct fp b8
      else Word.mulMasked (Word.mulMasked (book.power (c.val - 9)) fp) cap)[c.val]) =
      some (cells[c.val]?.getD (2 ^ memoryLog))) :
    readKeccakInputs (fun a => some (Prover.finalWord (memoryView memoryLog memory) a))
      fp.toField (fun i => om[i.val].toField) tail.toField b8.toField cap.toField =
    some (fun c : Fin 13 =>
      ((memory.peek (cells[c.val]?.getD (2 ^ memoryLog))).getD ⟨⟨0⟩, ⟨0⟩, ⟨0⟩⟩).toField) := by
  rw [readKeccakInputs_total]
  apply congrArg some
  funext c
  have found := addressed c
  simp only [Array.getElem_ofFn] at found
  have read := row_read_eq memoryLog hf bound book built memory cells c.val _ found
  split_ifs at read ⊢ <;>
    simpa only [addressProduct_eq, Word.toField_mulMasked, WordBook.power_build _ hf book built] using read.symm

/-- Fixed operand vectors retain their field-coordinate array when interpreted. -/
theorem message_words (om : Vector Word 4) :
    om.toArray.map Word.toField = Array.ofFn (fun i : Fin 4 => om[i.val].toField) := by
  apply Array.ext
  · simp only [Array.size_map, Vector.size_toArray, Array.size_ofFn]
  · intro i hi hi'
    simp only [Array.getElem_map, Array.getElem_ofFn]
    rfl

attribute [local irreducible] middleState CompStark.Keccak.f1600 keccakMiddle keccakState

set_option maxHeartbeats 400000 in
/-- Native Keccak row expansion preserves metadata, counts and all three twenty-five-lane states. -/
theorem keccak_row_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (machine : Machine (2 ^ memoryLog)) (pc fp : Word) (om : Vector Word 4)
    (tail b8 cap out : Word) (oddIn oddOut : Bool) (counts : Array Word) (cells : Array Nat) (bc : Word)
    (addressed : (WordStep.mk pc fp (.keccak om tail b8 cap out oddIn oddOut) counts cells bc).Addressed book) :
    (row machine ⟨pc, fp, .keccak om tail b8 cap out oddIn oddOut, counts, cells, bc⟩).map Word.toField =
      Prover.Step.row (memoryView memoryLog machine.memory)
        (WordStep.view ⟨pc, fp, .keccak om tail b8 cap out oddIn oddOut, counts, cells, bc⟩) := by
  let values : Fin 13 → WordExt3 := fun c =>
    (machine.memory.peek (cells[c.val]?.getD (2 ^ memoryLog))).getD ⟨⟨0⟩, ⟨0⟩, ⟨0⟩⟩
  have read := keccak_inputs_eq memoryLog hf bound book built machine.memory fp om tail b8 cap cells addressed
  have inputs : (fun c : Fin 13 => (Array.ofFn values)[c.val]!.toField) =
      (fun c => (values c).toField) := by
    funext c
    rw [getElem!_pos _ _ (by simp only [Array.size_ofFn]; exact c.isLt), Array.getElem_ofFn]
  have lanes : ((Array.ofFn (cellsToState oddIn (fun c => (values c).toField))).map Word.mk).map Word.toField =
      Array.ofFn (fun i : Fin 25 => wordLane (cellsToState oddIn (fun c => (values c).toField) i)) := by
    rw [lane_array_eq _ Array.size_ofFn]
    apply congrArg (fun f : Fin 25 → K => Array.ofFn f)
    funext i
    rw [getElem!_pos _ _ (by simp only [Array.size_ofFn]; exact i.isLt), Array.getElem_ofFn]
  simp only [row, Prover.Step.row, WordStep.view, WordInstr.view, read, Id.run_pure]
  change ((#[pc, fp] ++ om.toArray ++
      #[tail, b8, cap, out, if oddIn then ⟨1⟩ else ⟨0⟩, if oddOut then ⟨1⟩ else ⟨0⟩,
        if oddIn then (Array.ofFn values)[0]!.c0 else (Array.ofFn values)[8]!.c1] ++ counts ++ #[bc] ++
      (cellsToWordState oddIn (Array.ofFn values)).map Word.mk ++
      (middleState (cellsToWordState oddIn (Array.ofFn values))).map Word.mk ++
      (CompStark.Keccak.f1600 (cellsToWordState oddIn (Array.ofFn values))).map Word.mk).map Word.toField) = _
  rw [cellsToWordState_eq, inputs]
  simp only [Array.map_append, message_words, middleState_words, permutation_words, lanes,
    List.map_toArray, List.map_cons, List.map_nil]
  cases oddIn <;> cases oddOut <;> rfl

/-- Every correctly indexed native record expands to exactly its specification row. -/
theorem row_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (machine : Machine (2 ^ memoryLog)) (step : WordStep) (addressed : step.Addressed book) :
    (row machine step).map Word.toField = Prover.Step.row (memoryView memoryLog machine.memory) step.view := by
  rcases step with ⟨pc, fp, instruction, counts, cells, bc⟩
  cases instruction with
  | xor a b c => exact arithmetic_row_eq memoryLog hf bound book built machine pc fp a b c counts cells bc true addressed.1 addressed.2
  | mulNative a b c => exact arithmetic_row_eq memoryLog hf bound book built machine pc fp a b c counts cells bc false addressed.1 addressed.2
  | setConstant offset value => exact set_row_eq machine pc fp offset value counts cells bc memoryLog
  | deref a b c mode => exact deref_row_eq memoryLog hf bound book built machine pc fp a b c mode counts cells bc addressed.1 addressed.2
  | jump c d f => exact jump_row_eq memoryLog hf bound book built machine pc fp c d f counts cells bc addressed.1 addressed.2.1 addressed.2.2
  | keccak om tail b8 cap out oi oo => exact keccak_row_eq memoryLog hf bound book built machine pc fp om tail b8 cap out oi oo counts cells bc addressed

end LeanVmSecurity.Prover.Fast.Native

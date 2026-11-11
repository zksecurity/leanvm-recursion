/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Reader
public import LeanVmSecurity.Commit.Program
public import LeanVmSecurity.Semantics.Executable

/-! Exact assignment representation supplies the reader's chronological replay budget. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization

/-- Assignment representation fixes every serialized reader byte, without a physical table-shape premise. -/
theorem represented_stackImage {prog : Program} (stack : Stack prog) (trace : Trace prog)
    (represented : AssignmentRepresents stack.execution trace) :
    stackImage stack = imageBytes trace.image := by
  change (fun image : (κ : Nat) × MemImage κ => imageBytes image.2)
    (imageOf stack.execution.data) = imageBytes trace.image
  rw [represented.image_eq]

/-- Every little-endian limb read recovers the exact cell of the serialized logical image. -/
theorem imageBytes_readWord {κ : Nat} (image : MemImage κ) (i : Fin (2 ^ κ)) (j : Fin 3) :
    Commit.readWord (imageBytes image) (24 * i.val + 8 * j.val) = laneWord ((image i).limb j) := by
  let words := Commit.extensionLeaf (List.ofFn image)
  have length : words.length = 2 ^ κ * 3 := by
    simp only [words, Commit.extensionLeaf, List.length_flatMap, List.length_cons, List.length_nil,
      List.map_const', List.length_ofFn, List.sum_replicate, smul_eq_mul]
  have bound : 3 * i.val + j.val < words.length := by rw [length]; omega
  have projected := Commit.flatMap_getD (fun value : E => [value.limb 0, value.limb 1, value.limb 2])
    3 (fun _ => rfl) (List.ofFn image) ⟨i.val, by simp only [List.length_ofFn]; exact i.isLt⟩ j (0 : K)
  have actual : words[3 * i.val + j.val] = (image i).limb j := by
    change words.getD (3 * i.val + j.val) 0 = _ at projected
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound, Option.getD_some] at projected
    fin_cases j <;> simpa [List.getElem_ofFn, List.getD] using projected
  have address : 24 * i.val + 8 * j.val = 8 * (3 * i.val + j.val) := by omega
  rw [address]
  change Commit.readWord (Commit.leafBytes words) (8 * (3 * i.val + j.val)) = _
  rw [Commit.readWord_leafBytes words ⟨_, bound⟩, actual]

/-- Serialized logical images have exactly three eight-byte limbs per addressable cell. -/
theorem imageBytes_size {κ : Nat} (image : MemImage κ) :
    (imageBytes image).size = 24 * 2 ^ κ := by
  simp only [imageBytes, Commit.leafBytes, ByteArray.size, List.size_toArray,
    List.length_flatMap, Commit.wordBytes_length, List.length_ofFn, List.map_const',
    List.sum_replicate, smul_eq_mul, Commit.extensionLeaf, List.length_cons,
    List.length_nil]
  omega

/-- Reading the serialized logical image recovers its exact extension cell for any address book. -/
theorem memory_cell_imageBytes {κ capacity : Nat} (image : MemImage κ)
    (book : LeanVmSecurity.Prover.Fast.WordBook capacity) (i : Fin (2 ^ κ)) :
    (Memory.mk (imageBytes image) (2 ^ κ) capacity book).cell i.val = .ok (image i) := by
  have first := imageBytes_readWord image i 0
  have second := imageBytes_readWord image i 1
  have third := imageBytes_readWord image i 2
  simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] at first
  simp only [Fin.val_one, Nat.mul_one] at second
  change Commit.readWord (imageBytes image) (24 * i.val + 16) = _ at third
  simp only [Memory.cell, i.isLt, ↓reduceIte]
  change Except.ok (E.ofLimbs
    (wordLane (Commit.readWord (imageBytes image) (24 * i.val)))
    (wordLane (Commit.readWord (imageBytes image) (24 * i.val + 8)))
    (wordLane (Commit.readWord (imageBytes image) (24 * i.val + 16)))) = _
  rw [first, second, third, wordLane_laneWord, wordLane_laneWord,
    wordLane_laneWord, ofLimbs_limb]

/-- The reader recovers the actual public input from a represented valid execution's image bytes. -/
theorem represented_imageInput {prog : Program} (input : PublicInput) (stack : Stack prog) (trace : Trace prog)
    (valid : ValidExecution prog input trace) (represented : AssignmentRepresents stack.execution trace) :
    imageInput (stackImage stack) = input := by
  rw [represented_stackImage stack trace represented]
  have small : trace.κ < 64 := by have cap := valid.1.2.1; change trace.κ ≤ 32 at cap; omega
  have capacity : 1 < 2 ^ trace.κ := by
    have lower := valid.1.1
    have bound : 2 ^ minLogMem ≤ 2 ^ trace.κ := Nat.pow_le_pow_right (by decide) lower
    change 65536 ≤ 2 ^ trace.κ at bound
    omega
  let zero : Fin (2 ^ trace.κ) := ⟨0, by omega⟩
  let one : Fin (2 ^ trace.κ) := ⟨1, capacity⟩
  have first : trace.image zero = input.word0 :=
    Option.some.inj ((MemImage.read_gpow small trace.image zero).symm.trans valid.1.2.2.1)
  have second : trace.image one = input.word1 :=
    Option.some.inj ((MemImage.read_gpow small trace.image one).symm.trans valid.1.2.2.2)
  change PublicInput.mk (imageInput (imageBytes trace.image)).lanes = PublicInput.mk input.lanes
  apply congrArg PublicInput.mk
  funext i
  fin_cases i
  · change wordLane (Commit.readWord (imageBytes trace.image) 0) = input.lanes 0
    simpa only [zero, Fin.val_zero, Nat.mul_zero, Nat.zero_add, first, PublicInput.word0,
      limb_ofLimbs, wordLane_laneWord, Matrix.cons_val_zero, Matrix.cons_val_one] using congrArg wordLane (imageBytes_readWord trace.image zero 0)
  · change wordLane (Commit.readWord (imageBytes trace.image) 8) = input.lanes 1
    simpa only [zero, Fin.val_zero, Nat.mul_zero, Nat.zero_add, Fin.val_one, Nat.mul_one, first,
      PublicInput.word0, limb_ofLimbs, wordLane_laneWord, Matrix.cons_val_zero, Matrix.cons_val_one] using congrArg wordLane (imageBytes_readWord trace.image zero 1)
  · change wordLane (Commit.readWord (imageBytes trace.image) 24) = input.lanes 2
    simpa only [one, Fin.val_one, Nat.mul_one, Fin.val_zero, Nat.mul_zero, Nat.add_zero, second,
      PublicInput.word1, limb_ofLimbs, wordLane_laneWord, Matrix.cons_val_zero, Matrix.cons_val_one] using congrArg wordLane (imageBytes_readWord trace.image one 0)
  · change wordLane (Commit.readWord (imageBytes trace.image) 32) = input.lanes 3
    simpa only [one, Fin.val_one, Nat.mul_one, second, PublicInput.word1, limb_ofLimbs,
      wordLane_laneWord, Matrix.cons_val_zero, Matrix.cons_val_one, show 24 + 8 = 32 from rfl] using congrArg wordLane (imageBytes_readWord trace.image one 1)

/-- A represented execution cannot use more transitions than the stack's distinct row occurrences. -/
theorem represented_steps_le {prog : Program} (stack : Stack prog) (trace : Trace prog)
    (represented : AssignmentRepresents stack.execution trace) :
    trace.steps ≤ stack.execution.occurrences.length := by
  classical
  obtain ⟨embed, injective, _⟩ := represented.steps_embed
  let position (j : Fin trace.steps) : Fin stack.execution.occurrences.length :=
    ⟨stack.execution.occurrences.idxOf (embed j),
      List.idxOf_lt_length_iff.mpr (stack.execution.mem_occurrences (embed j))⟩
  have distinct : Function.Injective position := by
    intro a b same
    apply injective
    exact (List.idxOf_inj (stack.execution.mem_occurrences (embed a))).mp (congrArg Fin.val same)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective position distinct

/-- The reader's replay fuel strictly exceeds every represented trace's transition count. -/
theorem represented_replay_fuel {prog : Program} (stack : Stack prog) (trace : Trace prog)
    (represented : AssignmentRepresents stack.execution trace) :
    trace.steps < stack.execution.occurrences.length + 1 :=
  Nat.lt_succ_of_le (represented_steps_le stack trace represented)

/-- The checked semantic replay finds the represented trace's exact length within the reader's budget. -/
theorem represented_checkedReplay {prog : Program} (input : PublicInput) (stack : Stack prog)
    (trace : Trace prog) (valid : ValidExecution prog input trace)
    (represented : AssignmentRepresents stack.execution trace) :
    runToHalt prog trace.image [] (stack.execution.occurrences.length + 1) Regs.initial =
      .ok trace.steps := by
  have small : trace.κ < 64 := by have cap := valid.1.2.1; change trace.κ ≤ 32 at cap; omega
  exact (runToHalt_eq_ok_iff small prog trace.image [] _ _ _).mpr
    ⟨Nat.le_of_lt (represented_replay_fuel stack trace represented), valid.2⟩

/-- Stack decoding uses the represented trace's exact logical image and actual execution public input. -/
theorem represented_decodeStack (setup : Setup) (input : PublicInput) (stack : Stack setup.program)
    (trace : Trace setup.program) (valid : ValidExecution setup.program input trace)
    (represented : AssignmentRepresents stack.execution trace) :
    decodeStack setup stack = decodeImage setup trace.κ (stack.execution.occurrences.length + 1)
      input (imageBytes trace.image) := by
  have boundary := represented_imageInput input stack trace valid represented
  have logarithm := congrArg Sigma.fst represented.image_eq
  change decodeImage setup (imageOf stack.execution.data).1
    (stack.execution.occurrences.length + 1)
    (imageInput (stackImage stack)) (stackImage stack) = _
  rw [boundary, logarithm, represented_stackImage stack trace represented]

end LeanVmSecurity.Recursion.GuestReader

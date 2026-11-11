/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Addressing
public import LeanVmSecurity.Recursion.Guest.Translation.Program
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Validator

/-! The actual unavoidable main prefix establishes every metadata count directly from VM execution. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.MetaPrefix
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The exact raw array returned by the already checked concrete bytecode importer. -/
def raw : Array Pinned.RawInstruction := Pinned.parsed.get Pinned.parsed_checked.1

/-- Project a concrete import fact without unfolding the compiler export in the kernel. -/
theorem imported {α : Type} (project : Array Pinned.RawInstruction → α) (value : α)
    (checked : Pinned.parsed.map project = some value) : project raw = value := by
  obtain ⟨actual, found, same⟩ := Option.map_eq_some_iff.mp checked
  have recovered : raw = actual := Option.get_of_eq_some _ found
  rw [recovered]
  exact same

/-- The imported array has the compiler's full concrete instruction count. -/
theorem raw_size : raw.size = 488806 := imported Array.size _ Pinned.parsed_checked.2.1

/-- Every instruction before main is an actual nonjump compiler record. -/
theorem raw_initializer : (raw.extract 0 16555).all (fun instruction => !instruction.isJump) = true :=
  imported _ _ Pinned.parsed_checked.2.2.1

/-- The metadata block is exactly the imported main slice, with all offsets retained. -/
theorem raw_meta : raw.extract 16555 16588 = Pinned.metaRaw :=
  imported (fun data => data.extract 16555 16588) Pinned.metaRaw Pinned.parsed_checked.2.2.2.1

/-- A nonjump raw record decodes to a nonjump instruction without inspecting field arithmetic. -/
theorem nonjump (instruction : Pinned.RawInstruction) (checked : instruction.isJump = false) :
    instruction.instruction.opcode ≠ .jump := by
  cases instruction with
  | jump => cases checked
  | xor | mul | set | deref | keccak => exact fun impossible => nomatch impossible


/-- Reading an imported instruction within its full array returns exactly its decoded record. -/
theorem code_raw (index : Nat) (bound : index < raw.size) (codeBound : index < 2 ^ 19) :
    Pinned.program.code ⟨index, codeBound⟩ = raw[index].instruction := by
  change (if h : index < raw.size then raw[index].instruction else _) = _
  rw [dite_eq_left bound]

/-- Main is preceded by the exact semantic instructions at the first 16,555 program positions. -/
def initializer : List Instr := List.ofFn fun i : Fin 16555 =>
  Pinned.program.code ⟨i.val, by have := i.isLt; change i.val < 2 ^ 19; omega⟩

/-- The unavoidable initializer has its exact compiler width without enumerating its contents. -/
theorem initializer_length : initializer.length = 16555 := List.length_ofFn

/-- Every initializer fetch is bound to the actual program and preserves the frame. -/
theorem initializer_fetched (index : Nat) (instruction : Instr) (found : initializer[index]? = some instruction) :
    Pinned.program.fetch (gpow index) = some instruction ∧ instruction.opcode ≠ .jump := by
  have bound : index < 16555 := by
    have := (List.getElem?_eq_some_iff.mp found).1
    rwa [initializer_length] at this
  have same : Pinned.program.code ⟨index, by change index < 2 ^ 19; omega⟩ = instruction := by
    simpa only [initializer, List.getElem?_ofFn, bound, ↓reduceDIte, Option.some.injEq] using found
  refine ⟨by rw [Program.fetch_gpow Pinned.program ⟨index, by change index < 2 ^ 19; omega⟩, same], ?_⟩
  rw [← same, code_raw index (by rw [raw_size]; omega)]
  apply nonjump
  have inside : index < (raw.extract 0 16555).size := by simp only [Array.size_extract, raw_size]; omega
  have allowed := Array.all_eq_true.mp raw_initializer index inside
  simpa only [Array.getElem_extract, Nat.zero_add, Bool.not_eq_true'] using allowed

/-- The precise first main block contains the eight count assertions and their total-count assertion. -/
def code : List Instr := Pinned.metaRaw.toList.map (·.instruction)

/-- The first main metadata block has exactly 33 nonjump instructions. -/
theorem code_length : code.length = 33 := rfl

/-- Each metadata instruction is fetched at the exact compiler PC in the actual program. -/
theorem code_fetched (index : Nat) (instruction : Instr) (found : code[index]? = some instruction) :
    Pinned.program.fetch (gpow (16555 + index)) = some instruction ∧ instruction.opcode ≠ .jump := by
  have bound : index < 33 := by
    have := (List.getElem?_eq_some_iff.mp found).1
    rwa [code_length] at this
  have metadataBound : index < Pinned.metaRaw.size := bound
  have selected : Pinned.metaRaw[index].instruction = instruction := by
    simpa only [code, List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem metadataBound,
      Option.map_some, Option.some.injEq] using found
  have decoded : raw[16555 + index]'(by rw [raw_size]; omega) = Pinned.metaRaw[index] := by
    have equal := congrArg (fun array : Array Pinned.RawInstruction => array[index]?) raw_meta
    have inside : index < (raw.extract 16555 16588).size := by simp only [Array.size_extract, raw_size]; omega
    simpa only [Array.getElem?_eq_getElem inside, Array.getElem?_eq_getElem metadataBound,
      Array.getElem_extract, Option.some.injEq] using equal
  refine ⟨?_, ?_⟩
  · rw [Program.fetch_gpow Pinned.program ⟨16555 + index, by change 16555 + index < 2 ^ 19; omega⟩,
      code_raw _ (by rw [raw_size]; omega), decoded, selected]
  · rw [← selected]
    apply nonjump
    have all (i : Fin 33) : Pinned.metaRaw[i.val].isJump = false := by
      fin_cases i <;> rfl
    exact all ⟨index, bound⟩

/-- Every valid execution reaches the actual main entry with frame one and a successful continuation. -/
theorem main_reached (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) :
    ∃ remaining, trace.steps = 16555 + remaining ∧
      run Pinned.program trace.image 16555 Regs.initial = some ⟨gpow 16555, 1⟩ ∧
      run Pinned.program trace.image remaining ⟨gpow 16555, 1⟩ = some (Regs.final Pinned.program) := by
  have split := linearPrefix_split Pinned.program trace.image initializer 0 trace.steps 1
    (by rw [initializer_length]; decide) (by simpa only [Nat.zero_add] using initializer_fetched) valid.2
  simpa only [initializer_length, Nat.zero_add, Regs.initial, pow_zero] using split

/-- The instruction equations of the actual main metadata block hold for every valid execution. -/
theorem equations_of_valid (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) :
    ∀ equation ∈ code.filterMap instructionEquation, equation.Holds trace.image.read 1 := by
  obtain ⟨remaining, _, _, continuation⟩ := main_reached input trace valid
  exact prefixEquations_sound Pinned.program trace.image code 16555 remaining 1
    (by rw [code_length]; decide) code_fetched continuation

/-- A selected compiler record supplies its exact semantic equality in every valid execution. -/
private theorem raw_equation (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (index : Nat)
    (record : Pinned.RawInstruction) (selected : Pinned.metaRaw[index]? = some record)
    (equation : Equation) (extracted : instructionEquation record.instruction = some equation) :
    equation.Holds trace.image.read 1 := by
  apply equations_of_valid input trace valid equation
  apply List.mem_filterMap.mpr
  refine ⟨record.instruction, ?_, extracted⟩
  exact List.mem_map.mpr ⟨record, Array.mem_toList_iff.mpr (Array.mem_of_getElem? selected), rfl⟩

/-- The actual metadata dereference demands the count pointer's target cell. -/
private theorem raw_load (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (index offset destination : Nat)
    (selected : Pinned.metaRaw[index]? = some (.deref offset 0 destination .cell)) :
    ∃ word, (Term.load (.local (gpow offset)) 1).eval trace.image.read 1 = some word := by
  obtain ⟨word, accessed, _⟩ := raw_equation input trace valid index _ selected
    ⟨.load (.local (gpow offset)) 1, .local (gpow destination)⟩ rfl
  exact ⟨word, accessed⟩

/-- The actual metadata multiplication constrains both scalar operands and its destination. -/
private theorem raw_mul (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (index left right destination : Nat)
    (selected : Pinned.metaRaw[index]? = some (.mul left right destination)) :
    (⟨.local (gpow destination), .mul (.local (gpow left)) (.local (gpow right))⟩ : Equation).Holds
      trace.image.read 1 :=
  raw_equation input trace valid index _ selected _ rfl

/-- The actual metadata constant pins its full extension-field value. -/
private theorem raw_constant (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (index destination literal : Nat)
    (selected : Pinned.metaRaw[index]? = some (.set destination literal 0 0)) :
    (⟨.local (gpow destination), .constant (ofK (K.ofBits literal))⟩ : Equation).Holds trace.image.read 1 :=
  raw_equation input trace valid index _ selected _ rfl

/-- A demanded indirect local read supplies the exact bounded exponent of its pointer cell. -/
private theorem load_has_power {κ : Nat} (small : κ < 64) (image : MemImage κ)
    (offset : Nat) (word : E)
    (accessed : (Term.load (.local (gpow offset)) 1).eval image.read 1 = some word) :
    ∃ index : Fin (2 ^ κ), image.read (gpow offset) = some (ofK (gpow index.val)) := by
  obtain ⟨pointer, pointerRead, rest⟩ := Option.bind_eq_some_iff.mp accessed
  have inside : IsInK pointer := by
    by_contra h
    simp only [guard, h, ↓reduceIte] at rest
    contradiction
  obtain ⟨address, rfl⟩ := (isInK_iff _).mp inside
  have actual : image.read address = some word := by
    have allowed : (guard (IsInK (ofK address)) : Option Unit) = some () := by
      simp only [guard, inside, ↓reduceIte, pure]
    rw [allowed] at rest
    change image.read (address * 1) = some word at rest
    simpa only [mul_one] using rest
  obtain ⟨index, same, _⟩ := (image.read_eq_some_iff small).mp actual
  refine ⟨index, ?_⟩
  change image.read (1 * gpow offset) = some (ofK address) at pointerRead
  simpa only [one_mul, same] using pointerRead

/-- The two actual demanded reads and constrained product prove the count bound without modular wraparound. -/
private theorem count_gadget {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (offset complement boundOffset bound : Nat) (literal : K)
    (boundSmall : bound < 2 ^ 64 - 1) (literalBound : literal * g = gpow bound)
    (left : ∃ word, (Term.load (.local (gpow offset)) 1).eval image.read 1 = some word)
    (right : ∃ word, (Term.load (.local (gpow complement)) 1).eval image.read 1 = some word)
    (multiplied : (⟨.local (gpow boundOffset), .mul (.local (gpow offset)) (.local (gpow complement))⟩ : Equation).Holds image.read 1)
    (constant : (⟨.local (gpow boundOffset), .constant (ofK literal)⟩ : Equation).Holds image.read 1) :
    ∃ count, count < bound ∧ image.read (gpow offset) = some (ofK (gpow count)) := by
  have small : κ < 64 := lt_of_le_of_lt memoryBound (by decide)
  obtain ⟨leftWord, leftRead⟩ := left
  obtain ⟨rightWord, rightRead⟩ := right
  obtain ⟨leftIndex, leftPower⟩ := load_has_power small image offset leftWord leftRead
  obtain ⟨rightIndex, rightPower⟩ := load_has_power small image complement rightWord rightRead
  obtain ⟨product, productRead, factors⟩ := multiplied
  obtain ⟨value, constantRead, literalRead⟩ := constant
  have valueEq : value = ofK literal := (Option.some.inj literalRead).symm
  have productEq : product = ofK literal := by
    have equal : product = value := Option.some.inj (productRead.symm.trans constantRead)
    exact equal.trans valueEq
  have encoded : gpow (leftIndex.val + rightIndex.val + 1) = gpow bound := by
    change (image.read (1 * gpow offset) >>= fun a =>
      image.read (1 * gpow complement) >>= fun b => some (a * b)) = some product at factors
    simp only [one_mul, leftPower, rightPower] at factors
    have pair := Option.some.inj factors
    rw [productEq] at pair
    have base : gpow leftIndex.val * gpow rightIndex.val = literal :=
      ofK_injective ((ofK_mul _ _).trans pair)
    rw [gpow, pow_succ, pow_add, base, literalBound]
  have capacity : 2 ^ κ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) memoryBound
  have bounded : leftIndex.val + rightIndex.val + 1 < 2 ^ 64 - 1 := by
    have := leftIndex.isLt
    have := rightIndex.isLt
    omega
  have equal := gpow_injOn bounded boundSmall encoded
  exact ⟨leftIndex.val, by omega, leftPower⟩

/-- Each metadata position has the exact upper bound asserted by the guest. -/
def countBound (index : Fin 8) : Nat :=
  if index.val < 6 then 65536 else if index.val = 6 then 17 else 2

/-- Every valid pinned execution supplies the eight bounded exponents consumed by the reader. -/
theorem counts_of_valid (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (index : Fin 8) :
    ∃ count, count < countBound index ∧
      trace.image.read (gpow (2 + index.val)) = some (ofK (gpow count)) := by
  have claimsLiteral : K.ofBits 9272771591053052074 * g = gpow 65536 := by decide +kernel
  have childrenLiteral : K.ofBits 65536 * g = gpow 17 := by decide +kernel
  have daLiteral : K.ofBits 2 * g = gpow 2 := by decide +kernel
  fin_cases index
  · exact count_gadget trace.image valid.1.2.1 2 11 10 65536
      (K.ofBits 9272771591053052074) (by decide) claimsLiteral
      (raw_load input trace valid 1 2 12 rfl)
      (raw_load input trace valid 3 11 13 rfl)
      (raw_mul input trace valid 2 2 11 10 rfl)
      (raw_constant input trace valid 0 10 9272771591053052074 rfl)
  · exact count_gadget trace.image valid.1.2.1 3 14 10 65536
      (K.ofBits 9272771591053052074) (by decide) claimsLiteral
      (raw_load input trace valid 4 3 15 rfl)
      (raw_load input trace valid 6 14 16 rfl)
      (raw_mul input trace valid 5 3 14 10 rfl)
      (raw_constant input trace valid 0 10 9272771591053052074 rfl)
  · exact count_gadget trace.image valid.1.2.1 4 17 10 65536
      (K.ofBits 9272771591053052074) (by decide) claimsLiteral
      (raw_load input trace valid 7 4 18 rfl)
      (raw_load input trace valid 9 17 19 rfl)
      (raw_mul input trace valid 8 4 17 10 rfl)
      (raw_constant input trace valid 0 10 9272771591053052074 rfl)
  · exact count_gadget trace.image valid.1.2.1 5 20 10 65536
      (K.ofBits 9272771591053052074) (by decide) claimsLiteral
      (raw_load input trace valid 10 5 21 rfl)
      (raw_load input trace valid 12 20 22 rfl)
      (raw_mul input trace valid 11 5 20 10 rfl)
      (raw_constant input trace valid 0 10 9272771591053052074 rfl)
  · exact count_gadget trace.image valid.1.2.1 6 23 10 65536
      (K.ofBits 9272771591053052074) (by decide) claimsLiteral
      (raw_load input trace valid 13 6 24 rfl)
      (raw_load input trace valid 15 23 25 rfl)
      (raw_mul input trace valid 14 6 23 10 rfl)
      (raw_constant input trace valid 0 10 9272771591053052074 rfl)
  · exact count_gadget trace.image valid.1.2.1 7 26 10 65536
      (K.ofBits 9272771591053052074) (by decide) claimsLiteral
      (raw_load input trace valid 16 7 27 rfl)
      (raw_load input trace valid 18 26 28 rfl)
      (raw_mul input trace valid 17 7 26 10 rfl)
      (raw_constant input trace valid 0 10 9272771591053052074 rfl)
  · exact count_gadget trace.image valid.1.2.1 8 30 29 17
      (K.ofBits 65536) (by decide) childrenLiteral
      (raw_load input trace valid 20 8 31 rfl)
      (raw_load input trace valid 22 30 32 rfl)
      (raw_mul input trace valid 21 8 30 29 rfl)
      (raw_constant input trace valid 19 29 65536 rfl)
  · exact count_gadget trace.image valid.1.2.1 9 34 33 2
      (K.ofBits 2) (by decide) daLiteral
      (raw_load input trace valid 24 9 35 rfl)
      (raw_load input trace valid 26 34 36 rfl)
      (raw_mul input trace valid 25 9 34 33 rfl)
      (raw_constant input trace valid 23 33 2 rfl)

/-- A checked multiplication computes the exact destination cell from its two actual operands. -/
private theorem raw_mul_value (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (index left right destination : Nat)
    (selected : Pinned.metaRaw[index]? = some (.mul left right destination)) (a b : E)
    (leftRead : trace.image.read (gpow left) = some a)
    (rightRead : trace.image.read (gpow right) = some b) :
    trace.image.read (gpow destination) = some (a * b) := by
  obtain ⟨value, stored, computed⟩ := raw_mul input trace valid index left right destination selected
  change trace.image.read (1 * gpow destination) = some value at stored
  change (trace.image.read (1 * gpow left) >>= fun x =>
    trace.image.read (1 * gpow right) >>= fun y => some (x * y)) = some value at computed
  simp only [one_mul, leftRead, rightRead] at computed
  simpa only [one_mul, ← Option.some.inj computed] using stored

/-- The guest's combined count assertion excludes ordinary integer overflow in the reader's sum. -/
theorem total_of_valid (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (nx dx ns ds : Nat)
    (nxRead : trace.image.read (gpow 2) = some (ofK (gpow nx)))
    (dxRead : trace.image.read (gpow 3) = some (ofK (gpow dx)))
    (nsRead : trace.image.read (gpow 5) = some (ofK (gpow ns)))
    (dsRead : trace.image.read (gpow 6) = some (ofK (gpow ds)))
    (nxBound : nx < 65536) (dxBound : dx < 65536)
    (nsBound : ns < 65536) (dsBound : ds < 65536) :
    nx + dx + ns + ds < 65536 := by
  have xmss := raw_mul_value input trace valid 27 2 3 37 rfl _ _ nxRead dxRead
  have sphincs := raw_mul_value input trace valid 28 5 6 38 rfl _ _ nsRead dsRead
  have combined := raw_mul_value input trace valid 29 37 38 39 rfl _ _ xmss sphincs
  have literal : K.ofBits 9272771591053052074 * g = gpow 65536 := by decide +kernel
  obtain ⟨total, below, totalRead⟩ := count_gadget trace.image valid.1.2.1 39 40 10 65536
    (K.ofBits 9272771591053052074) (by decide) literal
    (raw_load input trace valid 30 39 41 rfl)
    (raw_load input trace valid 32 40 42 rfl)
    (raw_mul input trace valid 31 39 40 10 rfl)
    (raw_constant input trace valid 0 10 9272771591053052074 rfl)
  have same := Option.some.inj (combined.symm.trans totalRead)
  have encoded : gpow (nx + dx + ns + ds) = gpow total := by
    apply ofK_injective
    simpa only [gpow, pow_add, ofK_mul, mul_assoc] using same
  have sumBound : nx + dx + ns + ds < 2 ^ 64 - 1 := by omega
  have totalBound : total < 2 ^ 64 - 1 := by omega
  have equal := gpow_injOn sumBound totalBound encoded
  omega

/-- The actual metadata count checks decode successfully in the exact represented memory image. -/
theorem counts_decoded (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (index : Fin 8) :
    ∃ count, count < countBound index ∧
      (Memory.mk (imageBytes trace.image) trace.κ).cellAt (ofK 1) (2 + index.val) =
        .ok (ofK (gpow count)) ∧
      (Memory.mk (imageBytes trace.image) trace.κ).count (ofK (gpow count)) (countBound index) = .ok count := by
  obtain ⟨count, below, accessed⟩ := counts_of_valid input trace valid index
  have small : trace.κ < 64 := lt_of_le_of_lt valid.1.2.1 (by decide)
  have capacity : 2 ^ minLogMem ≤ 2 ^ trace.κ := Nat.pow_le_pow_right (by decide) valid.1.1
  have minimum : (2 : Nat) ^ minLogMem = 65536 := by decide +kernel
  rw [minimum] at capacity
  have upper : countBound index ≤ 65536 := by fin_cases index <;> decide
  have address : count < 2 ^ trace.κ := lt_of_lt_of_le below (le_trans upper capacity)
  refine ⟨count, below, ?_, ?_⟩
  · exact memory_cellAt_of_read trace.image small 1 (2 + index.val) _
      (by simpa only [one_mul] using accessed)
  · rw [Memory.count, Memory.log_of_power (Memory.mk (imageBytes trace.image) trace.κ) small ⟨count, address⟩]
    simp only [below, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]

end LeanVmSecurity.Recursion.GuestReader.MetaPrefix

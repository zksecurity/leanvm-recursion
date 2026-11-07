/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.Prove
public import LeanVmSecurity.Prover.Fast.NativePaddedEmissionRefinement
public import LeanVmSecurity.Prover.Interpretation
public import LeanVmSecurity.Prover.WitnessCompleteness

/-! Logical bus inputs recovered from the native chronological witness. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization BF64
set_option backward.isDefEq.respectTransparency false

/-- Append one native record to its exact logical table prefix. -/
def appendLogicalRow (machine : Fast.Native.Machine n)
    (rows : Vector (Array (Array Word)) 6) (step : Fast.Native.WordStep) :
    Vector (Array (Array Word)) 6 :=
  let t : Fin 6 := ⟨Fast.Native.table step.instruction % 6, Nat.mod_lt _ (by decide)⟩
  rows.set t (rows[t].push (Fast.Native.row machine step))

/-- One chronological pass constructs the six logical executed prefixes. -/
def logicalPrefixes (machine : Fast.Native.Machine n) : Vector (Array (Array Word)) 6 :=
  machine.steps.foldl (appendLogicalRow machine) (Vector.replicate 6 #[])

/-- The native prefix pass equals filtering records in chronological order for each table. -/
theorem logicalPrefix_fold (machine : Fast.Native.Machine n) (steps : List Fast.Native.WordStep)
    (rows : Vector (Array (Array Word)) 6) (t : Fin 6) :
    (steps.foldl (appendLogicalRow machine) rows)[t] = rows[t] ++
      ((steps.filter (fun step => Fast.Native.table step.instruction = t.val)).map
        (Fast.Native.row machine)).toArray := by
  induction steps generalizing rows with
  | nil => exact Array.append_empty.symm
  | cons step steps ih =>
    rw [List.foldl_cons, ih]
    unfold appendLogicalRow
    have hmod : Fast.Native.table step.instruction % 6 = Fast.Native.table step.instruction :=
      Nat.mod_eq_of_lt (Fast.Native.table_bound step.instruction)
    simp only [Fin.getElem_fin, Vector.getElem_set, hmod]
    by_cases selected : Fast.Native.table step.instruction = t.val
    · rw [List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using selected)]
      simp only [selected, ↓reduceIte, List.map_cons]
      rw [List.toArray_cons, Array.push_eq_append, Array.append_assoc]
    · rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using selected)]
      simp only [selected, ↓reduceIte]

/-- Each logical prefix contains exactly the native records of its selected table. -/
theorem logicalPrefixes_get (machine : Fast.Native.Machine n) (t : Fin 6) :
    (logicalPrefixes machine)[t] =
      ((machine.steps.toList.filter (fun step => Fast.Native.table step.instruction = t.val)).map
        (Fast.Native.row machine)).toArray := by
  rw [logicalPrefixes, ← Array.foldl_toList, logicalPrefix_fold]
  simp only [Fin.getElem_fin, Vector.getElem_replicate, Array.empty_append]

/-- Native logical prefixes have exactly the reference witness's interpreted field rows. -/
theorem logicalPrefixes_fields (prog : Program) (machine : Fast.Native.Machine (2 ^ memoryLog))
    (hf : 24 * 2 ^ memoryLog < USize.size) (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (built : Fast.WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (addressed : machine.Addressed machine.book) (t : Fin 6) :
    ((logicalPrefixes machine)[t].map (Array.map Word.toField)) =
      (((machine.view memoryLog).witness prog).rows (tableOpcode t)).toArray := by
  apply Array.toList_inj.mp
  rw [logicalPrefixes_get, Fast.Native.witness_rows]
  simp only [Array.toList_map, List.map_map, Function.comp_def,
    Fast.Native.table_opcode]
  apply List.map_congr_left
  intro step member
  have source : step ∈ machine.steps :=
    Array.mem_toList_iff.mp (List.mem_filter.mp member).1
  exact Fast.Native.row_eq memoryLog hf bound machine.book built machine step (addressed step source)

/-- The bus input announces exactly the witness's public layout. -/
theorem inputOfMachine_layout (prog : Program) (machine : Fast.Native.Machine (2 ^ memoryLog))
    (cap : memoryLog ≤ maxLogMem) :
    (inputOfMachine prog memoryLog machine).layout = witnessLayout ((machine.view memoryLog).witness prog) := by
  have prefixes (t : Fin 6) : (logicalPrefixes machine)[t].size =
      (Fast.Native.tableCountsFrom machine.steps.toList (Array.replicate 6 0))[t.val]?.getD 0 := by
    rw [logicalPrefixes_get, List.size_toArray, List.length_map, Fast.Native.tableCounts_get]
  rw [← Fast.Native.builder_layout_eq prog machine cap]
  simp only [inputOfMachine, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  apply congrArg (fun counts => Layout.mk counts memoryLog)
  funext t
  exact prefixes t

/-- The complete native padding row has the reference logical field interpretation. -/
theorem logicalPadding_fields (t : Fin 6) :
    ((if t.val = 5 then Array.replicate 65 (Word.mk 0) ++
        (Fast.Native.middleState (Array.replicate 25 0)).map Word.mk ++
        (CompStark.Keccak.f1600 (Array.replicate 25 0)).map Word.mk
      else Array.replicate (opcodeWidth (tableOpcode t)) (Word.mk 0)).map Word.toField) =
        paddingRow (tableOpcode t) := by
  have hz : Array.replicate 25 (0 : UInt64) = Array.ofFn (fun _ : Fin 25 => 0) := by
    apply Array.ext
    · simp only [Array.size_replicate, Array.size_ofFn]
    · intro i hi hj
      simp only [Array.getElem_replicate, Array.getElem_ofFn]
  by_cases ht : t.val = 5
  · have hop : tableOpcode t = .keccak := (Fast.Native.tableOpcode_keccak t).mpr ht
    rw [ite_eq_left ht, hop, paddingRow, ite_eq_left rfl, Array.map_append, Array.map_append,
      Array.map_replicate, hz, Fast.Native.middleState_words, Fast.Native.permutation_words]
    rfl
  · have hop : tableOpcode t ≠ .keccak := fun h => ht ((Fast.Native.tableOpcode_keccak t).mp h)
    simp only [ht, ↓reduceIte, Array.map_replicate, paddingRow, hop]
    rfl

/-- Each bus input table is the complete padded logical witness table, including virtual lanes. -/
theorem inputOfMachine_rows (prog : Program) (machine : Fast.Native.Machine (2 ^ memoryLog))
    (hf : 24 * 2 ^ memoryLog < USize.size) (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (built : Fast.WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (addressed : machine.Addressed machine.book) (cap : memoryLog ≤ maxLogMem) (t : Fin 6) :
    ((inputOfMachine prog memoryLog machine).rows[t].map (Array.map Word.toField)) =
      paddedRows ((machine.view memoryLog).witness prog) t := by
  simp only [inputOfMachine, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure,
    Fin.getElem_fin, Vector.getElem_ofFn]
  change (((logicalPrefixes machine)[t] ++ Array.replicate
    (2 ^ (Layout.mk (fun t => (logicalPrefixes machine)[t].size) memoryLog).height t -
      (logicalPrefixes machine)[t].size) _).map (Array.map Word.toField)) = _
  have hheight : (Layout.mk (fun t => (logicalPrefixes machine)[t].size) memoryLog).height t =
      (witnessLayout ((machine.view memoryLog).witness prog)).height t := by
    have counts : (fun t => (logicalPrefixes machine)[t].size) =
        (witnessLayout ((machine.view memoryLog).witness prog)).executed := by
      funext t
      have size := congrArg Array.size (logicalPrefixes_fields prog machine hf bound built addressed t)
      simpa only [Array.size_map, List.size_toArray, witnessLayout] using size
    change (Layout.mk _ _).height t = (Layout.mk _ _).height t
    rw [counts, Fast.Native.imageOf_view_log machine cap]
    rfl
  rw [Array.map_append, Array.map_replicate, logicalPadding_fields, hheight,
    logicalPrefixes_fields prog machine hf bound built addressed t]
  have size := congrArg Array.size (logicalPrefixes_fields prog machine hf bound built addressed t)
  simp only [Array.size_map, List.size_toArray] at size
  rw [size]
  rfl

/-- Native bus memory cells, including unwritten zeros, have exactly the witness memory limbs. -/
theorem inputOfMachine_memory (prog : Program) (machine : Fast.Native.Machine n) :
    ((inputOfMachine prog memoryLog machine).memory.map fun a => limbs a.toField) =
      memRows ((machine.view memoryLog).witness prog).data := by
  rw [Fast.Native.memRows_view]
  simp only [inputOfMachine, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure,
    Array.map_ofFn, Function.comp_def]
  apply congrArg Array.ofFn
  funext i
  apply congrArg limbs
  have peek := Fast.WordMemory.peek_eq machine.memory i.val
  simp only [Fast.WordMemory.view, Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some] at peek
  rw [← peek]
  cases machine.memory.peek i.val <;> rfl

/-- Every native generator address is the canonical protocol generator power. -/
theorem inputOfMachine_indices (prog : Program) (machine : Fast.Native.Machine n)
    (hf : 24 * n < USize.size) (built : Fast.WordBook.build n hf = .ok machine.book)
    (i : Fin (max n (2 ^ prog.logSize))) :
    ((inputOfMachine prog memoryLog machine).indices[i.val]!).toField = gpow i.val := by
  simp only [inputOfMachine, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [getElem!_pos _ i.val (by rw [Array.size_ofFn]; exact i.isLt), Array.getElem_ofFn]
  exact Fast.WordBook.power_build n hf machine.book built i.val

/-- Memory-finalization words are exactly the reference witness's retained multiplicity powers. -/
theorem inputOfMachine_memoryFinalize (prog : Program) (machine : Fast.Native.Machine (2 ^ memoryLog))
    (hf : 24 * 2 ^ memoryLog < USize.size) (cap : memoryLog ≤ maxLogMem)
    (built : Fast.WordBook.build (2 ^ memoryLog) hf = .ok machine.book) :
    ((inputOfMachine prog memoryLog machine).memoryFinalize.map Word.toField) =
      pieceWords ((machine.view memoryLog).witness prog) .memoryFinalize := by
  have hlog := Fast.Native.imageOf_view_log (prog := prog) machine cap
  have hex : 2 ^ (imageOf ((machine.view memoryLog).witness prog).data).1 = 2 ^ memoryLog := by rw [hlog]
  apply Array.ext
  · simp only [inputOfMachine, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure,
      Array.size_map, Array.size_ofFn, pieceWords, hex]
  · intro i hi hj
    have hin : i < 2 ^ memoryLog := by
      simpa only [inputOfMachine, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure,
        Array.size_map, Array.size_ofFn] using hi
    rw [Array.getElem_map]
    simp only [inputOfMachine, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure] at *
    rw [Array.getElem_ofFn]
    have h := Fast.Native.memoryFinalize_piece_word prog machine hf cap built ⟨i, hin⟩
    rw [getElem!_pos machine.memory.counts i hin, ← h]
    rw [Array.getElem?_eq_getElem hj]
    rfl

/-- Bytecode-finalization words are exactly the reference witness's retained instruction powers. -/
theorem inputOfMachine_bytecodeFinalize (prog : Program) (machine : Fast.Native.Machine n)
    (hf : 24 * n < USize.size) (built : Fast.WordBook.build n hf = .ok machine.book) :
    ((inputOfMachine prog memoryLog machine).bytecodeFinalize.map Word.toField) =
      pieceWords ((machine.view memoryLog).witness prog) .bytecodeFinalize := by
  simp only [inputOfMachine, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Array.map_ofFn,
    Function.comp_def, pieceWords]
  apply congrArg Array.ofFn
  funext i
  rw [Fast.WordBook.power_build n hf machine.book built]
  rfl

/-- Field interpretation of every native input component against the retained logical witness. -/
structure Input.Refines {prog : Program} (input : Input prog) (w : Witness prog) : Prop where
  /-- Public table counts and memory logarithm. -/
  layout : input.layout = witnessLayout w
  /-- Complete padded tables, including virtual Keccak output columns. -/
  rows : ∀ t : Fin 6, input.rows[t].map (Array.map Word.toField) = paddedRows w t
  /-- Packed extension memory in canonical limb order. -/
  memory : (input.memory.map fun a => limbs a.toField) = memRows w.data
  /-- Address powers cover both boundary domains. -/
  indices_size : input.indices.size = max input.memory.size (2 ^ prog.logSize)
  /-- Every address is the protocol's canonical generator power. -/
  indices : ∀ i < input.indices.size, input.indices[i]!.toField = gpow i
  /-- Final multiplicities on memory cells. -/
  memoryFinalize : input.memoryFinalize.map Word.toField = pieceWords w .memoryFinalize
  /-- Final multiplicities on public bytecode entries. -/
  bytecodeFinalize : input.bytecodeFinalize.map Word.toField = pieceWords w .bytecodeFinalize

/-- Logical input construction preserves the complete native witness interpretation. -/
theorem inputOfMachine_refines (prog : Program) (machine : Fast.Native.Machine (2 ^ memoryLog))
    (hf : 24 * 2 ^ memoryLog < USize.size) (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (built : Fast.WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (addressed : machine.Addressed machine.book) (cap : memoryLog ≤ maxLogMem) :
    (inputOfMachine prog memoryLog machine).Refines ((machine.view memoryLog).witness prog) := by
  refine ⟨inputOfMachine_layout prog machine cap,
    inputOfMachine_rows prog machine hf bound built addressed cap,
    inputOfMachine_memory prog machine, ?_, ?_,
    inputOfMachine_memoryFinalize prog machine hf cap built,
    inputOfMachine_bytecodeFinalize prog machine hf built⟩
  · simp only [inputOfMachine, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Array.size_ofFn]
  · intro i hi
    have hin : i < max (2 ^ memoryLog) (2 ^ prog.logSize) := by
      simpa only [inputOfMachine, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure,
        Array.size_ofFn] using hi
    exact inputOfMachine_indices prog machine hf built ⟨i, hin⟩

/-- A successful native run supplies a complete logical input bridge without record-level hypotheses. -/
theorem execute_input_refines (code : Executable) (input : PublicInput) (memoryLog fuel : Nat)
    (fits : 24 * 2 ^ memoryLog < USize.size) (machine : Fast.Native.Machine (2 ^ memoryLog))
    (success : Fast.Native.execute code input memoryLog fuel = .ok machine) :
    (inputOfMachine code.program memoryLog machine).Refines
      ((machine.view memoryLog).witness code.program) := by
  obtain ⟨built, addressed⟩ := Fast.Native.execute_addressed code input memoryLog fuel fits machine success
  have admitted := Fast.Native.execute_admitted code input memoryLog fuel machine success
  simp only [Bool.and_eq_true, decide_eq_true_eq] at admitted
  have cap := admitted.1.1.1.2
  have bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1 := by
    have small : 2 ^ memoryLog ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) cap
    omega
  exact inputOfMachine_refines code.program machine fits bound built addressed cap

/-- Successful capped native execution gives the exact extractor-side logical tables and a satisfied witness. -/
theorem execute_input_complete (code : Executable) (input : PublicInput) (memoryLog fuel : Nat)
    (fits : 24 * 2 ^ memoryLog < USize.size) (machine : Fast.Native.Machine (2 ^ memoryLog))
    (success : Fast.Native.execute code input memoryLog fuel = .ok machine)
    (heights : ∀ op, (((machine.view memoryLog).witness code.program).rows op).length ≤ 2 ^ maxLogRows) :
    let w := (machine.view memoryLog).witness code.program
    (inputOfMachine code.program memoryLog machine).Refines w ∧
      SatisfiedBy code.program input w ∧
      ∀ t : Fin 6, ((inputOfMachine code.program memoryLog machine).rows[t].map
        (Array.map Word.toField)).toList =
          LeanVmSecurity.Instance.logicalRows code.program (witnessLayout w) (physicalTable w) t := by
  dsimp only
  have bridge := execute_input_refines code input memoryLog fuel fits machine success
  have valid := Fast.Native.execute_satisfied code input memoryLog fuel fits machine success heights
  refine ⟨bridge, valid, ?_⟩
  intro t
  rw [bridge.rows t, logicalRows_physicalTable _ valid.caps.memory_shape valid.constraints valid.keccak]

end LeanVmSecurity.Prover.Bus

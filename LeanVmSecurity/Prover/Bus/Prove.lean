/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Bus.PreparedForm
public import LeanVmSecurity.Prover.Bus.Gkr
public import LeanVmSecurity.Prover.Bus.Opening
public import LeanVmSecurity.Prover.Fast.NativeStack

/-! Fingerprint leaves, framework openings, and private per-table bus debts. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol BF64

/-- The six logical row tables and the five boundary columns produced by execution. -/
structure Input (prog : Program) where
  /-- Public row and memory sizes. -/
  layout : Layout
  /-- Logical rows, including the production padding and virtual Keccak output. -/
  rows : Vector (Array (Array Word)) 6
  /-- Three memory limbs per cell, zero on uninitialized cells. -/
  memory : Array WordExt3
  /-- Generator-power addresses shared by the memory and bytecode boundary tuples. -/
  indices : Array Word
  /-- Final memory multiplicities as generator powers. -/
  memoryFinalize : Array Word
  /-- Final bytecode multiplicities as generator powers. -/
  bytecodeFinalize : Array Word

/-- Append one chronological row to its selected logical table. -/
@[inline] def appendRow (rows : Vector (Array (Array Word)) 6) (table : Fin 6)
    (row : Array Word) : Vector (Array (Array Word)) 6 :=
  rows.set table (rows[table].push row)

/-- Release the selected prefix from the outer vector before extending its array. -/
@[inline] def appendRowUnique (rows : Vector (Array (Array Word)) 6) (table : Fin 6)
    (row : Array Word) : Vector (Array (Array Word)) 6 :=
  let (prior, cleared) := rows.swapAt table.val #[]
  cleared.set table (prior.push row)

/-- Releasing the outer reference preserves every coordinate of the logical tables. -/
@[csimp] theorem appendRow_code : appendRow = appendRowUnique := by
  funext rows table row
  change rows.set table (rows[table].push row) =
    (rows.set table #[]).set table (rows[table].push row)
  simp only [Vector.set_set]

/-- Build logical input tables from the native witness, without reading any reference dump. -/
def inputOfMachine (prog : Program) (memoryLog : Nat) (machine : Fast.Native.Machine n) : Input prog := Id.run do
  let mut rows : Vector (Array (Array Word)) 6 := Vector.replicate 6 #[]
  for step in machine.steps do
    let t : Fin 6 := ⟨Fast.Native.table step.instruction % 6, Nat.mod_lt _ (by decide)⟩
    rows := appendRow rows t (Fast.Native.row machine step)
  let layout : Layout := ⟨fun t => rows[t].size, memoryLog⟩
  let middle := Fast.Native.middleState (Array.replicate 25 0)
  let output := CompStark.Keccak.f1600 (Array.replicate 25 0)
  rows := Vector.ofFn fun t =>
    let padding := if t.val = 5 then Array.replicate 65 (Word.mk 0) ++ middle.map Word.mk ++ output.map Word.mk
      else Array.replicate (opcodeWidth (tableOpcode t)) (Word.mk 0)
    rows[t] ++ Array.replicate (2 ^ layout.height t - rows[t].size) padding
  return ⟨layout, rows, Array.ofFn (fun i : Fin n =>
    (machine.memory.peek i.val).getD ⟨⟨0⟩, ⟨0⟩, ⟨0⟩⟩),
    Array.ofFn (fun i : Fin (max n (2 ^ prog.logSize)) => machine.book.power i.val),
    Array.ofFn (fun i : Fin n => machine.book.power machine.memory.counts[i.val]!),
    Array.ofFn (fun i : Fin (2 ^ prog.logSize) => machine.book.power (machine.bytecodeCounts[i.val]?.getD 0))⟩

/-- Insert one monomial, combining its coefficient with an existing identical monomial. -/
def insertTerm (weight : Scalar) (columns : List Nat) : Form → Form
  | [] => [(weight, columns)]
  | (other, indices) :: rest =>
      if columns = indices then (add weight other, indices) :: rest
      else (other, indices) :: insertTerm weight columns rest

/-- Combining equal monomials preserves their polynomial value. -/
theorem eval_insertTerm (weight : Scalar) (columns : List Nat) (terms : Form) (v : Nat → Scalar) :
    (eval (insertTerm weight columns terms) v).toField =
      weight.toField * (monomial v columns).toField + (eval terms v).toField := by
  induction terms with
  | nil => simp only [insertTerm, eval, add_toField, mul_toField, zero_toField]
  | cons term rest ih =>
    rcases term with ⟨other, indices⟩
    by_cases h : columns = indices
    · subst columns
      simp only [insertTerm, ↓reduceIte, eval, add_toField, mul_toField]
      ring
    · simp only [insertTerm, h, ↓reduceIte, eval, add_toField, mul_toField, ih]
      ring

/-- Sum equal monomials once before processing any row. -/
def normalize (terms : Form) : Form :=
  terms.foldr (fun (weight, columns) result =>
    if equal weight zero then result else insertTerm weight columns result) []

/-- Sparse normalization preserves the protocol polynomial at every column assignment. -/
theorem normalize_refines (terms : Form) (v : Nat → Scalar) :
    (eval (normalize terms) v).toField = (eval terms v).toField := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    rcases term with ⟨weight, columns⟩
    unfold normalize at ih
    by_cases h : equal weight zero = true
    · have hw : weight.toField = 0 := (equal_iff weight zero).mp h
      simp only [normalize, List.foldr_cons, h, ↓reduceIte, ih,
        eval, add_toField, mul_toField, hw, zero_mul, zero_add]
    · simp only [normalize, List.foldr_cons, h, Bool.false_eq_true, ↓reduceIte,
        eval_insertTerm, ih, eval, add_toField, mul_toField]

/-- Evaluate one public or committed boundary tuple at an integer row. -/
def boundaryTuple (prog : Program) (input : Input prog) (source : Source) (i : Nat) : Array Word :=
  match source with
  | .state push =>
    let regs := if push then Regs.initial else Regs.final prog
    #[⟨1⟩, .ofField regs.pc, .ofField regs.fp]
  | .memory push =>
    let cell := input.memory[i]!
    #[⟨2⟩, input.indices[i]!, if push then ⟨1⟩ else input.memoryFinalize[i]!, cell.c0, cell.c1, cell.c2]
  | .bytecode push =>
    let fields := entry (prog.code ⟨i % 2 ^ prog.logSize, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
    #[⟨4⟩, input.indices[i]!, if push then ⟨1⟩ else input.bytecodeFinalize[i]!] ++
      fields.toArray.map Word.ofField
  | _ => #[]

/-- Fingerprint one tuple with the multilinear alpha weights. -/
def fingerprint (weights : Array Scalar) (beta : Scalar) (tuple : Array Word) : Scalar := Id.run do
  let mut result := beta
  for i in [:tuple.size] do
    result := add result (WordExt3.mulScalar weights[i]! tuple[i]!)
  return result

/-- Sparse affine form of a fixed-width boundary fingerprint. -/
def fingerprintForm (weights : Array Scalar) (beta : Scalar) (width : Nat) : Form :=
  (beta, []) :: (List.range width).map (fun i => (weights[i]!, [i]))
/-- The affine form equals the ordered production fingerprint accumulator. -/
theorem fingerprintForm_eq (weights : Array Scalar) (beta : Scalar) (tuple : Array Word) :
    evalBase (fingerprintForm weights beta tuple.size) (fun c => tuple[c]!) =
      fingerprint weights beta tuple := by
  apply WordExt3.toField_injective
  have h (indices : List Nat) (start : Scalar) :
      (indices.foldl (fun acc i => add acc (WordExt3.mulScalar weights[i]! tuple[i]!)) start).toField =
        start.toField + (evalBase (indices.map (fun i => (weights[i]!, [i]))) (fun c => tuple[c]!)).toField := by
    induction indices generalizing start with
    | nil => simp only [List.foldl_nil, List.map_nil, evalBase, zero_toField, add_zero]
    | cons i rest ih =>
      simp only [List.foldl_cons, List.map_cons, evalBase, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, baseMonomial, add_toField]
      rw [ih, add_toField]
      ring
  simp only [fingerprint, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, ← List.range_eq_range']
  rw [h]
  simp only [fingerprintForm, evalBase, List.isEmpty_nil, ↓reduceIte, add_toField]
/-- A boundary source has the same fixed tuple width at every row. -/
theorem boundaryTuple_size (prog : LeanVmSecurity.Semantics.Program) (input : Input prog)
    (source : LeanVmSecurity.Protocol.Source) (i : Nat) :
    (boundaryTuple prog input source i).size = (boundaryTuple prog input source 0).size := by
  cases source <;> simp only [boundaryTuple, List.size_toArray, Array.size_append,
    Array.size_map, Vector.size_toArray, List.length_cons, List.length_nil]

/-- Shared boundary maps preserve the exact fingerprint at every source row. -/
theorem preparedBoundary_eq (prog : Program) (input : Input prog) (source : Source)
    (weights : Array Scalar) (beta : Scalar) (count i : Nat) :
    evalPreparedBase
      ((fingerprintForm weights beta (boundaryTuple prog input source 0).size).map (prepareBaseTerm count))
      (fun c => (boundaryTuple prog input source i)[c]!) =
        fingerprint weights beta (boundaryTuple prog input source i) := by
  rw [evalPreparedBase_eq, ← boundaryTuple_size prog input source i, fingerprintForm_eq]

/-- Stack explicit source prefixes in stable descending-height order. -/
def buildLeaves (prog : Program) (input : Input prog) (weights : Array Scalar) (beta : Scalar)
    (side : Fin 3) : Array Scalar := Id.run do
  let mut leaves := #[]
  for source in sortedSources input.layout prog side do
    let sparse := match source with
      | .table _ _ | .count _ _ => normalize (sourceForm weights beta source)
      | _ => fingerprintForm weights beta (boundaryTuple prog input source 0).size
    let form := sparse.map (prepareBaseTerm (2 ^ source.height input.layout prog))
    let block := Array.ofFn fun i : Fin (2 ^ source.height input.layout prog) =>
      match source with
      | .table t _ | .count t _ =>
        if i.val < input.layout.executed t then
          evalPreparedBase form (fun c => ((input.rows[t])[i.val]!)[c]!)
        else one
      | _ =>
        let tuple := boundaryTuple prog input source i.val
        evalPreparedBase form (fun c => tuple[c]!)
    leaves := leaves ++ block
  return leaves

/-- Aligned block selector at the common bus point. -/
def selector (depth height offset : Nat) (point : Array Scalar) : Scalar := Id.run do
  let mut result := one
  for k in [height:depth] do
    result := mul result (if (offset / 2 ^ k) % 2 == 1 then point[k]! else add one point[k]!)
  return result

/-- A private table debt evaluated on its original base rows with shared coefficients. -/
@[inline] def formSigma (form : Form) (rows : Array (Array Word)) (equality : Array Scalar) : Scalar := Id.run do
  let prepared := form.map (prepareBaseTerm equality.size)
  let mut result := zero
  for i in [:equality.size] do
    let value := evalPreparedBase prepared (fun c => (rows[i]!)[c]!)
    result := add result (mul equality[i]! value)
  return result

/-- The GKR endpoint, private bus forms and their equality-weighted per-table sums. -/
structure Result where
  /-- GKR roots, common point and leaf claims. -/
  gkr : GkrResult
  /-- Source-selector-weighted bus polynomials, side-major. -/
  forms : Vector (Vector Form 6) 3
  /-- Per-table shares used by waiting-table rounds, never transmitted. -/
  sigmas : Vector (Vector Scalar 6) 3

/-- Source assembly retains its transcript, three side forms, opening deduplication and aligned offset. -/
structure SourceCollection where
  /-- Transcript after the emitted boundary openings. -/
  writer : Writer
  /-- Side-major table forms in source order. -/
  forms : Vector (Vector Form 6) 3
  /-- Indices of boundary columns already opened. -/
  seen : Array Nat
  /-- Aligned leaf offset within the current bus side. -/
  offset : Nat
/-- Append one selector-weighted table source to its owning side and table. -/
def addSourceForm (forms : Vector (Vector Form 6) 3) (side : Fin 3)
    (weight : Scalar) (weights : Array Scalar) (beta : Scalar) (source : Source) :
    Vector (Vector Form 6) 3 :=
  match source with
  | .table t _ | .count t _ =>
    forms.set side ((forms[side]).set t ((forms[side])[t] ++ scale weight (sourceForm weights beta source)))
  | _ => forms
/-- Emit each requested memory or bytecode boundary column once, in production order. -/
def sourceOpenings (prog : Program) (input : Input prog) (preparedPoint : Array CompStark.Sumcheck.Prepared)
    (source : Source) (writer : Writer) (seen : Array Nat) : Except String (Writer × Array Nat) := do
  let mut writer := writer
  let mut seen := seen
  let height := source.height input.layout prog
  match source with
  | .memory push =>
    let point := preparedPoint.extract 0 height
    if !push && !(seen.contains 3) then
      writer := writer.write (← baseOpening input.memoryFinalize point)
      seen := seen.push 3
    for c in [:3] do
      if !(seen.contains c) then
        let column := input.memory.map fun value => if c == 0 then value.c0 else if c == 1 then value.c1 else value.c2
        writer := writer.write (← baseOpening column point)
        seen := seen.push c
  | .bytecode push =>
    if !push && !(seen.contains 4) then
      writer := writer.write (← baseOpening input.bytecodeFinalize (preparedPoint.extract 0 height))
      seen := seen.push 4
  | _ => pure ()
  return (writer, seen)
/-- Process one aligned source block while retaining its table contribution through opening effects. -/
def collectSource (prog : Program) (input : Input prog) (depth : Nat) (point : Array Scalar)
    (preparedPoint : Array CompStark.Sumcheck.Prepared) (weights : Array Scalar) (beta : Scalar)
    (side : Fin 3) (state : SourceCollection) (source : Source) : Except String SourceCollection := do
  let (writer, seen) ← sourceOpenings prog input preparedPoint source state.writer state.seen
  let height := source.height input.layout prog
  let forms := addSourceForm state.forms side (selector depth height state.offset point) weights beta source
  return ⟨writer, forms, seen, state.offset + 2 ^ height⟩
/-- Process the complete descending-height source schedule of one bus side. -/
def collectSide (prog : Program) (input : Input prog) (depth : Nat) (point : Array Scalar)
    (preparedPoint : Array CompStark.Sumcheck.Prepared) (weights : Array Scalar) (beta : Scalar)
    (state : SourceCollection) (side : Fin 3) : Except String SourceCollection :=
  (sortedSources input.layout prog side).foldlM
    (collectSource prog input depth point preparedPoint
      (if side.val = 2 then #[one] ++ Array.replicate 15 zero else weights)
      (if side.val = 2 then zero else beta) side) {state with offset := 0}
/-- Collect all side forms and boundary openings with one prepared recycled point. -/
def collectSources (prog : Program) (input : Input prog) (depth : Nat) (point : Array Scalar)
    (weights : Array Scalar) (beta : Scalar) (writer : Writer) : Except String SourceCollection :=
  (List.finRange 3).foldlM (collectSide prog input depth point (point.map CompStark.Sumcheck.prepare) weights beta)
    ⟨writer, Vector.replicate 3 (Vector.replicate 6 []), #[], 0⟩

/-- Construct the three trees, run their common GKR, and emit fresh boundary openings. -/
def prove (prog : Program) (input : Input prog) (writer : Writer) : Except String (Result × Writer) := do
  let mut writer := writer
  let mut alpha := #[]
  for _ in [0:4] do
    let (r, next) := writer.sample
    writer := next
    alpha := alpha.push r
  let (beta, next) := writer.sample
  writer := next
  let weights := equalityTable alpha
  let countWeights := #[one] ++ Array.replicate 15 zero
  let leaves := Vector.ofFn fun side : Fin 3 =>
    buildLeaves prog input (if side.val = 2 then countWeights else weights)
      (if side.val = 2 then zero else beta) side
  let depth := Nat.clog 2 (max 1 (leaves.toArray.foldl (fun n values => max n values.size) 0))
  let (gkr, next) ← proveGkr depth leaves writer
  writer := next
  let collection ← collectSources prog input depth gkr.point weights beta writer
  writer := collection.writer
  let forms := collection.forms.map (fun fs => fs.map normalize)
  let sigmas := forms.map fun fs => Vector.ofFn fun t =>
    let eq := equalityTable (gkr.point.extract 0 (input.layout.height t))
    formSigma fs[t] input.rows[t] eq
  return (⟨gkr, forms, sigmas⟩, writer)

end LeanVmSecurity.Prover.Bus

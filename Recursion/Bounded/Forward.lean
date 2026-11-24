/-
  Recursion.Bounded.Forward

  The oracle reduction: where its parts are placed, and its finish on an output whose tree has few
  distinct nodes.
-/

module

public import Recursion.Salted.Reduction
public import Recursion.Salted.BitLength
public import Recursion.Bounded.Evaluations
public import Recursion.Prepare.Correct
public import Recursion.Record.Program

/-!
# The oracle reduction

`oracleReductionProgram A E Q T depth part` runs the adversary `A`, passing its calls for the
permutation on and recording them, then the preparation `E` on its output, whose calls for the
permutation are the reduction's own, with a continuation that runs the record reader `Q` on the
prepared root and the record, the tree extractor `T` at the depth on the prepared output and the
records writer, and outputs the field `part` of the records.

* `oracle_entry`, `oracle_resume`, `oracle_finish`, `oracle_rest`, `oracle_holdsWriter`,
  `oracle_holdsPreparation`, `oracle_holdsReader`, `oracle_holdsExtractor`,
  `oracle_holdsAdversary`: where its parts are placed.
* `records_decode_inv`: a value read as records is a constructor of their four parts.
* **`finish_records`**: at the preparation's and the reader's programs, a call at `c` steps,
  where the adversary's raw output parses as the root output `o`, the record's forward calls are
  answered by Keccak-f[1600] and the extractor's run outputs a list of at most `nodes` nodes, the
  finish on the output, the salt's input and the record continues, its calls answered by
  Keccak-f[1600], to the field `part` of a value read as those nodes' records, within the
  preparation's price, `c` steps for each of its calls, the reader's price, the extractor's budget,
  the writer's and `60`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics

@[expose] public section

attribute [local irreducible] instFintypeDigest

/-! ## The layout -/

section Layout

variable (A E Q T : MachineProgram) (depth part : ℕ)

/-- The preparation's index in the oracle reduction. -/
abbrev oraclePreparationIndex : ℕ := 4 + recordsWriter.toList.length

/-- The record reader's index in the oracle reduction, for the preparation `E`. -/
abbrev oracleReaderIndex : ℕ := oraclePreparationIndex + E.toList.length

/-- The extractor's index in the oracle reduction, for the preparation `E` and the reader `Q`. -/
abbrev oracleExtractorIndex : ℕ := oracleReaderIndex E + Q.toList.length

/-- The adversary's index in the oracle reduction, for the preparation `E`, the reader `Q` and the
extractor `T`. -/
abbrev oracleAdversaryIndex : ℕ := oracleExtractorIndex E Q + T.toList.length

theorem oracle_entry :
    (oracleReductionProgram A E Q T depth part)[0]? =
      some (forwardEntry 2 1 (oracleAdversaryIndex E Q T)) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp),
    Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp),
    Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_resume :
    (oracleReductionProgram A E Q T depth part)[1]? = some (forwardResume 2 1) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_finish :
    (oracleReductionProgram A E Q T depth part)[2]? =
      some (reductionFinish oraclePreparationIndex 3) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_rest :
    (oracleReductionProgram A E Q T depth part)[3]? =
      some (reductionRest depth part 4 (oracleReaderIndex E) (oracleExtractorIndex E Q)) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_holdsWriter :
    HoldsShifted 4 recordsWriter (oracleReductionProgram A E Q T depth part) := by
  intro f b hb
  have hf : f < Array.size recordsWriter := (Array.getElem?_eq_some_iff.mp hb).1
  unfold oracleReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_right (by simp)]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Array.getElem?_map]
  rw [show f + 4 - (3 + 1) = f by omega, hb]
  rfl

theorem oracle_holdsPreparation :
    HoldsShifted oraclePreparationIndex E (oracleReductionProgram A E Q T depth part) := by
  intro f b hb
  simp only [oraclePreparationIndex, Array.length_toList]
  have hf : f < Array.size E := (Array.getElem?_eq_some_iff.mp hb).1
  unfold oracleReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by simp)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (4 + Array.size recordsWriter) - (3 + 1 + Array.size recordsWriter) = f by omega, hb]
  rfl

theorem oracle_holdsReader :
    HoldsShifted (oracleReaderIndex E) Q (oracleReductionProgram A E Q T depth part) := by
  intro f b hb
  simp only [oracleReaderIndex, oraclePreparationIndex, Array.length_toList]
  have hf : f < Array.size Q := (Array.getElem?_eq_some_iff.mp hb).1
  unfold oracleReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_right (by simp; omega)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (4 + Array.size recordsWriter + Array.size E) -
      (3 + 1 + Array.size recordsWriter + Array.size E) = f by omega, hb]
  rfl

theorem oracle_holdsExtractor :
    HoldsShifted (oracleExtractorIndex E Q) T (oracleReductionProgram A E Q T depth part) := by
  intro f b hb
  simp only [oracleExtractorIndex, oracleReaderIndex, oraclePreparationIndex, Array.length_toList]
  have hf : f < Array.size T := (Array.getElem?_eq_some_iff.mp hb).1
  unfold oracleReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by simp; omega)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (4 + Array.size recordsWriter + Array.size E + Array.size Q) -
      (3 + 1 + Array.size recordsWriter + Array.size E + Array.size Q) = f by omega, hb]
  rfl

theorem oracle_holdsAdversary :
    HoldsShifted (oracleAdversaryIndex E Q T) A (oracleReductionProgram A E Q T depth part) := by
  intro f b hb
  simp only [oracleAdversaryIndex, oracleExtractorIndex, oracleReaderIndex, oraclePreparationIndex,
    Array.length_toList]
  unfold oracleReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_right (by simp; omega)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (4 + Array.size recordsWriter + Array.size E + Array.size Q +
      Array.size T) - (3 + 1 + Array.size recordsWriter + Array.size E + Array.size Q +
        Array.size T) = f by omega, hb]
  rfl

end Layout

/-! ## The finish -/

variable {G : SaltedGuest}

/-- **A value read as records** is a constructor of tag `0` whose four fields are read as the
records' four parts. -/
theorem records_decode_inv {r : MachineValue} {records : Records}
    (h : decodeValue r = some records) :
    ∃ vc vp vb vm, r = .constructor 0 [vc, vp, vb, vm] ∧ decodeValue vc = some records.collisions ∧
      decodeValue vp = some records.proofs ∧ decodeValue vb = some records.batchings ∧
      decodeValue vm = some records.matrices := by
  unfold decodeValue instMachineDecodingRecords at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c, hc, p, hp, b, hb, m, hm, rfl⟩ := h
    exact ⟨_, _, _, _, rfl, hc, hp, hb, hm⟩
  · cases h

instance : Recursion.ErasureTree.ShiftFixed (Common.PermutationQuery KeccakState) :=
  ⟨fun k q ↦ by
    cases q with
    | forward x =>
      show MachineValue.shift k (.constructor 0 [encodeValue x]) = _
      rw [shift_constructor]
      simp only [List.map_cons, List.map_nil, Recursion.ErasureTree.ShiftFixed.fixed]
      rfl
    | inverse y =>
      show MachineValue.shift k (.constructor 1 [encodeValue y]) = _
      rw [shift_constructor]
      simp only [List.map_cons, List.map_nil, Recursion.ErasureTree.ShiftFixed.fixed]
      rfl⟩

/-- **The tree output of a root output with a list**, from the raw root output's parts and the
list's encoding. -/
theorem treeOutput_decode {r : Recursion.ErasureTree.RawOutput} {o : RootOutput}
    (ho : decodeValue (encodeValue r) = some o) (L : List Bytes) :
    decodeValue (α := TreeOutput) (.constructor 0 [encodeValue r.statement, encodeValue r.proof,
      encodeValue L, encodeValue r.daRoot]) = some ⟨o.statement, o.proof, L, o.daRoot⟩ := by
  have he : encodeValue r = .constructor 0 [encodeValue r.statement, encodeValue r.proof,
      encodeValue r.daRoot] := rfl
  rw [he] at ho
  unfold decodeValue instMachineDecodingRootOutput at ho
  dsimp only at ho
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ho
  obtain ⟨s, hs, π, hπ, d, hd, rfl⟩ := ho
  unfold decodeValue instMachineDecodingTreeOutput
  dsimp only
  simp only [hs, hπ, hd, decodeValue_encodeValue, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]

/-- **The finish continues to a part of the records of the tree's distinct nodes**: at the
preparation's and the reader's programs, a call at `callPrice` steps, where the adversary's raw
output `r` parses as the root output `o`, the record's forward calls are answered by
Keccak-f[1600], and the extractor's run on the salt's seed, the depth and the prepared output of
the tree output of `o` with the list read off the record outputs a list `distinct` of at most
`nodes` nodes, the finish on the output, the salt's input and the record continues, its calls
answered by Keccak-f[1600], to the field `part` of a value read as the records of the tree output
and `distinct`, within the preparation's price, `callPrice` steps for each of its calls, the
reader's price, the extractor's budget, the writer's at `nodes` and `60`. -/
theorem finish_records {T : TreeExtractor} (A : MachineProgram)
    {depth nodes part callPrice D size : ℕ} {salt : Salt} {r : Recursion.ErasureTree.RawOutput}
    {o : RootOutput} {record : PermutationTranscript} {distinct : List TreeNode}
    (ho : decodeValue (encodeValue r) = some o)
    (hs : Recursion.ErasureTree.normStatement r.statement = o.statement)
    (hp : Recursion.ErasureTree.normProof r.proof = o.proof)
    (hcalls : ∀ c ∈ forwardCalls record, c.2 = keccakF1600 c.1)
    (hD : record.length + 2 ≤ 2 ^ D) (h126 : record.length < 2 ^ 126)
    (hext : (T.program.outputWithinBudget (T.budget depth nodes D size)
      (treeExtractorInput (seedOfSalt G.program salt) depth
        (preparedOutput (seedOfSalt G.program salt)
          ⟨o.statement, o.proof, recordList (seedOfSalt G.program salt) record, o.daRoot⟩
          (Recursion.ErasureTree.keyedIndexOf (ivInput G.program) (seedOfSalt G.program salt)
            (recordList (seedOfSalt G.program salt) record))))).bind decodeTree = some distinct)
    (hlen : distinct.length ≤ nodes) :
    ∃ fs, decodeValue (α := Records) (.constructor 0 fs) = some (treeRecords
        ⟨o.statement, o.proof, recordList (seedOfSalt G.program salt) record, o.daRoot⟩ distinct) ∧
      ∀ v, fs[part]? = some v → ∃ c,
        BodyContinues (oracleReductionProgram A Prepare.preparationProgram Record.readerProgram
          T.program depth part) callPrice keccakF 2
          [encodeValue r, encodeValue (saltInput G salt), encodeValue record] v c ∧
        c ≤ Prepare.preparationPrice r + callPrice * Prepare.preparationCalls r +
          Record.readCallPrice D * record.length + Record.readFixedPrice D +
          T.budget depth nodes D size + writerBudget nodes + 60 := by
  set σ := seedOfSalt G.program salt
  set E := Prepare.preparationProgram
  set Q := Record.readerProgram
  set B := oracleReductionProgram A E Q T.program depth part
  set L := recordList σ record
  set idx := Recursion.ErasureTree.keyedIndexOf (ivInput G.program) σ L
  set tout : TreeOutput := ⟨o.statement, o.proof, L, o.daRoot⟩
  set po := preparedOutput σ tout idx
  -- the reader
  obtain ⟨cR, hrR, hcR⟩ := Record.reader_runs_own G.program σ o record hcalls hD h126
  have hrR' : RunsBody B (oracleReaderIndex E) [encodeValue (preparedRoot σ o), encodeValue record]
      (encodeValue (po, L)) cR := by
    have := runsBody_shift (oracle_holdsReader A E Q T.program depth part) hrR
    simp only [List.map_cons, List.map_nil, Recursion.ErasureTree.ShiftFixed.fixed,
      Nat.zero_add] at this
    exact this
  -- the extractor
  obtain ⟨vT, hvT, hdT⟩ := Option.bind_eq_some_iff.mp hext
  obtain ⟨cT, hrT, hcT⟩ := runsBody_of_outputWithinBudget hvT
  have hdT' : decodeValue (α := List TreeNode) vT = some distinct := hdT
  have hin : MachineValue.shift (oracleExtractorIndex E Q) (treeExtractorInput σ depth po) =
      treeExtractorInput σ depth po := by
    rw [treeExtractorInput, shift_constructor]
    simp only [List.map_cons, List.map_nil, Recursion.ErasureTree.ShiftFixed.fixed]
  have hvTt : MachineValue.shift (oracleExtractorIndex E Q) vT = vT := DecodeFixed.fixed _ hdT'
  have hrT' : RunsBody B (oracleExtractorIndex E Q) [treeExtractorInput σ depth po] vT cT := by
    have := runsBody_shift (oracle_holdsExtractor A E Q T.program depth part) hrT
    rwa [List.map_cons, List.map_nil, hin, hvTt, Nat.zero_add] at this
  -- the writer
  have hA := treeOutput_decode ho L
  obtain ⟨rw', cW, hrW, hcW, hdW⟩ :=
    writer_runs (oracle_holdsWriter A E Q T.program depth part) hA hdT'
  rw [Nat.zero_add] at hrW
  have hcW' : cW ≤ writerBudget nodes := by
    unfold writerBudget
    nlinarith
  obtain ⟨vc, vp, vb, vm, rfl, -⟩ := records_decode_inv hdW
  refine ⟨[vc, vp, vb, vm], hdW, fun v hv ↦ ?_⟩
  -- the rest of the finish, on the prepared root
  obtain ⟨cr, hrest, hcr⟩ : ∃ cr, RunsBody B 3 [encodeValue r, encodeValue (saltInput G salt),
      encodeValue record, encodeValue (preparedRoot σ o)] (.constructor 0 [v]) cr ∧
      cr ≤ cR + cT + cW + 40 :=
    ⟨_, RunsBody.intro (oracle_rest A E Q T.program depth part)
      (Runs.letIn (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
          RunsList.nil)) hrR')
        (Runs.letIn (Runs.call (RunsList.cons (Runs.ctor (RunsList.cons
              (Runs.field (Runs.var rfl) rfl) (RunsList.cons (Runs.val _)
                (RunsList.cons (Runs.field (Runs.var rfl) rfl) RunsList.nil)))) RunsList.nil) hrT')
          (Runs.ctor (RunsList.cons (Runs.field (Runs.call (RunsList.cons (Runs.ctor
            (RunsList.cons (Runs.field (Runs.var rfl) rfl) (RunsList.cons (Runs.field (Runs.var rfl)
              rfl) (RunsList.cons (Runs.field (Runs.var rfl) rfl) (RunsList.cons (Runs.field
                (Runs.var rfl) rfl) RunsList.nil))))) (RunsList.cons (Runs.var rfl) RunsList.nil))
              hrW) hv) RunsList.nil)))), by simp; omega⟩
  have hk : BodyContinues B callPrice keccakF 3 ([encodeValue r, encodeValue (saltInput G salt),
      encodeValue record] ++ [encodeValue (Prepare.preparedWith keccakF1600 σ r)]) v cr := by
    rw [Prepare.preparedWith_keccakF σ r o hs hp]
    exact ⟨_, _, hrest, .done _ _⟩
  have hfix : MachineValue.shift oraclePreparationIndex (encodeValue r) = encodeValue r :=
    DecodeFixed.fixed _ ho
  obtain ⟨cP, ⟨vP, pP, hvP, hcP⟩, hcP'⟩ := Prepare.start_continues
    (oracle_holdsPreparation A E Q T.program depth part) callPrice keccakF σ r hfix hk
  obtain ⟨m, hm⟩ := hvP
  have hf := RunsBody.intro (oracle_finish A E Q T.program depth part)
      (vs := [encodeValue r, encodeValue (saltInput G salt), encodeValue record])
      (Runs.call (RunsList.cons (Runs.closure (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)))) (RunsList.cons
          (Runs.field (Runs.var rfl) rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)))
            ⟨m, hm⟩)
  have h3 : ([encodeValue r, encodeValue (saltInput G salt), encodeValue record] :
      List MachineValue).length = 3 := rfl
  refine ⟨cP + 11, ⟨vP, pP + 11, hf.cost_eq ?_, hcP.shift 11⟩, ?_⟩
  · simp only [List.length_cons, List.length_nil]
    omega
  have hcT' : cT ≤ T.budget depth nodes D size := hcT
  rw [h3] at hcP'
  omega

end
end Recursion.Salted

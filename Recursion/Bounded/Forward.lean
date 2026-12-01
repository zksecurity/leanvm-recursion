/-
  Recursion.Bounded.Forward

  The oracle reduction: where its parts are placed, and its finish on the extracted nodes.
-/

module

public import Recursion.Salted.Reduction
public import Recursion.Salted.BitLength
public import Recursion.Salted.ProofInputs
public import Recursion.Bounded.Evaluations
public import Recursion.Prepare.Correct

/-!
# The oracle reduction

`oracleReductionProgram A E T nodes bound part` runs the adversary `A`, passing its calls for the
permutation on, then the preparation `E` on its output, whose calls for the permutation are the
reduction's own, with a continuation that runs the tree extractor `T` for `nodes` nodes on the
prepared output, the records writer and the records checker at the bound, and outputs the field
`part` of the records.

* `oracle_entry`, `oracle_resume`, `oracle_finish`, `oracle_rest`, `oracle_holdsWriter`,
  `oracle_holdsChecker`, `oracle_holdsPreparation`, `oracle_holdsExtractor`,
  `oracle_holdsAdversary`: where its parts are placed.
* `records_decode_inv`: a value read as records is a constructor of their four parts.
* **`finish_records`**: at the preparation's program, a call at `c` steps, where the adversary's
  raw output parses as `o`, the extractor's run on the salt's seed, `nodes` and the prepared
  output outputs a list of at most `nodes` nodes and their records weigh at most the bound, the
  finish on the output and the salt's input continues, its calls answered by Keccak-f[1600], to the
  field `part` of a value read as those records, within the preparation's price, `c` steps for
  each of its calls, the extractor's budget at the output's size, the writer's, the checker's and
  `31`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics

@[expose] public section

attribute [local irreducible] instFintypeDigest

/-! ## The layout -/

section Layout

variable (A E T : MachineProgram) (nodes bound part : ℕ)

/-- The records checker's index in the oracle reduction. -/
abbrev oracleCheckerIndex : ℕ := 4 + recordsWriter.toList.length

/-- The preparation's index in the oracle reduction. -/
abbrev oraclePreparationIndex : ℕ := oracleCheckerIndex + recordsChecker.toList.length

/-- The extractor's index in the oracle reduction, for the preparation `E`. -/
abbrev oracleExtractorIndex : ℕ := oraclePreparationIndex + E.toList.length

/-- The adversary's index in the oracle reduction, for the preparation `E` and the extractor
`T`. -/
abbrev oracleAdversaryIndex : ℕ := oracleExtractorIndex E + T.toList.length

theorem oracle_size_prefix :
    Array.size (#[forwardEntry 2 1 (oracleAdversaryIndex E T), forwardResume 2 1,
      reductionFinish oraclePreparationIndex 3,
      reductionRest nodes bound part 4 oracleCheckerIndex (oracleExtractorIndex E)] :
        MachineProgram) = 4 :=
  rfl

theorem oracle_entry :
    (oracleReductionProgram A E T nodes bound part)[0]? =
      some (forwardEntry 2 1 (oracleAdversaryIndex E T)) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp),
    Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp),
    Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_resume :
    (oracleReductionProgram A E T nodes bound part)[1]? = some (forwardResume 2 1) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_finish :
    (oracleReductionProgram A E T nodes bound part)[2]? =
      some (reductionFinish oraclePreparationIndex 3) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_rest :
    (oracleReductionProgram A E T nodes bound part)[3]? =
      some (reductionRest nodes bound part 4 oracleCheckerIndex (oracleExtractorIndex E)) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_holdsWriter :
    HoldsShifted 4 recordsWriter (oracleReductionProgram A E T nodes bound part) := by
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

theorem oracle_holdsChecker :
    HoldsShifted oracleCheckerIndex recordsChecker
      (oracleReductionProgram A E T nodes bound part) := by
  intro f b hb
  simp only [oracleCheckerIndex, Array.length_toList]
  have hf : f < Array.size recordsChecker := (Array.getElem?_eq_some_iff.mp hb).1
  unfold oracleReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by simp)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (4 + Array.size recordsWriter) - (3 + 1 + Array.size recordsWriter) = f by omega, hb]
  rfl

theorem oracle_holdsPreparation :
    HoldsShifted oraclePreparationIndex E (oracleReductionProgram A E T nodes bound part) := by
  intro f b hb
  simp only [oraclePreparationIndex, oracleCheckerIndex, Array.length_toList]
  have hf : f < Array.size E := (Array.getElem?_eq_some_iff.mp hb).1
  unfold oracleReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_right (by simp; omega)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (4 + Array.size recordsWriter + Array.size recordsChecker) -
      (3 + 1 + Array.size recordsWriter + Array.size recordsChecker) = f by omega, hb]
  rfl

theorem oracle_holdsExtractor :
    HoldsShifted (oracleExtractorIndex E) T (oracleReductionProgram A E T nodes bound part) := by
  intro f b hb
  simp only [oracleExtractorIndex, oraclePreparationIndex, oracleCheckerIndex, Array.length_toList]
  have hf : f < Array.size T := (Array.getElem?_eq_some_iff.mp hb).1
  unfold oracleReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by simp; omega)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (4 + Array.size recordsWriter + Array.size recordsChecker + Array.size E) -
      (3 + 1 + Array.size recordsWriter + Array.size recordsChecker + Array.size E) = f by omega,
    hb]
  rfl

theorem oracle_holdsAdversary :
    HoldsShifted (oracleAdversaryIndex E T) A (oracleReductionProgram A E T nodes bound part) := by
  intro f b hb
  simp only [oracleAdversaryIndex, oracleExtractorIndex, oraclePreparationIndex, oracleCheckerIndex,
    Array.length_toList]
  unfold oracleReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_right (by simp; omega)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (4 + Array.size recordsWriter + Array.size recordsChecker + Array.size E +
      Array.size T) - (3 + 1 + Array.size recordsWriter + Array.size recordsChecker +
        Array.size E + Array.size T) = f by omega, hb]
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

/-- **The finish continues to a part of the records of the extracted nodes**: at the
preparation's program, a call at `callPrice` steps, where the adversary's raw output `r` parses as
`o`, the extractor's run on the salt's seed, `nodes` and the prepared output of `o` outputs a list
`distinct` of at most `nodes` nodes and their records weigh at most the bound, the finish on the
output and the salt's input continues, its calls answered by Keccak-f[1600], to the field `part` of
a value read as those records, within the preparation's price on the output, `callPrice` steps for
each of its calls, the extractor's budget at the output's size, the writer's at `nodes`, the
checker's at the bound and `31`. -/
theorem finish_records {T : TreeExtractor} (A : MachineProgram)
    {nodes bound part callPrice : ℕ} {salt : Salt} {r : Recursion.ErasureTree.RawOutput}
    {o : TreeOutput} {distinct : List TreeNode} (ho : decodeValue (encodeValue r) = some o)
    (hs : Recursion.ErasureTree.normStatement r.statement = o.statement)
    (hc : r.nodeCount = o.nodeCount)
    (hp : Recursion.ErasureTree.normProof r.proof = o.proof)
    (hl : Recursion.ErasureTree.normList r.list = o.list)
    (hext : (T.program.outputWithinBudget (T.budget nodes (encodeValue r).size)
      (treeExtractorInput (seedOfSalt G.program salt) nodes
        (preparedOutput (seedOfSalt G.program salt) o))).bind
          (decodeValue (α := List TreeNode × List Bytes)) =
        some (distinct, treeProofInputs (seedOfSalt G.program salt) distinct))
    (hlen : distinct.length ≤ nodes)
    (hw : (treeRecords (seedOfSalt G.program salt) o distinct).weight ≤ bound) :
    ∃ fs, decodeValue (α := Records) (.constructor 0 fs) =
        some (treeRecords (seedOfSalt G.program salt) o distinct) ∧
      ∀ v, fs[part]? = some v → ∃ c,
        BodyContinues (oracleReductionProgram A Prepare.preparationProgram T.program nodes bound
          part) callPrice keccakF 2 [encodeValue r, encodeValue (saltInput G salt)] v c ∧
        c ≤ Prepare.preparationPrice r + callPrice * Prepare.preparationCalls r +
          T.budget nodes (encodeValue r).size + writerBudget nodes + checkerBudget bound +
          31 := by
  set σ := seedOfSalt G.program salt
  set E := Prepare.preparationProgram
  set B := oracleReductionProgram A E T.program nodes bound part
  set t := oracleExtractorIndex E
  set vA := encodeValue r
  have hprep := Prepare.preparedWith_keccakF σ r o hs hc hp hl
  obtain ⟨vT, hvT, hdT⟩ := Option.bind_eq_some_iff.mp hext
  obtain ⟨cT, hrT, hcT⟩ := runsBody_of_outputWithinBudget hvT
  have hdT' : decodeValue (α := List TreeNode × List Bytes) vT =
      some (distinct, treeProofInputs σ distinct) := hdT
  have hin : MachineValue.shift t (treeExtractorInput σ nodes (preparedOutput σ o)) =
      treeExtractorInput σ nodes (preparedOutput σ o) := by
    rw [treeExtractorInput, shift_constructor]
    simp only [List.map_cons, List.map_nil, DecodeFixed.fixed t (decodeValue_encodeValue σ),
      DecodeFixed.fixed t (decodeValue_encodeValue nodes), Recursion.ErasureTree.ShiftFixed.fixed]
  have hvTt : MachineValue.shift t vT = vT := DecodeFixed.fixed t hdT'
  have hrT' : RunsBody B t [treeExtractorInput σ nodes (preparedOutput σ o)] vT cT := by
    have := runsBody_shift (oracle_holdsExtractor A E T.program nodes bound part) hrT
    rwa [List.map_cons, List.map_nil, hin, hvTt, Nat.zero_add] at this
  obtain ⟨rw', cW, hrW, hcW, hdW⟩ :=
    writer_runs (oracle_holdsWriter A E T.program nodes bound part) ho hdT'
  rw [Nat.zero_add] at hrW
  obtain ⟨cC, hrC, hcC⟩ := checker_runs (oracle_holdsChecker A E T.program nodes bound part) rw'
    (treeRecords σ o distinct) hdW bound hw
  have hplen := length_treeProofInputs_le σ distinct
  have hcW' : cW ≤ writerBudget nodes := by
    unfold writerBudget
    nlinarith
  have hcT' : cT ≤ T.budget nodes vA.size := hcT
  have hfix : MachineValue.shift oraclePreparationIndex (encodeValue r) = encodeValue r :=
    DecodeFixed.fixed _ ho
  obtain ⟨vc, vp, vb, vm, rfl, -⟩ := records_decode_inv hdW
  refine ⟨[vc, vp, vb, vm], hdW, fun v hv ↦ ?_⟩
  -- the rest of the finish, on the prepared output
  have hrest : RunsBody B 3 [vA, encodeValue (saltInput G salt), encodeValue (preparedOutput σ o)]
      (.constructor 0 [v]) (cT + cW + cC + 20) :=
    (RunsBody.intro (oracle_rest A E T.program nodes bound part)
      (Runs.letIn (Runs.call (RunsList.cons (Runs.ctor (RunsList.cons
            (Runs.field (Runs.var rfl) rfl) (RunsList.cons (Runs.val _)
              (RunsList.cons (Runs.var rfl) RunsList.nil)))) RunsList.nil) hrT')
          (Runs.letIn (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
              RunsList.nil)) hrW)
            (Runs.ctor (RunsList.cons (Runs.field (Runs.call (RunsList.cons (Runs.var rfl)
              (RunsList.cons (Runs.val _) RunsList.nil)) hrC) hv) RunsList.nil))))).cost_eq
      (by simp; omega)
  have hk : BodyContinues B callPrice keccakF 3 ([vA, encodeValue (saltInput G salt)] ++
      [encodeValue (Prepare.preparedWith keccakF1600 σ r)]) v (cT + cW + cC + 20) := by
    rw [hprep]
    exact ⟨_, _, hrest, .done _ _⟩
  obtain ⟨cP, ⟨vP, pP, hvP, hcP⟩, hcP'⟩ := Prepare.start_continues
    (oracle_holdsPreparation A E T.program nodes bound part) callPrice keccakF σ r hfix hk
  refine ⟨cP + 9, ⟨vP, pP + 9, ?_, hcP.shift 9⟩, ?_⟩
  · obtain ⟨m, hm⟩ := hvP
    exact (RunsBody.intro (oracle_finish A E T.program nodes bound part)
      (Runs.call (RunsList.cons (Runs.closure (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.var rfl) RunsList.nil))) (RunsList.cons (Runs.field (Runs.var rfl) rfl)
          (RunsList.cons (Runs.var rfl) RunsList.nil))) ⟨m, hm⟩)).cost_eq (by simp; omega)
  · simp only [List.length_cons, List.length_nil] at hcP'
    omega

end
end Recursion.Salted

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

/-!
# The oracle reduction

`oracleReductionProgram A E T depth bound` runs the adversary `A`, passing its calls for the
permutation on, then the preparation `E` on its output, whose calls for the permutation are the
reduction's own, with a continuation that runs the tree extractor `T` at the depth on the prepared
output, the records writer and the records checker at the bound.

* `oracle_entry`, `oracle_resume`, `oracle_finish`, `oracle_rest`, `oracle_holdsWriter`,
  `oracle_holdsChecker`, `oracle_holdsPreparation`, `oracle_holdsExtractor`,
  `oracle_holdsAdversary`: where its parts are placed.
* **`finish_records`**: at the preparation's program, where the adversary's output parses as `o`,
  its tree at the depth has at most `nodes` distinct nodes and the records of its distinct nodes
  weigh at most the bound, the finish on the output and the salt's input continues, its calls
  answered by Keccak-f[1600], to those records within the preparation's price, the extractor's
  budget at the output's size, the writer's, the checker's and `40`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics

@[expose] public section

attribute [local irreducible] instFintypeDigest

/-! ## The layout -/

section Layout

variable (A E T : MachineProgram) (depth bound : ℕ)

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
      reductionRest depth bound 4 oracleCheckerIndex (oracleExtractorIndex E)] : MachineProgram) = 4 :=
  rfl

theorem oracle_entry :
    (oracleReductionProgram A E T depth bound)[0]? =
      some (forwardEntry 2 1 (oracleAdversaryIndex E T)) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp),
    Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp),
    Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_resume : (oracleReductionProgram A E T depth bound)[1]? = some (forwardResume 2 1) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_finish :
    (oracleReductionProgram A E T depth bound)[2]? =
      some (reductionFinish oraclePreparationIndex 3) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_rest :
    (oracleReductionProgram A E T depth bound)[3]? =
      some (reductionRest depth bound 4 oracleCheckerIndex (oracleExtractorIndex E)) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_holdsWriter :
    HoldsShifted 4 recordsWriter (oracleReductionProgram A E T depth bound) := by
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
    HoldsShifted oracleCheckerIndex recordsChecker (oracleReductionProgram A E T depth bound) := by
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
    HoldsShifted oraclePreparationIndex E (oracleReductionProgram A E T depth bound) := by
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
    HoldsShifted (oracleExtractorIndex E) T (oracleReductionProgram A E T depth bound) := by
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
    HoldsShifted (oracleAdversaryIndex E T) A (oracleReductionProgram A E T depth bound) := by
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

/-- **The finish continues to the records of the tree's distinct nodes**: at the preparation's
program, where the adversary's output parses as `o`, the tree of `o` under the salt's seed at the
depth has at most `nodes` distinct nodes and the records of its distinct nodes weigh at most the
bound, the finish on the output and the salt's input continues, its calls answered by
Keccak-f[1600], to those records, within the preparation's price on the output, the extractor's
budget at the output's size, the writer's at `nodes`, the checker's at the bound and `40`. -/
theorem finish_records {T : TreeExtractor} (hT : T.Extracts G) (A : MachineProgram)
    {depth nodes bound : ℕ} {salt : Salt} {vA : MachineValue} {o : TreeOutput}
    (ho : decodeValue vA = some o)
    (hn : AtMostDistinctNodes nodes (saltedTree G (seedOfSalt G.program salt) depth o))
    (hw : ∀ distinct, DistinctNodes (saltedTree G (seedOfSalt G.program salt) depth o) distinct →
      (treeRecords o distinct).weight ≤ bound) :
    ∃ r : Recursion.ErasureTree.RawOutput, vA = encodeValue r ∧
      Recursion.ErasureTree.normStatement r.statement = o.statement ∧
      Recursion.ErasureTree.normList r.list = o.list ∧
    ∃ distinct w c, DistinctNodes (saltedTree G (seedOfSalt G.program salt) depth o) distinct ∧
      BodyContinues (oracleReductionProgram A Prepare.preparationProgram T.program depth bound)
        keccakF 2 [vA, encodeValue (saltInput G salt)] w c ∧
      decodeValue (α := Records) w = some (treeRecords o distinct) ∧
      c ≤ Prepare.preparationPrice r + T.budget depth nodes vA.size +
        writerBudget nodes + checkerBudget bound + 40 := by
  set σ := seedOfSalt G.program salt
  set E := Prepare.preparationProgram
  set B := oracleReductionProgram A E T.program depth bound
  set t := oracleExtractorIndex E
  obtain ⟨r, rfl, hs, hp, hl⟩ := Recursion.ErasureTree.raw_of_decode _ o ho
  refine ⟨r, rfl, hs, hl, ?_⟩
  set vA := encodeValue r
  have hprep := Prepare.preparedWith_keccakF σ r o hs hp hl
  obtain ⟨distinct, hext, hdist⟩ := hT σ depth nodes vA o ho hn
  obtain ⟨vT, hvT, hdT⟩ := Option.bind_eq_some_iff.mp hext
  obtain ⟨cT, hrT, hcT⟩ := runsBody_of_outputWithinBudget hvT
  have hdT' : decodeValue (α := List TreeNode) vT = some distinct := hdT
  have hin : MachineValue.shift t (treeExtractorInput σ depth (preparedOutput σ o)) =
      treeExtractorInput σ depth (preparedOutput σ o) := by
    rw [treeExtractorInput, shift_constructor]
    simp only [List.map_cons, List.map_nil, DecodeFixed.fixed t (decodeValue_encodeValue σ),
      DecodeFixed.fixed t (decodeValue_encodeValue depth), Recursion.ErasureTree.ShiftFixed.fixed]
  have hvTt : MachineValue.shift t vT = vT := DecodeFixed.fixed t hdT'
  have hrT' : RunsBody B t [treeExtractorInput σ depth (preparedOutput σ o)] vT cT := by
    have := runsBody_shift (oracle_holdsExtractor A E T.program depth bound) hrT
    rwa [List.map_cons, List.map_nil, hin, hvTt, Nat.zero_add] at this
  obtain ⟨rw', cW, hrW, hcW, hdW⟩ :=
    writer_runs (oracle_holdsWriter A E T.program depth bound) ho hdT'
  rw [Nat.zero_add] at hrW
  obtain ⟨cC, hrC, hcC⟩ := checker_runs (oracle_holdsChecker A E T.program depth bound) rw'
    (treeRecords o distinct) hdW bound (hw distinct hdist)
  have hlen : distinct.length ≤ nodes := by
    obtain ⟨l, hl, hln⟩ := hn
    rw [length_eq_of_distinctNodes hdist hl]
    exact hln
  have hcW' : cW ≤ writerBudget nodes := by
    unfold writerBudget
    nlinarith
  -- the rest of the finish, on the prepared output
  have hrest : RunsBody B 3 [vA, encodeValue (saltInput G salt), encodeValue (preparedOutput σ o)]
      (.constructor 0 [rw']) (cT + cW + cC + 19) :=
    (RunsBody.intro (oracle_rest A E T.program depth bound)
      (Runs.letIn (Runs.call (RunsList.cons (Runs.ctor (RunsList.cons
            (Runs.field (Runs.var rfl) rfl) (RunsList.cons (Runs.val _)
              (RunsList.cons (Runs.var rfl) RunsList.nil)))) RunsList.nil) hrT')
          (Runs.letIn (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
              RunsList.nil)) hrW)
            (Runs.ctor (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
              (Runs.val _) RunsList.nil)) hrC) RunsList.nil))))).cost_eq (by simp; omega)
  have hk : BodyContinues B keccakF 3 ([vA, encodeValue (saltInput G salt)] ++
      [encodeValue (Prepare.preparedWith keccakF1600 σ r)]) rw' (cT + cW + cC + 19) := by
    rw [hprep]
    exact ⟨_, _, hrest, .done _ _⟩
  have hfix : MachineValue.shift oraclePreparationIndex (encodeValue r) = encodeValue r :=
    DecodeFixed.fixed _ ho
  obtain ⟨cP, ⟨vP, pP, hvP, hcP⟩, hcP'⟩ := Prepare.start_continues
    (oracle_holdsPreparation A E T.program depth bound) keccakF σ r hfix hk
  refine ⟨distinct, rw', cP + 9, hdist, ⟨vP, pP + 9, ?_, ?_⟩, hdW, ?_⟩
  · obtain ⟨m, hm⟩ := hvP
    exact (RunsBody.intro (oracle_finish A E T.program depth bound)
      (Runs.call (RunsList.cons (Runs.closure (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.var rfl) RunsList.nil))) (RunsList.cons (Runs.field (Runs.var rfl) rfl)
          (RunsList.cons (Runs.var rfl) RunsList.nil))) ⟨m, hm⟩)).cost_eq (by simp; omega)
  · exact hcP.shift 9
  · have hcT' : cT ≤ T.budget depth nodes vA.size := hcT
    simp only [List.length_cons, List.length_nil] at hcP'
    omega

end
end Recursion.Salted

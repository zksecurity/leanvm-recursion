/-
  Recursion.Bounded.Forward

  The oracle reduction: where its parts are placed, and its finish on an output whose tree has few
  distinct nodes.
-/

module

public import Recursion.Salted.Reduction
public import Recursion.Salted.BitLength
public import Recursion.Bounded.Evaluations

/-!
# The oracle reduction

`oracleReductionProgram A T depth bound` runs the adversary `A`, passing its calls for the
permutation on, then the tree extractor `T` at the depth, the records writer and the records
checker at the bound.

* `oracle_entry`, `oracle_resume`, `oracle_finish`, `oracle_holdsWriter`, `oracle_holdsChecker`,
  `oracle_holdsExtractor`, `oracle_holdsAdversary`: where its parts are placed.
* **`finish_records`**: where the adversary's output parses as `o`, its tree at the depth has at
  most `nodes` distinct nodes and the records of its distinct nodes weigh at most the bound, the
  finish outputs those records within the extractor's budget at the output's size, the writer's,
  the checker's and `20`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics

@[expose] public section

attribute [local irreducible] instFintypeDigest

/-! ## The layout -/

section Layout

variable (A T : MachineProgram) (depth bound : ℕ)

/-- The records checker's index in the oracle reduction. -/
abbrev oracleCheckerIndex : ℕ := 3 + recordsWriter.toList.length

/-- The extractor's index in the oracle reduction. -/
abbrev oracleExtractorIndex : ℕ := oracleCheckerIndex + recordsChecker.toList.length

/-- The adversary's index in the oracle reduction, for the extractor `T`. -/
abbrev oracleAdversaryIndex : ℕ := oracleExtractorIndex + T.toList.length

theorem oracle_entry :
    (oracleReductionProgram A T depth bound)[0]? = some (forwardEntry 2 1 (oracleAdversaryIndex T)) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp),
    Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_resume :
    (oracleReductionProgram A T depth bound)[1]? = some (forwardResume 2 1) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_finish :
    (oracleReductionProgram A T depth bound)[2]? = some (reductionFinish depth bound 3
      oracleCheckerIndex oracleExtractorIndex) := by
  unfold oracleReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp)]
  rfl

theorem oracle_holdsWriter : HoldsShifted 3 recordsWriter (oracleReductionProgram A T depth bound) := by
  intro f b hb
  have hf : f < Array.size recordsWriter := (Array.getElem?_eq_some_iff.mp hb).1
  unfold oracleReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by simp)]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Array.getElem?_map]
  rw [show f + 3 - 3 = f by omega, hb]
  rfl

theorem oracle_holdsChecker :
    HoldsShifted oracleCheckerIndex recordsChecker (oracleReductionProgram A T depth bound) := by
  intro f b hb
  simp only [oracleCheckerIndex, Array.length_toList]
  have hf : f < Array.size recordsChecker := (Array.getElem?_eq_some_iff.mp hb).1
  unfold oracleReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_right (by simp)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (3 + Array.size recordsWriter) - (2 + 1 + Array.size recordsWriter) = f by omega, hb]
  rfl

theorem oracle_holdsExtractor :
    HoldsShifted oracleExtractorIndex T (oracleReductionProgram A T depth bound) := by
  intro f b hb
  simp only [oracleExtractorIndex, oracleCheckerIndex, Array.length_toList]
  have hf : f < Array.size T := (Array.getElem?_eq_some_iff.mp hb).1
  unfold oracleReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by simp; omega)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (3 + Array.size recordsWriter + Array.size recordsChecker) -
      (2 + 1 + Array.size recordsWriter + Array.size recordsChecker) = f by omega, hb]
  rfl

theorem oracle_holdsAdversary :
    HoldsShifted (oracleAdversaryIndex T) A (oracleReductionProgram A T depth bound) := by
  intro f b hb
  simp only [oracleAdversaryIndex, oracleExtractorIndex, oracleCheckerIndex, Array.length_toList]
  unfold oracleReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_right (by simp; omega)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (3 + Array.size recordsWriter + Array.size recordsChecker + Array.size T) -
      (2 + 1 + Array.size recordsWriter + Array.size recordsChecker + Array.size T) = f by omega,
    hb]
  rfl

end Layout

/-! ## The finish -/

variable {G : SaltedGuest}

/-- **The finish writes the records of the tree's distinct nodes**: where the adversary's output
parses as `o`, the tree of `o` under the salt's seed at the depth has at most `nodes` distinct nodes
and the records of its distinct nodes weigh at most the bound, the finish on the output and the
salt's input outputs those records within the extractor's budget at the output's size, the
writer's at `nodes`, the checker's at the bound and `20`. -/
theorem finish_records {T : TreeExtractor} (hT : T.Extracts G) (A : MachineProgram)
    {depth nodes bound : ℕ} {salt : Salt} {vA : MachineValue} {o : TreeOutput}
    (ho : decodeValue vA = some o)
    (hn : AtMostDistinctNodes nodes (saltedTree G (seedOfSalt G.program salt) depth o))
    (hw : ∀ distinct, DistinctNodes (saltedTree G (seedOfSalt G.program salt) depth o) distinct →
      (treeRecords o distinct).weight ≤ bound) :
    ∃ distinct r c, DistinctNodes (saltedTree G (seedOfSalt G.program salt) depth o) distinct ∧
      RunsBody (oracleReductionProgram A T.program depth bound) 2
        [vA, encodeValue (saltInput G salt)] r c ∧
      decodeValue (α := Records) r = some (treeRecords o distinct) ∧
      c ≤ T.budget depth nodes vA.size + writerBudget nodes + checkerBudget bound + 20 := by
  set σ := seedOfSalt G.program salt
  set B := oracleReductionProgram A T.program depth bound
  set t := oracleExtractorIndex
  obtain ⟨distinct, hext, hdist⟩ := hT σ depth nodes vA o ho hn
  obtain ⟨vT, hvT, hdT⟩ := Option.bind_eq_some_iff.mp hext
  obtain ⟨cT, hrT, hcT⟩ := runsBody_of_outputWithinBudget hvT
  have hdT' : decodeValue (α := List TreeNode) vT = some distinct := hdT
  have hin : MachineValue.shift t (treeExtractorInput σ depth vA) =
      treeExtractorInput σ depth vA := by
    rw [treeExtractorInput, shift_constructor]
    simp only [List.map_cons, List.map_nil, DecodeFixed.fixed t ho,
      DecodeFixed.fixed t (decodeValue_encodeValue σ),
      DecodeFixed.fixed t (decodeValue_encodeValue depth)]
  have hvTt : MachineValue.shift t vT = vT := DecodeFixed.fixed t hdT'
  have hrT' : RunsBody B t [treeExtractorInput σ depth vA] vT cT := by
    have := runsBody_shift (oracle_holdsExtractor A T.program depth bound) hrT
    rwa [List.map_cons, List.map_nil, hin, hvTt, Nat.zero_add] at this
  obtain ⟨r, cW, hrW, hcW, hdW⟩ :=
    writer_runs (oracle_holdsWriter A T.program depth bound) ho hdT'
  rw [Nat.zero_add] at hrW
  obtain ⟨cC, hrC, hcC⟩ := checker_runs (oracle_holdsChecker A T.program depth bound) r
    (treeRecords o distinct) hdW bound (hw distinct hdist)
  have hlen : distinct.length ≤ nodes := by
    obtain ⟨l, hl, hln⟩ := hn
    rw [length_eq_of_distinctNodes hdist hl]
    exact hln
  have hcW' : cW ≤ writerBudget nodes := by
    unfold writerBudget
    nlinarith
  have hfin := RunsBody.intro (vs := [vA, encodeValue (saltInput G salt)])
      (oracle_finish A T.program depth bound)
      (Runs.letIn (Runs.call (RunsList.cons (Runs.ctor (RunsList.cons
            (Runs.field (Runs.var rfl) rfl) (RunsList.cons (Runs.val _)
              (RunsList.cons (Runs.var rfl) RunsList.nil)))) RunsList.nil) hrT')
          (Runs.letIn (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
              RunsList.nil)) hrW)
            (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil))
              hrC)))
  have hcT' : cT ≤ T.budget depth nodes vA.size := hcT
  refine ⟨distinct, r, _, hdist, hfin, hdW, ?_⟩
  simp only [List.length_cons, List.length_nil]
  omega

end
end Recursion.Salted

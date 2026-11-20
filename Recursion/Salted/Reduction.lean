/-
  Recursion.Salted.Reduction

  The reduction program runs the adversary, the tree extractor and the records writer, and writes
  the tree's records within the reduction's budget; the reduction's union bound.
-/

module

public import Recursion.Salted.WriterRun
public import Recursion.Salted.Records
public import Recursion.Cost

/-!
# The reduction

* `length_saltedTree_le`: the salted tree has at most `maxTreeNodes depth` nodes, every decoding
  having at most `16` children (the guest's knowledge soundness).
* `reduction_holdsAdversary`, `reduction_holdsExtractor`, `reduction_holdsWriter`: the reduction
  program holds the adversary's program at `1`, the extractor's after it and the writer's last.
* `reduction_records`: where the adversary's output within its budget parses as a tree output `o`,
  the reduction program's records within the reduction's budget are the records of `o`'s tree. The
  adversary's output, the extractor's input and its output parse, so hold no closure
  (`DecodeFixed`), and their runs in the reduction program are their runs alone
  (`runsBody_shift`). The price is the adversary's, the extractor's (at most the most over the salts
  of its budget), the writer's (at most `writerBudget depth`, the tree having at most
  `maxTreeNodes depth` nodes) and `16` for the entry.
* **`saltedReduction`**: the statement `SaltedReduction`, the union bound over the five games of
  `saltedTreeRecordsWin` at the records the reduction program writes.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics
open scoped ENNReal

@[expose] public section

/- The enumeration of `Digest` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest

/-! ## The tree's size -/

theorem length_extractNodes_decodeAt {G : SaltedGuest} (hG : G.KnowledgeSound) (σ : Digest)
    (L : List Bytes) :
    ∀ level depth (s : NodeStatement) (π : Proof),
      15 * (extractNodes (nodeDecodingAt G σ L) level depth s π).length + 1 ≤ 16 ^ (depth + 1)
  | level, 0, s, π => by simp [extractNodes]
  | level, depth + 1, s, π => by
    have hB : 1 ≤ 16 ^ (depth + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    cases hd : nodeDecodingAt G σ L s π with
    | none =>
      simp only [extractNodes, hd, List.length_cons, List.length_nil]
      omega
    | some dec =>
      simp only [extractNodes, hd, List.length_cons, List.length_flatMap]
      have hk : dec.witness.children.length ≤ 16 := (nodeDecodingAt_explains hG hd).2.2
      have hs := Recursion.mul_sum_le dec.witness.children
        (fun c ↦ (extractNodes (nodeDecodingAt G σ L) (level + 1) depth c.statement
          c.proof).length)
        (c := 16 ^ (depth + 1) - 1) fun c _ ↦ by
          have := length_extractNodes_decodeAt hG σ L (level + 1) depth c.statement c.proof
          omega
      have hm := Nat.mul_le_mul_right (16 ^ (depth + 1) - 1) hk
      omega

/-- **The salted tree has at most `maxTreeNodes depth` nodes.** -/
theorem length_saltedTree_le {G : SaltedGuest} (hG : G.KnowledgeSound) (σ : Digest) (depth : ℕ)
    (o : TreeOutput) : (saltedTree G σ depth o).length ≤ maxTreeNodes depth := by
  have h := length_extractNodes_decodeAt hG σ o.list 0 depth o.statement o.proof
  exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by unfold saltedTree; omega)

/-! ## The reduction program's layout -/

section Layout

variable (A T : MachineProgram) (depth : ℕ)

theorem reduction_entry :
    (reductionProgram A T depth)[0]? = some (reductionEntry depth (1 + A.toList.length)
      (1 + A.toList.length + T.toList.length)) := by
  unfold reductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp),
    Array.getElem?_append_left (by simp)]
  rfl

theorem reduction_holdsAdversary : HoldsShifted 1 A (reductionProgram A T depth) := by
  intro f b hb
  have hf : f < Array.size A := (Array.getElem?_eq_some_iff.mp hb).1
  unfold reductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left
      (by simp; omega),
    Array.getElem?_append_left
      (by simp; omega),
    Array.getElem?_append_right
      (by simp)]
  simp [hb]

theorem reduction_holdsExtractor :
    HoldsShifted (1 + A.toList.length) T (reductionProgram A T depth) := by
  intro f b hb
  have hf : f < Array.size T := (Array.getElem?_eq_some_iff.mp hb).1
  unfold reductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left
      (by simp; omega),
    Array.getElem?_append_right
      (by simp)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (1 + Array.size A) - (0 + 1 + Array.size A) = f by omega, hb]
  rfl

theorem reduction_holdsWriter :
    HoldsShifted (1 + A.toList.length + T.toList.length) recordsWriter
      (reductionProgram A T depth) := by
  intro f b hb
  unfold reductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_right
      (by simp; omega)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (1 + Array.size A + Array.size T) - (0 + 1 + Array.size A + Array.size T) = f by
    omega, hb]
  rfl

end Layout

/-! ## The reduction program's run -/

theorem runsBody_of_outputWithinBudget {P : MachineProgram} {budget : ℕ} {x v : MachineValue}
    (h : P.outputWithinBudget budget x = some v) :
    ∃ c, RunsBody P 0 [x] v c ∧ c ≤ budget := by
  unfold MachineProgram.outputWithinBudget at h
  simp only [bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨v', c, hrun, h⟩ := h
  by_cases hc : c ≤ budget
  · simp only [hc, guard, ite_true, pure, Option.some.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact ⟨c, ⟨_, hrun⟩, hc⟩
  · simp [hc, guard] at h

theorem outputWithinBudget_of_runsBody {P : MachineProgram} {budget c : ℕ} {x v : MachineValue}
    (h : RunsBody P 0 [x] v c) (hc : c ≤ budget) : P.outputWithinBudget budget x = some v := by
  obtain ⟨n, h⟩ := h
  have := evalBody_le (show c + 1 ≤ budget + 1 by omega) ((eval_fuel P).2.2 _ _ _ _ _ h)
  simp [MachineProgram.outputWithinBudget, runMachineProgram, this, hc, guard]

variable {G : SaltedGuest}

theorem saltInput_fixed (salt : Salt) (k : ℕ) :
    MachineValue.shift k (encodeValue (saltInput G salt)) = encodeValue (saltInput G salt) :=
  DecodeFixed.fixed k (decodeValue_encodeValue (saltInput G salt))

/-- **The reduction program writes the tree's records**: where the adversary's output within its
budget parses as `o`, the reduction program's records within the reduction's budget are the records
of `o` and its tree under the salt's seed. -/
theorem reduction_records (hG : G.KnowledgeSound) {T : TreeExtractor} (hT : T.Extracts G)
    {A : MachineProgram} {depth budget : ℕ} {salt : Salt} {vA : MachineValue} {o : TreeOutput}
    (hA : A.outputWithinBudget budget (encodeValue (saltInput G salt)) = some vA)
    (ho : decodeValue vA = some o) :
    (reductionProgram A T.program depth).recordsOutput G (reductionBudget G A T depth budget) salt =
      some (treeRecords o (saltedTree G (seedOfSalt G.program salt) depth o)) := by
  set σ := seedOfSalt G.program salt
  set B := reductionProgram A T.program depth
  set t := 1 + A.toList.length
  obtain ⟨cA, hrA, hcA⟩ := runsBody_of_outputWithinBudget hA
  have hx1 : MachineValue.shift 1 (encodeValue (saltInput G salt)) =
      encodeValue (saltInput G salt) := saltInput_fixed salt 1
  have hvA1 : MachineValue.shift 1 vA = vA := DecodeFixed.fixed 1 ho
  have hrA' : RunsBody B 1 [encodeValue (saltInput G salt)] vA cA := by
    have := runsBody_shift (reduction_holdsAdversary A T.program depth) hrA
    rwa [List.map_cons, List.map_nil, hx1, hvA1, Nat.zero_add] at this
  have hext := hT σ depth vA o ho
  obtain ⟨vT, hvT, hdT⟩ := Option.bind_eq_some_iff.mp hext
  obtain ⟨cT, hrT, hcT⟩ := runsBody_of_outputWithinBudget hvT
  have hdT' : decodeValue (α := List TreeNode) vT = some (saltedTree G σ depth o) := hdT
  have hin : MachineValue.shift t (treeExtractorInput σ depth vA) =
      treeExtractorInput σ depth vA := by
    rw [treeExtractorInput, shift_constructor]
    simp only [List.map_cons, List.map_nil, DecodeFixed.fixed t ho,
      DecodeFixed.fixed t (decodeValue_encodeValue σ),
      DecodeFixed.fixed t (decodeValue_encodeValue depth)]
  have hvTt : MachineValue.shift t vT = vT := DecodeFixed.fixed t hdT'
  have hrT' : RunsBody B t [treeExtractorInput σ depth vA] vT cT := by
    have := runsBody_shift (reduction_holdsExtractor A T.program depth) hrT
    rwa [List.map_cons, List.map_nil, hin, hvTt, Nat.zero_add] at this
  obtain ⟨r, cW, hrW, hcW, hdW⟩ :=
    writer_runs (reduction_holdsWriter A T.program depth) ho hdT'
  rw [Nat.zero_add] at hrW
  have hcT' : cT ≤ extractorBudgetOn G A T depth budget := by
    refine le_trans hcT (le_trans ?_ (Finset.le_sup (f := fun salt : Salt ↦
      ((A.outputWithinBudget budget (encodeValue (saltInput G salt))).map fun output ↦
        T.budget depth output.size).getD 0) (Finset.mem_univ salt)))
    simp [hA]
  have hlen := length_saltedTree_le hG σ depth o
  have hcW' : cW ≤ writerBudget depth := by
    unfold writerBudget
    nlinarith
  have hentry : RunsBody B 0 [encodeValue (saltInput G salt)] r (cA + cT + cW + 16) :=
    (RunsBody.intro (vs := [encodeValue (saltInput G salt)]) (reduction_entry A T.program depth)
      (Runs.letIn (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) hrA')
        (Runs.letIn (Runs.call (RunsList.cons (Runs.ctor (RunsList.cons
            (Runs.field (Runs.var rfl) rfl) (RunsList.cons (Runs.val _)
              (RunsList.cons (Runs.var rfl) RunsList.nil)))) RunsList.nil) hrT')
          (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil))
            hrW)))).cost_eq (by simp only [List.length_cons, List.length_nil]; omega)
  have hout := outputWithinBudget_of_runsBody hentry (budget := reductionBudget G A T depth budget)
    (by unfold reductionBudget; omega)
  rw [MachineProgram.recordsOutput, hout, Option.bind_some, hdW]

/-! ## The reduction -/

/-- **The reduction**: `SaltedReduction`. -/
theorem saltedReduction : SaltedReduction := by
  intro G hG T hT A depth budget
  simp only [uniformProbability]
  set μ := (Cslib.Probability.PMF.uniformOfFintype Salt).toOuterMeasure
  set B := reductionProgram A T.program depth
  set budget' := reductionBudget G A T depth budget
  let S1 := {salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsCollision G salt r.collisions}
  let S2 := {salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsSeedLink G salt r.seedLinks}
  let S3 := {salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsProof G salt r.proofs}
  let S4 := {salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsBatching G salt r.batchings}
  let S5 := {salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsMembership G salt r.matrices}
  have hsub : {salt | ∃ o ∈ A.treeOutput budget (saltInput G salt), SaltedRootAccepted G salt o ∧
      ¬ ClaimsHeldAt G salt depth o ∧ ¬ BreaksAwarenessAt G salt depth o} ⊆
        S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
    rintro salt ⟨o, ho, hacc, hnh, hna⟩
    obtain ⟨vA, hvA, hdo⟩ := Option.bind_eq_some_iff.mp (show A.treeOutput budget
      (saltInput G salt) = some o from ho)
    have hrec := reduction_records hG hT hvA hdo (depth := depth)
    have hwin := saltedTreeRecordsWin G hG salt depth o hacc hnh hna
    rcases hwin with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, hrec, h⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hrec, h⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨_, hrec, h⟩))
    · exact Or.inl (Or.inr ⟨_, hrec, h⟩)
    · exact Or.inr ⟨_, hrec, h⟩
  refine (MeasureTheory.measure_mono hsub).trans ?_
  refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  exact MeasureTheory.measure_union_le _ _

end
end Recursion.Salted

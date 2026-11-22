/-
  Recursion.Bounded.Reduction

  The bounded reduction program: its layout, its records on an output whose tree has few distinct
  nodes, the weight of whatever it outputs, and its bit length.
-/

module

public import Recursion.Salted.Reduction
public import Recursion.Salted.BitLength
public import Recursion.Bounded.Evaluations

/-!
# The bounded reduction

`boundedReductionProgram A T depth bound` runs the adversary `A`, the tree extractor `T` at the
depth, the records writer and the records checker at the bound.

* `bounded_holdsWriter`, `bounded_holdsChecker`, `bounded_holdsExtractor`,
  `bounded_holdsAdversary`: where its parts are placed.
* **`bounded_records`**: where the adversary's output parses as `o`, its tree at the depth has at
  most `nodes` distinct nodes and the records of its distinct nodes weigh at most the bound, the
  program outputs those records within the adversary's budget, the extractor's at the output's
  size, the writer's, the checker's and `32`.
* **`bounded_output_weight`**: whatever records the program outputs weigh at most the bound, so
  checking them takes at most the bound and the seed's evaluations (`bounded_checkEvaluations`).
* **`bits_boundedReductionProgram_le`**: its bit length is at most the adversary's, the bits the
  reduction adds (`boundedReductionBits`) and twice the binary digits of the depth and of the bound.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics

@[expose] public section

attribute [local irreducible] instFintypeDigest

/-! ## The output -/

theorem output_eq (G : SaltedGuest) {α : Type} [MachineDecoding α] (P : MachineProgram)
    (salt : Salt) (budget : ℕ) :
    (P.output G salt budget : Option α) =
      (P.outputWithinBudget budget (encodeValue (saltInput G salt))).bind decodeValue := by
  simp only [MachineProgram.output, MachineProgram.outputWithinBudget]
  rcases runMachineProgram P budget (encodeValue (saltInput G salt)) with _ | ⟨v, c⟩
  · rfl
  · by_cases hc : c ≤ budget <;> simp [hc, guard]

/-! ## The layout -/

section Layout

variable (A T : MachineProgram) (depth bound : ℕ)

/-- The checker's index. -/
abbrev checkerIndex : ℕ := 1 + recordsWriter.toList.length

/-- The extractor's index. -/
abbrev extractorIndex : ℕ := checkerIndex + recordsChecker.toList.length

/-- The adversary's index, for the extractor `T`. -/
abbrev adversaryIndex : ℕ := extractorIndex + T.toList.length

theorem bounded_entry :
    (boundedReductionProgram A T depth bound)[0]? = some (boundedReductionEntry depth bound 1
      checkerIndex extractorIndex (adversaryIndex T)) := by
  unfold boundedReductionProgram
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp),
    Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp)]
  rfl

theorem bounded_holdsWriter : HoldsShifted 1 recordsWriter (boundedReductionProgram A T depth bound) := by
  intro f b hb
  have hf : f < Array.size recordsWriter := (Array.getElem?_eq_some_iff.mp hb).1
  unfold boundedReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by simp)]
  simp [hb]

theorem bounded_holdsChecker :
    HoldsShifted checkerIndex recordsChecker (boundedReductionProgram A T depth bound) := by
  intro f b hb
  simp only [checkerIndex, Array.length_toList]
  have hf : f < Array.size recordsChecker := (Array.getElem?_eq_some_iff.mp hb).1
  unfold boundedReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
    Array.getElem?_append_right (by simp)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (1 + Array.size recordsWriter) - (0 + 1 + Array.size recordsWriter) = f by omega, hb]
  rfl

theorem bounded_holdsExtractor :
    HoldsShifted extractorIndex T (boundedReductionProgram A T depth bound) := by
  intro f b hb
  simp only [extractorIndex, checkerIndex, Array.length_toList]
  have hf : f < Array.size T := (Array.getElem?_eq_some_iff.mp hb).1
  unfold boundedReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by simp; omega)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (1 + Array.size recordsWriter + Array.size recordsChecker) -
      (0 + 1 + Array.size recordsWriter + Array.size recordsChecker) = f by omega, hb]
  rfl

theorem bounded_holdsAdversary :
    HoldsShifted (adversaryIndex T) A (boundedReductionProgram A T depth bound) := by
  intro f b hb
  simp only [adversaryIndex, extractorIndex, checkerIndex, Array.length_toList]
  unfold boundedReductionProgram MachineProgram.shift
  simp only [Array.length_toList]
  rw [Array.getElem?_append_right (by simp; omega)]
  simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
    List.length_nil, Array.getElem?_map]
  rw [show f + (1 + Array.size recordsWriter + Array.size recordsChecker + Array.size T) -
      (0 + 1 + Array.size recordsWriter + Array.size recordsChecker + Array.size T) = f by omega,
    hb]
  rfl

end Layout

/-! ## The records on an output with few distinct nodes -/

variable {G : SaltedGuest}

/-- **The bounded reduction writes the records of the tree's distinct nodes**: where the
adversary's output within its budget parses as `o`, the tree of `o` under the salt's seed at the
depth has at most `nodes` distinct nodes and the records of its distinct nodes weigh at most the
bound, the program outputs those records within the adversary's budget, the extractor's at the
output's size, the writer's at `nodes`, the checker's at the bound and `32`. -/
theorem bounded_records {T : TreeExtractor} (hT : T.Extracts G)
    {A : MachineProgram} {depth nodes bound budget budget' : ℕ} {salt : Salt}
    {vA : MachineValue} {o : TreeOutput}
    (hA : A.outputWithinBudget budget (encodeValue (saltInput G salt)) = some vA)
    (ho : decodeValue vA = some o)
    (hn : AtMostDistinctNodes nodes (saltedTree G (seedOfSalt G.program salt) depth o))
    (hw : ∀ distinct, DistinctNodes (saltedTree G (seedOfSalt G.program salt) depth o) distinct →
      (treeRecords o distinct).weight ≤ bound)
    (hb : budget + T.budget depth nodes vA.size + writerBudget nodes + checkerBudget bound + 32 ≤
      budget') :
    ∃ distinct, DistinctNodes (saltedTree G (seedOfSalt G.program salt) depth o) distinct ∧
      ((boundedReductionProgram A T.program depth bound).output G salt budget' : Option Records) =
        some (treeRecords o distinct) := by
  set σ := seedOfSalt G.program salt
  set B := boundedReductionProgram A T.program depth bound
  set t := extractorIndex
  set a := adversaryIndex T.program
  obtain ⟨cA, hrA, hcA⟩ := runsBody_of_outputWithinBudget hA
  have hxa : MachineValue.shift a (encodeValue (saltInput G salt)) =
      encodeValue (saltInput G salt) := saltInput_fixed salt a
  have hvAa : MachineValue.shift a vA = vA := DecodeFixed.fixed a ho
  have hrA' : RunsBody B a [encodeValue (saltInput G salt)] vA cA := by
    have := runsBody_shift (bounded_holdsAdversary A T.program depth bound) hrA
    rwa [List.map_cons, List.map_nil, hxa, hvAa, Nat.zero_add] at this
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
    have := runsBody_shift (bounded_holdsExtractor A T.program depth bound) hrT
    rwa [List.map_cons, List.map_nil, hin, hvTt, Nat.zero_add] at this
  obtain ⟨r, cW, hrW, hcW, hdW⟩ :=
    writer_runs (bounded_holdsWriter A T.program depth bound) ho hdT'
  rw [Nat.zero_add] at hrW
  obtain ⟨cC, hrC, hcC⟩ := checker_runs (bounded_holdsChecker A T.program depth bound) r
    (treeRecords o distinct) hdW bound (hw distinct hdist)
  have hlen : distinct.length ≤ nodes := by
    obtain ⟨l, hl, hln⟩ := hn
    rw [length_eq_of_distinctNodes hdist hl]
    exact hln
  have hcW' : cW ≤ writerBudget nodes := by
    unfold writerBudget
    nlinarith
  have hentry := RunsBody.intro (vs := [encodeValue (saltInput G salt)])
      (bounded_entry A T.program depth bound)
      (Runs.letIn (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) hrA')
        (Runs.letIn (Runs.call (RunsList.cons (Runs.ctor (RunsList.cons
            (Runs.field (Runs.var rfl) rfl) (RunsList.cons (Runs.val _)
              (RunsList.cons (Runs.var rfl) RunsList.nil)))) RunsList.nil) hrT')
          (Runs.letIn (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
              RunsList.nil)) hrW)
            (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil))
              hrC))))
  have hcT' : cT ≤ T.budget depth nodes vA.size := hcT
  have hout := outputWithinBudget_of_runsBody hentry (budget := budget')
    (by simp only [List.length_cons, List.length_nil]; omega)
  refine ⟨distinct, hdist, ?_⟩
  rw [output_eq, hout, Option.bind_some, hdW]

/-! ## Whatever it outputs -/

/-- **Whatever records the bounded reduction outputs weigh at most the bound.** -/
theorem bounded_output_weight {A T : MachineProgram} {depth bound budget : ℕ} {salt : Salt}
    {records : Records}
    (h : ((boundedReductionProgram A T depth bound).output G salt budget : Option Records) =
      some records) : records.weight ≤ bound := by
  rw [output_eq] at h
  obtain ⟨v, hv, hd⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, hr, -⟩ := runsBody_of_outputWithinBudget hv
  have hb := RunsBody.inv (bounded_entry A T depth bound) hr
  obtain ⟨vA, c₁, c₂, -, hrest⟩ := Runs.letIn_inv hb
  obtain ⟨vT, c₃, c₄, -, hrest⟩ := Runs.letIn_inv hrest
  obtain ⟨vW, c₅, c₆, -, hcall⟩ := Runs.letIn_inv hrest
  obtain ⟨vs, c₇, c₈, hargs, hbody⟩ := Runs.call_inv hcall
  obtain ⟨x₁, xs₁, c₉, c₁₀, rfl, hx₁, hxs₁⟩ := RunsList.cons_inv hargs
  obtain ⟨x₂, xs₂, c₁₁, c₁₂, rfl, hx₂, hxs₂⟩ := RunsList.cons_inv hxs₁
  obtain rfl := RunsList.nil_inv hxs₂
  have e₂ := Runs.val_inv hx₂
  subst e₂
  have hbody' : RunsBody (boundedReductionProgram A T depth bound) (0 + checkerIndex)
      [x₁, .nat bound] v c₈ := by rwa [Nat.zero_add]
  obtain ⟨rfl, hw⟩ := checker_output (bounded_holdsChecker A T depth bound) hbody'
  exact hw records hd

/-- **Checking what the bounded reduction outputs takes at most the bound and the seed's
evaluations.** -/
theorem bounded_checkEvaluations (A T : MachineProgram) (depth bound budget : ℕ) :
    checkEvaluations G (boundedReductionProgram A T depth bound) budget ≤
      bound + seedEvaluations G := by
  refine Finset.sup_le fun salt _ ↦ ?_
  dsimp only
  rcases h : ((boundedReductionProgram A T depth bound).output G salt budget : Option Records) with
    _ | records
  · simp
  · have hw := bounded_output_weight h
    have he := evaluations_le_weight G records
    simp only [Option.map_some, Option.getD_some]
    omega

/-! ## The bit length -/

/-- **The bounded reduction program's code**: the count of its functions, the entry's code, then
the codes of the writer's, the checker's, the extractor's and the adversary's bodies, each as in its
own program. -/
theorem programCode_boundedReductionProgram (A T : MachineProgram) (depth bound : ℕ) :
    programCode (boundedReductionProgram A T depth bound) =
      natCode (adversaryIndex T + A.toList.length) ++
        termCode 0 (boundedReductionEntry depth bound 1 checkerIndex extractorIndex
          (adversaryIndex T)) ++
        bodiesCode 0 recordsWriter.toList ++ bodiesCode 0 recordsChecker.toList ++
        bodiesCode 0 T.toList ++ bodiesCode 0 A.toList := by
  have hB : (boundedReductionProgram A T depth bound).toList =
      [boundedReductionEntry depth bound 1 checkerIndex extractorIndex (adversaryIndex T)] ++
        recordsWriter.toList.map (Term.shift 1) ++
        recordsChecker.toList.map (Term.shift checkerIndex) ++
        T.toList.map (Term.shift extractorIndex) ++
        A.toList.map (Term.shift (adversaryIndex T)) := by
    simp only [boundedReductionProgram, Array.toList_append, toList_shift, List.cons_append,
      List.nil_append]
  have hlen : (boundedReductionProgram A T depth bound).toList.length =
      adversaryIndex T + A.toList.length := by
    rw [hB]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
      adversaryIndex, extractorIndex, checkerIndex]
  rw [programCode, hlen, hB, bodiesCode_append, bodiesCode_append, bodiesCode_append,
    bodiesCode_append]
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  rw [show (0 + (0 + 1) : ℕ) = 0 + 1 from rfl, bodiesCode_shift,
    show 0 + (0 + 1 + recordsWriter.toList.length) = 0 + checkerIndex by rfl, bodiesCode_shift,
    show 0 + (0 + 1 + recordsWriter.toList.length + recordsChecker.toList.length) =
      0 + extractorIndex by rfl, bodiesCode_shift,
    show 0 + (0 + 1 + recordsWriter.toList.length + recordsChecker.toList.length +
      T.toList.length) = 0 + adversaryIndex T by rfl, bodiesCode_shift]
  simp only [bodiesCode, List.append_assoc, List.nil_append]

/-- The entry's code at a depth and a bound: its code at `0` and `0`, and twice the binary digits
of the depth and of the bound. -/
theorem termCode_boundedReductionEntry (depth bound w c e a : ℕ) :
    (termCode 0 (boundedReductionEntry depth bound w c e a)).length =
      (termCode 0 (boundedReductionEntry 0 0 w c e a)).length + 2 * depth.bits.length +
        2 * bound.bits.length := by
  simp only [boundedReductionEntry, termCode, termsCode, valueCode, List.length_append,
    natCode_length, List.length_cons, List.length_nil, Nat.zero_bits]
  omega

/-- **The bounded reduction program's bit length** is at most the adversary's, the bits the
reduction adds, and twice the binary digits of the depth and of the bound. -/
theorem bits_boundedReductionProgram_le (A T : MachineProgram) (depth bound : ℕ) :
    (boundedReductionProgram A T depth bound).bits ≤
      A.bits + boundedReductionBits T + 2 * depth.bits.length + 2 * bound.bits.length := by
  unfold MachineProgram.bits boundedReductionBits
  rw [programCode_boundedReductionProgram]
  simp only [programCode, List.length_append, natCode_length]
  have hentry := termCode_boundedReductionEntry depth bound 1 checkerIndex extractorIndex
    (adversaryIndex T)
  have := bits_length_add_le (adversaryIndex T) A.toList.length
  have hT : (bodiesCode 0 T.toList).length ≤ T.bits := by
    simp [MachineProgram.bits, programCode]
  have hW : (bodiesCode 0 recordsWriter.toList).length ≤ recordsWriter.bits := by
    simp [MachineProgram.bits, programCode]
  have hC : (bodiesCode 0 recordsChecker.toList).length ≤ recordsChecker.bits := by
    simp [MachineProgram.bits, programCode]
  simp only [adversaryIndex, extractorIndex, checkerIndex] at hentry this ⊢
  omega

end
end Recursion.Salted

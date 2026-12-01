/-
  Recursion.NodeExtractor.NodeProgram

  The node extractor's program for a salted guest, and its output within its price.
-/

module

public import Recursion.NodeExtractor.NodeCost
public import Recursion.Salted.Reduction

/-!
# The node extractor's program

For a salted guest `G`, `nodeProgramOf G` is, from index `0`: the entry (`nodeEntryBody`), which
destructures the input `nodeExtractorInput seed d idx π` and calls the compiled node extraction
(`nodeExtractNC`) on the IV input of `G`'s program and the program (literals), the seed, the
digest, the index and the proof; then the compiled node extraction's bodies.

**`nodeProgram_output`**: on an index of the list `L` under the seed's answers with `D` levels
(`IsListIndex`), the program's output within `nodeBudget G D (encodeValue π).size` is the
encoding of `nodeExtractionAt G seed d L π`.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Extraction LeanVM.Extraction.Fast
open Recursion.ErasureCost Recursion.ErasureTree

@[expose] public section

attribute [local instance] lexOrd

/-! ## The program -/

/-- **The node extractor's entry**: the input's four fields passed to the compiled node extraction
after the IV input `ivEnc` and the program `progEnc`. -/
def nodeEntryBody (ivEnc progEnc : MachineValue) : Term :=
  .case (.position 0) [.call nodeExtractNC.costIdx [.literal ivEnc, .literal progEnc, .position 0,
    .position 1, .position 2, .position 3]]

/-- The program's bodies: the entry at `0`, then the compiled node extraction's. -/
def nodeBodies (prog : LeanIsaProgram) : List (ℕ × Term) :=
  (0, nodeEntryBody (encodeValue (ivInput prog)) (encodeValue prog)) :: nodeExtractNC.costDeps

/-- **The node extractor's program** for the guest program `prog`. -/
def nodeProgramOf (prog : LeanIsaProgram) : MachineProgram := MachineProgram.ofList (nodeBodies prog)

theorem nodeProgram_indices_increasing :
    increasingFrom 0 (nodeExtractNC.costDeps.map (·.1)) = true := by
  decide +kernel

theorem nodeProgram_includes_all (prog : LeanIsaProgram) :
    Includes (nodeProgramOf prog) (nodeBodies prog) := by
  refine includes_ofList _ ?_
  unfold nodeBodies
  rw [List.map_cons]
  exact nodup_of_increasing nodeProgram_indices_increasing

theorem nodeProgram_includes (prog : LeanIsaProgram) :
    Includes (nodeProgramOf prog) nodeExtractNC.costDeps :=
  (nodeProgram_includes_all prog).mono fun _ hp ↦ by
    unfold nodeBodies; exact List.mem_cons_of_mem _ hp

theorem nodeProgram_entry (prog : LeanIsaProgram) :
    (nodeProgramOf prog)[0]? =
      some (nodeEntryBody (encodeValue (ivInput prog)) (encodeValue prog)) :=
  (nodeProgram_includes_all prog).get (by unfold nodeBodies; exact List.mem_cons_self)

/-- **The entry runs the node extraction** on the input's four fields: at `13` more. -/
theorem runsBody_nodeEntry {P : MachineProgram} {ivEnc progEnc : MachineValue}
    (hentry : P[0]? = some (nodeEntryBody ivEnc progEnc)) (a b c d : MachineValue)
    {v : MachineValue} {e : ℕ}
    (h : RunsBody P nodeExtractNC.costIdx [ivEnc, progEnc, a, b, c, d] v e) :
    RunsBody P 0 [.constructor 0 [a, b, c, d]] v (e + 13) := by
  let x : MachineValue := .constructor 0 [a, b, c, d]
  let env : List MachineValue := [a, b, c, d, x]
  have hargs : RunsList P env [.literal ivEnc, .literal progEnc, .position 0, .position 1,
      .position 2, .position 3] [ivEnc, progEnc, a, b, c, d] 6 :=
    RunsList.cons (Runs.val _) (RunsList.cons (Runs.val _) (RunsList.cons (Runs.var rfl)
      (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
        (RunsList.cons (Runs.var rfl) RunsList.nil)))))
  have hcall := Runs.call hargs h
  have hx : Runs P [x] (.position 0) (.constructor 0 [a, b, c, d]) 1 := Runs.var rfl
  have hcase := Runs.case (alts := [.call nodeExtractNC.costIdx [.literal ivEnc, .literal progEnc,
    .position 0, .position 1, .position 2, .position 3]]) hx rfl hcall
  exact RunsBody.intro hentry (hcase.cost_eq (by simp only [List.length_cons, List.length_nil]; omega))


/-! ## The price -/

theorem whirPrice_mono' {n Hc Hc' L L' : ℕ} (hH : Hc ≤ Hc') (hL : L ≤ L') :
    whirPrice n Hc L ≤ whirPrice n Hc' L' := by
  unfold whirPrice levelsPrice levelMidPrice levelFinPrice midStepPrice finStepPrice queryPrice
    openPhasePrice openOnePrice
  gcongr

theorem lookupPrice_mono {D D' W W' : ℕ} (hD : D ≤ D') (hW : W ≤ W') :
    lookupPrice D W ≤ lookupPrice D' W' := by
  unfold lookupPrice
  gcongr

theorem indexLimbs_mono {D D' : ℕ} (h : D ≤ D') : Salted.indexLimbs D ≤ Salted.indexLimbs D' := by
  unfold Salted.indexLimbs
  have := Nat.div_le_div_right (c := 64) (show D + 1 ≤ D' + 1 by omega)
  omega

/-- **The node extractor's price** for the guest program `prog`, at an index of at most `2^D` entries and a
proof's size `size`. -/
def nodeBudget (prog : LeanIsaProgram) (D size : ℕ) : ℕ :=
  nodePrice (bytecodeWords prog).length D (Salted.indexLimbs D) prog.logSize size + 13

theorem nodeBudget_mono (prog : LeanIsaProgram) {D D' size size' : ℕ} (hD : D ≤ D')
    (hs : size ≤ size') : nodeBudget prog D size ≤ nodeBudget prog D' size' := by
  have hl := lookupPrice_mono hD (indexLimbs_mono hD)
  unfold nodeBudget nodePrice replayPrice nodeHashPrice
  have hw := whirPrice_mono' (n := 200)
    (Hc := 4 * keccakBlockBudget + lookupPrice D (Salted.indexLimbs D) + lookupTwoExtra + 20000 +
      10)
    (Hc' := 4 * keccakBlockBudget + lookupPrice D' (Salted.indexLimbs D') + lookupTwoExtra + 20000 +
      10)
    (by omega) hs
  have h2 := Nat.mul_le_mul_right (2 ^ 29)
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hl lookupTwoExtra))
  omega


/-! ## The proof's size -/

theorem size_le_ofList {x : MachineValue} : ∀ {l : List MachineValue}, x ∈ l →
    x.size ≤ (MachineValue.ofList l).size
  | _ :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [MachineValue.ofList, MachineValue.size, MachineValue.sizeList]; omega
    · have := size_le_ofList h
      simp only [MachineValue.ofList, MachineValue.size, MachineValue.sizeList] at this ⊢
      omega

theorem size_le_encodeList {α : Type} [MachineEncoding α] {x : α} {l : List α} (h : x ∈ l) :
    (encodeValue x).size ≤ (encodeValue l).size :=
  size_le_ofList (List.mem_map_of_mem h)

theorem foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

/-- **A leaf index's limbs are within the proof's size.** -/
theorem proofLimbs_le_size (π : Proof) : proofLimbs π ≤ (encodeValue π).size := by
  unfold proofLimbs
  refine foldr_max_le fun x hx ↦ ?_
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨ph, hph, o, ho, rfl⟩ := hx
  have h1 := size_le_encodeList ho
  have h2 := size_le_encodeList hph
  have h3 : limbCount o.leafIndex ≤ (encodeValue o).size := by
    show limbCount o.leafIndex ≤ (MachineValue.constructor 0 [encodeValue o.leafIndex,
      encodeValue o.leaf, encodeValue o.path]).size
    simp only [MachineValue.size, MachineValue.sizeList]
    show limbCount o.leafIndex ≤ _
    have : (encodeValue o.leafIndex).size = limbCount o.leafIndex := rfl
    omega
  show _ ≤ (MachineValue.constructor 0 [encodeValue π.stream, encodeValue π.openings]).size
  simp only [MachineValue.size, MachineValue.sizeList]
  omega

/-! ## The output -/

theorem limbs_le_indexLimbs' (D : ℕ) : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ Salted.indexLimbs D := by
  intro x hx
  unfold limbCount Salted.indexLimbs
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp
  · have : x.log2 < D + 2 := (Nat.log2_lt (by omega)).2 (by rw [pow_succ, pow_succ]; omega)
    omega

/-- **The node extractor's program outputs a node's extraction**: on the seed, a statement digest,
an index of the list `L` under the seed's answers with `D` levels and a proof `π`, its output
within `nodeBudget` at `D` and the proof's size is the encoding of `nodeExtractionAt`. -/
theorem nodeProgram_output (G : Salted.SaltedGuest) (seed d : Digest) (L : List Bytes) (D : ℕ)
    (idx : SortedMap (List UInt64 × ℕ) Hits) (π : Proof)
    (h : Salted.IsListIndex (Salted.keyedAnswers G.program seed) L D idx) :
    (nodeProgramOf G.program).outputWithinBudget (nodeBudget G.program D (encodeValue π).size)
        (Salted.nodeExtractorInput seed d idx π) =
      some (encodeValue (Salted.nodeExtractionAt G seed d L π)) := by
  obtain ⟨h1, h2, h3, hidx⟩ := h
  have hspec := nodeExtractNC.costSpec (nodeProgramOf G.program) (nodeProgram_includes _)
    (ivInput G.program) G.program seed d idx π
  have hentry := runsBody_nodeEntry (nodeProgram_entry G.program) _ _ _ _ hspec
  have hc := nodeExtractNC_cost (nodeProgramOf G.program) (nodeProgram_includes _) (ivInput G.program)
    G.program seed d idx D (Salted.indexLimbs D) (limbs_le_indexLimbs' D) ⟨h1, h2, h3⟩ π
  rw [nodeExtractionAt_eq G seed d L idx hidx π, ← nodeExtractN_eq]
  refine Salted.outputWithinBudget_of_runsBody hentry ?_
  change machineCost (nodeProgramOf G.program) nodeExtractNC.costIdx _ + 13 ≤ _
  unfold nodeBudget
  have hm : nodePrice (bytecodeWords G.program).length D (Salted.indexLimbs D) G.program.logSize
      (openingLimbSum π) ≤ nodePrice (bytecodeWords G.program).length D (Salted.indexLimbs D)
        G.program.logSize (encodeValue π).size := by
    have ho := openingLimbSum_le_size π
    unfold nodePrice replayPrice
    have := whirPrice_mono' (n := 200) (Hc := nodeHashPrice D (Salted.indexLimbs D) + 10)
      le_rfl ho
    omega
  omega

end

end Recursion.NodeExtractor

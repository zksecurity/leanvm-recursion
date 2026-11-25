/-
  Recursion.ErasureTree.Extracts

  The salted tree extractor program extracts the salted tree's first nodes within its budget.
-/

module

public import Recursion.ErasureTree.DecodeRun
public import Recursion.ErasureTree.WalkCost
public import Recursion.ErasureTree.Sizes
public import Recursion.TreeProgram.Run

/-!
# The salted tree extractor extracts

* `saltedTreeExtractor G X B C`: the program `treeProgramOf G X` with the budget
  `saltedTreeBudget G X B C`;
* `nodeDecodingAt_explains`: a node's decoding under the seed explains the node's public input,
  for a knowledge-sound guest, its children's statements within `C` claims;
* `listedPairs_eq`, `indexOf_preparedOutput`, `keyStateUnder_eq`: the prepared output's listed
  pairs are the listed inputs with their answers under the seed, its index is the index of the list
  under the keyed hash and its key's state is `keyState`;
* **`saltedTreeExtractor_extracts`**: for a knowledge-sound guest whose decoder decodes within
  `B` and `C` and a node extractor that extracts for it, the program, run on the seed, a number of
  nodes `nodes` and the prepared output of an output that parses as a tree output, within the
  budget at `nodes` and the output's size, outputs the first `nodes` nodes of the tree to depth
  `nodes`.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Extraction
open LeanVM.Extraction.Fast Recursion.Salted Recursion.ErasureCost Recursion.TreeProgram

public section

attribute [local instance] lexOrd

variable (G : SaltedGuest) (X : NodeExtractor)

/-- **The salted tree extractor**: the program `treeProgramOf G X` with the budget
`saltedTreeBudget G X B C`. -/
@[expose] def saltedTreeExtractor (B C : ℕ) : TreeExtractor where
  program := treeProgramOf G X
  budget := saltedTreeBudget G X B C
  budget_mono size a b hab := by
    show saltedTreeBudget G X B C a size ≤ saltedTreeBudget G X B C b size
    unfold saltedTreeBudget walkStepPrice
    have h := limbs_le_of_le hab
    have h1 : a - 1 ≤ b - 1 := by omega
    gcongr

/-- **A node's decoding explains the node's public input**, for a knowledge-sound guest; its
children's statements have at most `C` claims. -/
theorem nodeDecodingAt_explains (hKS : G.KnowledgeSound) {B C : ℕ} (hdec : G.DecodesWithin B C)
    {seed : Digest} {L : List Bytes} {s : NodeStatement} {n : ℕ} {π : Proof}
    {w : SaltedDecoding} (h : nodeDecodingAt G seed L s n π = some w) :
    ExplainsUnderSeed G (nodeInputAt seed s n) w ∧ ∀ c ∈ w.witness.children,
      c.statement.claims.xmss.length + c.statement.claims.sphincs.length ≤ C := by
  unfold nodeDecodingAt at h
  rcases ht : nodeExecutionAt G seed L s n π with _ | t
  · rw [ht] at h; cases h
  · rw [ht, Option.bind_some] at h
    have hv : SecondDigest.ValidExecution₂ G.program (nodeInputAt seed s n) t :=
      extractE_valid₂ (by unfold nodeExecutionAt at ht; exact ht)
    obtain ⟨dec, hout, hexp⟩ := hKS _ t hv
    dsimp only at h
    rw [hout, Option.bind_some, decodeValue_encodeValue, Option.some.injEq] at h
    subst h
    exact ⟨hexp, ((hdec _ t hv).2 dec hout).2⟩


/-! ## The index's levels -/

theorem list_fits (size : ℕ) {N : ℕ} (hN : N ≤ size) : N + 2 ≤ 2 ^ indexLevels size := by
  have := Nat.lt_log2_self (n := size + 2)
  unfold indexLevels
  omega

theorem limbs_le_indexLimbs (D : ℕ) : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ indexLimbs D := by
  intro x hx
  unfold limbCount indexLimbs
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp
  · have : x.log2 < D + 2 := (Nat.log2_lt (by omega)).2 (by rw [pow_succ, pow_succ]; omega)
    omega

/-! ## The nodes the walk meets -/

/-- **A child's statement, node count and proof**: within `C` claims, of the bytecode's shape, its
count below `2^64`, its proof accepted by the deferring verifier with a second public digest under
the seed for the digest of the statement with the count. -/
@[expose] def ChildKey (C : ℕ) (seed : Digest) (s : NodeStatement) (n : ℕ) (π : Proof) : Prop :=
  s.claims.xmss.length + s.claims.sphincs.length ≤ C ∧
    s.deferredClaim.HasBytecodeShape G.bytecode ∧ n < 2 ^ 64 ∧
    ∃ claim : LeanVM.Protocol.Verifier.BytecodeClaim,
      Id.run (SecondDigest.verifyDeferredWithHash₂ (m := Id) keccakF1600 (keyedHash seed)
        G.bytecode seed (saltedStatementDigest seed s n) seed claim π) = true

/-- **The nodes the walk meets below the root** of the walk of `nodes` levels: a level and
remaining depth adding to `nodes`, a child's statement, node count and proof. -/
@[expose] def MeetsNode (C : ℕ) (seed : Digest) (nodes : ℕ) (l d : ℕ) (s : NodeStatement) (n : ℕ)
    (π : Proof) : Prop :=
  l + d = nodes ∧ ChildKey G C seed s n π

theorem claims_le_sz (s : NodeStatement) :
    s.claims.xmss.length + s.claims.sphincs.length + s.deferredClaim.cells.length ≤ sz s := by
  rw [length_cells, sz_statement]
  have := length_le_sz s.claims.xmss
  have := length_le_sz s.claims.sphincs
  have := length_le_sz s.deferredClaim.bytecodePoint
  omega

section Node

variable (hKS : G.KnowledgeSound) {B C : ℕ} (hdec : G.DecodesWithin B C) (hX : X.Extracts G)
  (seed : Digest) (L : List Bytes) (size : ℕ) (hL : L.length ≤ size)

/-- The node's decoding's closure, over the seed, the key's state and the index of `L`. -/
abbrev decodeVal (seed : Digest) (L : List Bytes) : MachineValue :=
  .closure decodeIdx [encodeValue seed, encodeValue (keyState seed),
    encodeValue (keyedIndexOf (ivInput G.program) seed L)]

include hKS hdec hX hL in
/-- **A child's decoding** is within `childDecodingPrice`. -/
theorem childKey_bounds {s : NodeStatement} {n : ℕ} {π : Proof} (hk : ChildKey G C seed s n π) :
    appCost (treeProgramOf G X) (decodeVal G seed L) [encodeValue s, encodeValue n,
        encodeValue π] ≤ childDecodingPrice G X B C size := by
  obtain ⟨hC, hshape, hn, claim, hacc⟩ := hk
  have hP : Includes (treeProgramOf G X) treePartsC.costDeps := treeProgram_includes G X
  have hD := list_fits size hL
  obtain ⟨c, hrun, -, hc2⟩ := decodeBody_runs G X hKS hdec hX seed L hD s n π
  have happ : appCost (treeProgramOf G X) (decodeVal G seed L)
      [encodeValue s, encodeValue n, encodeValue π] = c + 3 := by
    rw [appCost_fn, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      machineCost_eq hrun]
    rfl
  have hM : s.deferredClaim.cells.length ≤ Nat.log2 G.bytecode.length + 1 := by
    rw [length_cells, hshape]
  have hdig := saltedDigestOfC_cost (treeProgramOf G X) (by includes) seed (keyState seed) s hn hC
    hM
  rw [happ]
  have := hc2 claim hacc
  unfold childDecodingPrice
  omega

include hKS hdec hX hL in
/-- **The root's decoding** at the digest of the statement with its node count, its statement and
proof of size at most `size`: within `rootDecodingPrice` but `18`. -/
theorem root_runs {s : NodeStatement} {n : ℕ} {π : Proof} (hroot : sz s + sz π ≤ size) :
    ∃ c, RunsBody (treeProgramOf G X) decodeAtIdx
        [encodeValue seed, encodeValue (saltedStatementDigest seed s n),
          encodeValue (keyedIndexOf (ivInput G.program) seed L), encodeValue s, encodeValue π]
        (encodeValue (nodeDecodingAt G seed L s n π)) c ∧ c + 18 ≤ rootDecodingPrice X B size := by
  have hD := list_fits size hL
  obtain ⟨c, hrun, hc1, -⟩ := decodeAt_runs G X hKS hdec hX seed L hD s n π
  have hm := X.price_mono (show (indexLevels size, (encodeValue π).size) ≤ (indexLevels size, size)
    from ⟨le_rfl, by simp only [sz] at hroot; omega⟩)
  simp only at hm
  refine ⟨c, hrun, ?_⟩
  unfold rootDecodingPrice
  omega

include hKS hdec in
/-- **A decoded node's children** are at most `16`, each with its node count a child's statement,
count and proof. -/
theorem decoded_children {s : NodeStatement} {n : ℕ} {π : Proof} {w : SaltedDecoding}
    (hw : nodeDecodingAt G seed L s n π = some w) :
    w.witness.children.length ≤ 16 ∧ ∀ ch ∈ w.witness.children.zip w.childCounts,
      ChildKey G C seed ch.1.statement ch.2 ch.1.proof := by
  obtain ⟨hexp, hCc⟩ := nodeDecodingAt_explains G hKS hdec hw
  obtain ⟨hseed, -, hrel, h16⟩ := hexp
  have hseed' : w.seed = seed := by
    rw [hseed]; exact publicInputDigest_ofDigest seed
  refine ⟨h16, fun ch hch ↦ ⟨hCc ch.1 (List.of_mem_zip hch).1, ?_⟩⟩
  obtain ⟨hshape, hacc⟩ := hrel.2.2.1 ch.1 ch.2 hch
  rw [hseed'] at hacc
  have hk := (hrel.2.2.2.2.2.1 ch.2 (List.of_mem_zip hch).2).2
  unfold childCountBound at hk
  exact ⟨hshape, by omega, ch.1.freshClaim, hacc⟩

end Node

/-- **The nodes the walk meets below the root are within the bounds** of the walk's price. -/
theorem walkNodes_meets (hKS : G.KnowledgeSound) {B C : ℕ} (hdec : G.DecodesWithin B C)
    (hX : X.Extracts G) (seed : Digest) (nodes : ℕ) (o : TreeOutput) (size : ℕ)
    (hL : o.list.length ≤ size) :
    WalkNodes (nodeDecodingAt G seed o.list) (treeProgramOf G X) (decodeVal G seed o.list)
      nodes (childDecodingPrice G X B C size) (MeetsNode G C seed nodes) := by
  unfold WalkNodes
  intro l d s n π ⟨hld, hkey⟩
  refine ⟨by omega, childKey_bounds G X hKS hdec hX seed o.list size hL hkey,
    fun d' w hd hw ↦ ?_⟩
  obtain ⟨h16, hch⟩ := decoded_children G hKS hdec seed o.list hw
  exact ⟨h16, fun ch hc ↦ ⟨by omega, hch ch hc⟩⟩

/-! ## The prepared output -/

theorem length_ivInput (prog : LeanIsaProgram) :
    (ivInput prog).length = 9 + 8 * (bytecodeWords prog).length := by
  have h9 : Verifier.versionTag.length = 9 := by
    simp [Verifier.versionTag]
    decide +kernel
  have hk : ∀ k : K, k.toBytes.length = 8 := fun k ↦ by simp [K.toBytes]
  simp only [ivInput, List.length_append, h9, List.length_flatMap, hk, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

theorem lengthLe_readLength_iff (x : Bytes) :
    (lengthLe 512 x && readLength x.length) = decide (x.length = 64 ∨ x.length = 384 ∨
      x.length = 512) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, lengthLe_eq, decide_eq_true_eq, readLength_iff,
    decide_eq_true_eq]
  omega

/-- **The listed inputs with their keyed digests**: at an IV input of a length the inversions do
not read, the listed inputs of those lengths with their keyed digests from `st`. -/
theorem keyedEvaluationsOf_eq_map {iv : Bytes} (hiv : readLength iv.length = false) (seed : Digest)
    (st : KeccakState) : ∀ L : List Bytes,
    keyedEvaluationsOf iv seed st L =
      (L.filter fun x ↦ x.length = 64 ∨ x.length = 384 ∨ x.length = 512).map
        fun x ↦ (x, keyedDigest st x)
  | [] => rfl
  | x :: L => by
    rw [keyedEvaluationsOf, List.filter_cons, keyedEvaluationsOf_eq_map hiv seed st L,
      lengthLe_readLength_iff]
    by_cases h : x.length = 64 ∨ x.length = 384 ∨ x.length = 512
    · have hx : x ≠ iv := by
        rintro rfl
        rw [(readLength_iff _).2 h] at hiv
        cases hiv
      simp [h, hx]
    · simp [h]

theorem readLength_ivInput (prog : LeanIsaProgram) : readLength (ivInput prog).length = false := by
  rw [length_ivInput]
  cases h : readLength (9 + 8 * (bytecodeWords prog).length)
  · rfl
  · rcases (readLength_iff _).1 h with h | h | h <;> omega

theorem keyStateUnder_eq (seed : Digest) : keyStateUnder seed = keyState seed := rfl

/-- **The prepared output's listed pairs** are the listed inputs with their answers under the seed,
at the IV input of any program. -/
theorem listedPairs_eq_prog (prog : LeanIsaProgram) (seed : Digest) (o : TreeOutput) :
    (preparedOutput seed o).2.2.2.2.1 =
      keyedEvaluationsOf (ivInput prog) seed (keyState seed) o.list := by
  rw [keyedEvaluationsOf_eq_map (readLength_ivInput prog)]
  simp only [preparedOutput, keyedDigest_eq]

/-- **The prepared output's index** is the index of the list under the keyed hash, at the IV input
of any program. -/
theorem indexOf_preparedOutput_prog (prog : LeanIsaProgram) (seed : Digest) (o : TreeOutput) :
    ErasureCost.buildIndex (preparedOutput seed o).2.2.2.2.1 =
      keyedIndexOf (ivInput prog) seed o.list := by
  rw [listedPairs_eq_prog prog]
  rfl

theorem listedPairs_eq (G : SaltedGuest) (seed : Digest) (o : TreeOutput) :
    (preparedOutput seed o).2.2.2.2.1 =
      keyedEvaluationsOf (ivInput G.program) seed (keyState seed) o.list :=
  listedPairs_eq_prog G.program seed o

theorem indexOf_preparedOutput (G : SaltedGuest) (seed : Digest) (o : TreeOutput) :
    ErasureCost.buildIndex (preparedOutput seed o).2.2.2.2.1 =
      keyedIndexOf (ivInput G.program) seed o.list :=
  indexOf_preparedOutput_prog G.program seed o

/-! ## The extractor extracts -/

/-- **The salted tree extractor extracts the salted tree's first nodes**, for a knowledge-sound
guest whose decoder decodes within `B` and `C` and a node extractor that extracts for it. -/
theorem saltedTreeExtractor_extracts (hKS : G.KnowledgeSound) {B C : ℕ}
    (hdec : G.DecodesWithin B C) (hX : X.Extracts G) :
    (saltedTreeExtractor G X B C).Extracts G := by
  intro seed nodes output o hdecode
  obtain ⟨r, rfl, hs, -, hp, hl⟩ := raw_of_decode _ o hdecode
  set size := (encodeValue r).size
  have hroot : sz o.statement + sz o.proof ≤ size := sz_root_le _ o hdecode
  have hLsz : sz o.list ≤ size := by
    rw [← hl]
    have := sz_normList_le r.list
    have := sz_rawOutput r
    have := one_le_sz r.daRoot
    simp only [sz] at *
    omega
  have hLs : o.list.length ≤ size := (length_le_sz o.list).trans hLsz
  set P := treeProgramOf G X
  have hP : Includes P treePartsC.costDeps := treeProgram_includes G X
  set idx := keyedIndexOf (ivInput G.program) seed o.list
  set decVal : MachineValue :=
    .closure decodeIdx [encodeValue seed, encodeValue (keyState seed), encodeValue idx]
  set dec := nodeDecodingAt G seed o.list
  have hD := list_fits size hLs
  have hdecSpec : ∀ s n π, RunsApp P decVal [encodeValue s, encodeValue n, encodeValue π]
      (encodeValue (dec s n π)) :=
    fun s n π ↦ RunsApp.of_spec
      (decodeBody_runs G X hKS hdec hX seed o.list hD s n π).choose_spec.1.withMachineCost
  -- the root's decoding
  obtain ⟨cr, hrr, hcr⟩ := root_runs G X hKS hdec hX seed o.list size hLs (n := o.nodeCount) hroot
  -- the walk from the decoded root
  have hwalk := walkFromC.costSpec P (by includes) dec decVal hdecSpec
    (dec o.statement o.nodeCount o.proof) nodes o.statement o.nodeCount o.proof
  rw [walkFrom_eq] at hwalk
  have hW : 11 ≤ walkStepPrice nodes := by unfold walkStepPrice; omega
  have hH :
      4 * limbCount nodes + 16 * (limbCount nodes + 40) + 1100 ≤ walkStepPrice nodes - 11 := by
    unfold walkStepPrice
    omega
  have hwc := walkFromC_cost dec P decVal hdecSpec (by includes) nodes _ _ hH _
    (walkNodes_meets G X hKS hdec hX seed nodes o size hLs) (dec o.statement o.nodeCount o.proof)
    nodes o.statement o.nodeCount o.proof le_rfl
    (fun d' w hd hw ↦ by
      obtain ⟨h16, hch⟩ := decoded_children G hKS hdec seed o.list hw
      exact ⟨h16, fun ch hc ↦ ⟨by omega, hch ch hc⟩⟩)
  rw [Nat.sub_add_cancel hW] at hwc
  -- the setup
  have hsetup := setupOfC.costSpec P (by includes) (preparedOutput seed o)
  have hsetup_eq : setupOf (preparedOutput seed o) =
      ⟨o.statement, o.nodeCount, o.proof, keyState seed, idx,
        saltedStatementDigest seed o.statement o.nodeCount⟩ := by
    unfold setupOf
    rw [indexOf_preparedOutput G]
    rfl
  rw [hsetup_eq] at hsetup
  have hpairs := listedPairs_eq G seed o
  have hpl : (preparedOutput seed o).2.2.2.2.1.length ≤ o.list.length := by
    rw [hpairs]; exact length_keyedEvaluationsOf_le _ _ _ _
  have hpm : 130 * (preparedOutput seed o).2.2.2.2.1.length ≤ sz o.list := by
    rw [hpairs]; exact length_keyedEvaluationsOf_mul _ _ _ _
  have hsc := setupOfC_cost P (by includes) (preparedOutput seed o) (indexLevels size) (by omega)
    (fun q hq ↦ by rw [hpairs] at hq; exact (mem_keyedEvaluationsOf hq).2.1)
  have hsc' : ErasureCost.buildIndexPrice (preparedOutput seed o).2.2.2.2.1.length
      (indexLevels size) ≤ size * (210 * indexLevels size + 11858) / 128 + 28 := by
    unfold ErasureCost.buildIndexPrice
    have : (preparedOutput seed o).2.2.2.2.1.length * (210 * indexLevels size + 11858) ≤
        size * (210 * indexLevels size + 11858) / 128 := by
      rw [Nat.le_div_iff_mul_le (by norm_num), Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.add_le_add_right this 28
  -- the entry
  have hrun : RunsBody P 0 [treeExtractorInput seed nodes (preparedOutput seed o)]
      (encodeValue ((extractNodes dec 0 nodes o.statement o.nodeCount o.proof).take nodes)) _ :=
    RunsBody.intro (treeProgram_entry G X)
    (Runs.case (k := 0) (fs := [encodeValue seed, encodeValue nodes,
        encodeValue (preparedOutput seed o)]) (Runs.var rfl) rfl
      (Runs.letIn (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) hsetup)
        (Runs.case (k := 0) (fs := [encodeValue o.statement, encodeValue o.nodeCount,
            encodeValue o.proof, encodeValue (keyState seed), encodeValue idx,
            encodeValue (saltedStatementDigest seed o.statement o.nodeCount)]) (Runs.var rfl) rfl
          (Runs.call (RunsList.cons (Runs.closure (RunsList.cons (Runs.var rfl)
              (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil))))
            (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
              (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) (RunsList.cons
                (Runs.var rfl) RunsList.nil))))) hrr)
            (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) (RunsList.cons
              (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)))))) hwalk))))
  have hout := outputWithinBudget_of_runsBody (budget := saltedTreeBudget G X B C nodes size)
    hrun (by
      unfold setupOfC.costIdx walkFromC.costIdx at *
      simp only [List.length_cons, List.length_nil] at hsc hwc ⊢
      unfold saltedTreeBudget listIndexPrice
      omega)
  simp only [saltedTreeExtractor]
  rw [hout, Option.bind_some, decodeTree_encodeValue]
  rfl

end

end Recursion.ErasureTree
